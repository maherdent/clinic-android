"""sync_engine.py — محرك موحّد لمزامنة بيانات العيادة بين الأجهزة.

القنوات التي يديرها هذا الملف:
  • LAN P2P: اكتشاف الأجهزة عبر UDP وتبادل تغييرات SQLite عبر HTTP.
  • Email: قناة بديلة عبر صندوق بريد مشترك، وتستخدم بروتوكول السجلات نفسه.
  • Offline browser queue: استقبال عمليات المتصفح المؤجلة مع معرفات idempotent
    والتحقق من الحقول والتعارضات قبل تطبيقها.
  • الملفات والصور: مزامنة صور المرضى والمعرض، مع بصمات محتوى ومحاولات إعادة
    تلقائية للملفات التي تعذّر نقلها.

كل جهاز يحتفظ بقاعدة محلية مستقلة ويستمر بالعمل عند انقطاع الشبكة. عند عودة
الاتصال، تتبادل الأجهزة تغييراتها دون نقل ملف SQLite كاملاً.

هوية السجلات والعلاقات:
  • لكل سجل متزامن sync_uuid مستقل عن id المحلي.
  • patient_number رقم محلي قابل للتعارض؛ لذلك تُربط الجلسات وطلبات المخبر
    وتشخيصات الأسنان بالمريض عبر sync_uuid، مع الاحتفاظ برقم المريض المحلي
    لكل جهاز.
  • قوائم أسعار المخابر مرتبطة بحساب المخبر عبر UUID، وهوية السعر تراعي
    المخبر واسم العمل معاً.
  • تحفظ المزامنة نسخاً تاريخية محلية للسجلات المالية/ذات الأثر المالي عندما
    تستبدل نسخة بأخرى أو يصل حذف، بدلاً من فقدان النسخة السابقة بصمت.

التعارضات:
  • يبقى حسم النسخة المعتمدة قائماً على Last-Write-Wins والطابع الزمني.
  • تحفظ النسخ المالية المتأثرة في جدول محلي sync_conflicts للمراجعة؛ هذا
    سجل احتفاظ بالنسخ وليس نظام قيود عكسية محاسبي كامل.
  • تعتمد مقارنة التوقيت على ساعة الجهاز، لذلك يفضّل تفعيل ضبط الوقت التلقائي.

ملاحظات تشغيلية:
  • مزامنة LAN تعمل عند وجود الأجهزة على الشبكة المحلية نفسها.
  • مزامنة البريد اختيارية وتعمل عند تفعيلها وإعداد بيانات SMTP/IMAP.
  • لا تُزامَن قاعدة البيانات كاملة كل بضع ثوانٍ؛ بل تُزامَن السجلات المتغيرة
    والجداول المدرجة في SYNC_TABLES والملفات المرتبطة بها.
  • لم تُغيّر هذه النسخة آلية تسجيل الدخول أو طبقات التشفير الموجودة في
    التطبيق أو قنوات النقل.
"""

import os
import io
import re
import json
import time
import socket
import sqlite3
import threading
import subprocess
import urllib.request
import urllib.parse
import uuid as _uuidlib
import hashlib
import smtplib
import imaplib
import email as _email_lib
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.mime.base import MIMEBase
from email import encoders
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

# ثابت مستخدم لتوليد معرّفات UUID حتمية (uuid5) — يجب أن يبقى ثابتًا دائمًا
# وأن يكون مطابقًا في كل نسخة من هذا الملف على كل الأجهزة، وإلا لن تتطابق
# المعرّفات المُشتقة من نفس البيانات على جهازين مختلفين.
SYNC_NAMESPACE = _uuidlib.UUID("6f5c8f2e-6c2b-4a1a-9c3a-2f6b9a0b7d31")

# مفاتيح طبيعية تُستخدم في ترحيل الهوية الأولي فقط. بعد الترحيل لا يُعاد
# اشتقاق UUID عند كل تشغيل كي لا تتغير هوية السجل عند تعديل اسمه.
DETERMINISTIC_KEY = {
    "doctors":        "name",
    "suppliers":      "name",
    "staff_members":  "name",
    "users":          "username",
    "lab_pricelist":  "work_name",  # composite identity handled specially below
    "lab_accounts":   "name",
    "clinic_numbers": "clinic_number",
    "sessions":       "row_hash",     # موجود فقط للجلسات المستوردة تاريخيًا من CSV
    "lab_orders":     "row_hash",     # نفس الشيء
}

SYNC_PORT       = 5003   # منفذ HTTP الخاص بتبادل التغييرات بين الأجهزة
DISCOVERY_PORT  = 47110  # منفذ UDP لاكتشاف الأجهزة على الشبكة المحلية
SYNC_INTERVAL_SEC = 5    # كل كم ثانية نحاول المزامنة مع كل جهاز مكتشف
PEER_STALE_SEC  = 60     # إذا لم نسمع من جهاز خلال هذه المدة نعتبره غير متصل الآن

# (اسم_الجدول, عمود_المفتاح, هل_المفتاح_طبيعي_نصي)
# الترتيب مهم: الجداول "الأب" يجب أن تُطبَّق قبل الجداول "الابن" التابعة لها
# (مثلاً patients قبل patient_photos) حتى تنجح إعادة ربط المفاتيح الأجنبية.
SYNC_TABLES = [
    ("doctors",               "id",       False),
    ("suppliers",             "id",       False),
    ("staff_members",         "id",       False),
    ("patients",              "id",       False),
    ("tooth_diagnoses",       "id",       False),
    ("clinic_numbers",        "id",       False),
    ("lab_accounts",          "id",       False),
    ("lab_pricelist",         "id",       False),
    ("users",                 "id",       False),
    ("sessions",               "id",      False),
    ("lab_orders",             "id",      False),
    ("patient_photos",        "id",       False),
    ("supplier_phones",       "id",       False),
    ("inventory_entries",     "id",       False),
    ("inventory_needed_items","id",       False),
    ("inventory_contacts",    "id",       False),
    ("doctor_ledger",         "id",       False),
    ("staff_ledger",          "id",       False),
    ("treasury_entries",      "id",       False),
    ("clinic_hours",          "id",       False),
    ("doctor_exclusions",     "name",     True),
    ("app_settings",          "key",      True),
    ("choice_lists",          "list_key", True),
]
TABLE_META = {t: {"key_col": k, "natural": n} for t, k, n in SYNC_TABLES}
TABLE_ORDER = {t: i for i, (t, _, _) in enumerate(SYNC_TABLES)}

# أعمدة تمثل مفتاحًا أجنبيًا لجدول متزامن آخر عبر id محلي — يجب إعادة ربطها
# بواسطة sync_uuid الخاص بالسجل الأب عند النقل بين الأجهزة، لأن id المحلي
# لا معنى له على جهاز آخر.
FK_REMAP = {
    "patient_photos":  {"patient_id": "patients"},
    "lab_pricelist":   {"lab_id": "lab_accounts"},
    "lab_orders":      {"lab_id": "lab_accounts"},
    "supplier_phones": {"supplier_id": "suppliers"},
    "inventory_entries": {"supplier_id": "suppliers"},
    "staff_ledger":    {"staff_id": "staff_members"},
    "doctor_ledger":   {"session_id": "sessions"},
}

KNOWN_PEERS = {}  # device_id -> (ip, sync_port, last_seen_epoch)
_AUXILIARY_TRANSPORTS = []
_AUXILIARY_TRANSPORT_NAMES = set()


def register_auxiliary_transport(name, starter):
    """Register an application-owned transport (e.g. Termux SMS) for unified startup."""
    if not callable(starter):
        raise TypeError("starter must be callable")
    key = str(name or "auxiliary")
    if key not in _AUXILIARY_TRANSPORT_NAMES:
        _AUXILIARY_TRANSPORTS.append((key, starter))
        _AUXILIARY_TRANSPORT_NAMES.add(key)



# ══════════════════════════════════════════════════════════════════
# أدوات أساسية
# ══════════════════════════════════════════════════════════════════

def _connect(db_path):
    conn = sqlite3.connect(db_path, timeout=15, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA busy_timeout=15000")
    return conn


def get_device_id(db_path):
    """معرّف ثابت لهذا الجهاز، يُنشأ مرة واحدة ويُحفظ في ملف بجانب قاعدة البيانات."""
    id_file = os.path.join(os.path.dirname(db_path), ".device_id")
    if os.path.exists(id_file):
        with open(id_file) as f:
            v = f.read().strip()
            if v:
                return v
    import uuid as _uuid
    dev_id = _uuid.uuid4().hex[:12]
    with open(id_file, "w") as f:
        f.write(dev_id)
    return dev_id


# ── معرض الصور المسطّح القديم (patient/session/doctor بلا سطر DB) ──────
# يُخزَّن كملفات {kind}_{eid_محلي}_{idx}.jpg (أو legacy بلا idx) في مجلد
# منفصل تماماً عن patient_photos. eid هنا id محلي رقمي عادي في جدول أصلي
# (patients/sessions/doctors)، لذا نحلّه لـ/من sync_uuid ذلك الجدول تماماً
# كما نفعل مع أي مفتاح أجنبي آخر في هذا الملف.
GALLERY_KIND_TABLE = {"patient": "patients", "session": "sessions", "doctor": "doctors"}
_GALLERY_FNAME_RE = re.compile(r'^(patient|session|doctor)_(\d+)_(\d+)\.jpg$')
_GALLERY_LEGACY_RE = re.compile(r'^(patient|session|doctor)_(\d+)\.jpg$')


def _gallery_photos_root(db_path):
    return os.path.join(os.path.dirname(db_path), "photos")


def _local_gallery_files(db_path):
    """يفحص مجلد الصور المسطّح ويُرجع كل صورة موجودة محلياً، مع idx رقمي
    موحَّد (الصور القديمة legacy تُعامَل كـ idx=0)."""
    root = _gallery_photos_root(db_path)
    out = []
    if not os.path.isdir(root):
        return out
    for fname in os.listdir(root):
        m = _GALLERY_FNAME_RE.match(fname)
        if m:
            kind, eid, idx = m.group(1), int(m.group(2)), int(m.group(3))
        else:
            m2 = _GALLERY_LEGACY_RE.match(fname)
            if not m2:
                continue
            kind, eid, idx = m2.group(1), int(m2.group(2)), 0
        out.append({"kind": kind, "local_eid": eid, "idx": idx, "filename": fname})
    return out


def _file_hash_cached(conn, root, filename):
    """sha256 مختصر (24 حرف) لملف، مع تخزين مؤقت بالحجم/التوقيت لتفادي
    إعادة القراءة الكاملة لملفات لم تتغيّر."""
    fpath = os.path.join(root, filename)
    try:
        st = os.stat(fpath)
    except OSError:
        return None
    row = conn.execute("SELECT mtime,size,hash FROM gallery_file_hashes WHERE filename=?", (filename,)).fetchone()
    if row and row["mtime"] == st.st_mtime and row["size"] == st.st_size:
        return row["hash"]
    import hashlib as _hashlib
    h = _hashlib.sha256()
    with open(fpath, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    digest = h.hexdigest()[:24]
    conn.execute("INSERT OR REPLACE INTO gallery_file_hashes (filename,mtime,size,hash) VALUES (?,?,?,?)",
                 (filename, st.st_mtime, st.st_size, digest))
    conn.commit()
    return digest


def _gallery_list_for_export(conn, db_path):
    """يحوّل كل ملف صورة محلي في معرض الصور المسطّح إلى (kind, uuid الأب, idx,
    بصمة المحتوى) قابلة للفهم من أي جهاز آخر (بدل id المحلي عديم المعنى
    خارج هذا الجهاز، وبدل idx وحده غير الكافي لتفادي التكرار عبر أكثر من مسار)."""
    root = _gallery_photos_root(db_path)
    out = []
    for f in _local_gallery_files(db_path):
        table = GALLERY_KIND_TABLE.get(f["kind"])
        if not table:
            continue
        r = conn.execute(f"SELECT sync_uuid FROM {table} WHERE id=?", (f["local_eid"],)).fetchone()
        if not r or not r["sync_uuid"]:
            continue  # سجل محلي بلا sync_uuid بعد (نادر) — تخطَّ لهذه الدورة
        digest = _file_hash_cached(conn, root, f["filename"])
        if not digest:
            continue
        out.append({"kind": f["kind"], "uuid": r["sync_uuid"], "idx": f["idx"], "hash": digest})
    return out


def _patient_photos_root(db_path):
    """المسار الجذري لصور المرضى — يطابق تمامًا ما يستخدمه clinic_server.py
    (~/.termux/clinic/patient_photos/<patient_local_id>/<filename>)."""
    return os.path.join(os.path.dirname(db_path), "patient_photos")


def _safe_photo_filename(name):
    """يمنع أي محاولة اجتياز مسار (path traversal) عبر اسم الملف الوارد
    من جهاز آخر — لا نثق بأي مُدخل يصل عبر الشبكة."""
    name = os.path.basename(name or "")
    return name if name and ".." not in name else None


def _table_columns(conn, table):
    try:
        return [r[1] for r in conn.execute(f"PRAGMA table_info({table})").fetchall()]
    except Exception:
        return []


# ══════════════════════════════════════════════════════════════════
# الترحيل: إضافة أعمدة/جداول/Triggers المزامنة دون لمس أي شيء موجود
# ══════════════════════════════════════════════════════════════════

def migrate_sync_schema(db_path):
    conn = _connect(db_path)
    device_id = get_device_id(db_path)

    conn.execute("""CREATE TABLE IF NOT EXISTS local_device (
        id INTEGER PRIMARY KEY CHECK(id=1), device_id TEXT
    )""")
    conn.execute("""CREATE TABLE IF NOT EXISTS sync_meta (
        key TEXT PRIMARY KEY, value TEXT
    )""")
    conn.execute("INSERT OR REPLACE INTO local_device (id, device_id) VALUES (1, ?)", (device_id,))

    conn.execute("""CREATE TABLE IF NOT EXISTS change_log (
        id          INTEGER PRIMARY KEY AUTOINCREMENT,
        table_name  TEXT NOT NULL,
        row_key     TEXT NOT NULL,
        op          TEXT NOT NULL,
        ts          TEXT NOT NULL,
        device_id   TEXT NOT NULL
    )""")

    conn.execute("""CREATE TABLE IF NOT EXISTS sync_peers (
        device_id               TEXT PRIMARY KEY,
        last_ip                 TEXT,
        last_synced_at          TEXT,
        last_pulled_change_id   INTEGER DEFAULT 0
    )""")

    # معرض الصور القديم (patient/session/doctor بلا سطر قاعدة بيانات — فقط
    # ملفات مسطّحة kind_id_idx.jpg) يُزامَن بطريقة مختلفة تماماً عن الجداول
    # أعلاه: idx رقم محلي بحت (تسلسل عرض) يتكرر بمعزل تام بين الأجهزة، لذا
    # لا يصلح كمعرّف عبر الأجهزة. الهوية المعتمدة هنا هي بصمة محتوى الملف
    # (sha256) — تبقى نفسها بغض النظر عن الجهاز الذي أتت منه الصورة أو عبر
    # كم جهاز تناقلتها (تفادي تكرار نفس الصورة عند وجود أكثر من جهازين في
    # الشبكة، حيث قد تصل نفس الصورة عبر أكثر من مسار).
    conn.execute("""CREATE TABLE IF NOT EXISTS gallery_sync_pulled (
        kind          TEXT NOT NULL,
        parent_uuid   TEXT NOT NULL,
        content_hash  TEXT NOT NULL,
        local_idx     INTEGER NOT NULL,
        pulled_at     TEXT,
        PRIMARY KEY (kind, parent_uuid, content_hash)
    )""")
    # ذاكرة تخزين مؤقت لبصمات الملفات المحلية حتى لا يُعاد حساب sha256 لكل
    # ملف في كل دورة فحص (كل ~5 ثوانٍ) — يُعاد الحساب فقط إذا تغيّر حجم/توقيت الملف.
    conn.execute("""CREATE TABLE IF NOT EXISTS gallery_file_hashes (
        filename  TEXT PRIMARY KEY,
        mtime     REAL,
        size      INTEGER,
        hash      TEXT
    )""")
    # Pending binary transfers survive process restarts and are retried even
    # after the corresponding change-log cursor has advanced.
    conn.execute("""CREATE TABLE IF NOT EXISTS sync_conflicts (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        table_name TEXT NOT NULL,
        row_key TEXT,
        reason TEXT NOT NULL,
        local_snapshot TEXT,
        incoming_snapshot TEXT,
        source_device TEXT,
        recorded_at TEXT DEFAULT (datetime('now'))
    )""")
    conn.execute("""CREATE TABLE IF NOT EXISTS sync_uuid_aliases (
        table_name TEXT NOT NULL,
        remote_uuid TEXT NOT NULL,
        local_uuid TEXT NOT NULL,
        created_at TEXT DEFAULT (datetime('now')),
        PRIMARY KEY(table_name,remote_uuid)
    )""")
    conn.execute("""CREATE TABLE IF NOT EXISTS sync_pending_files (
        id INTEGER PRIMARY KEY AUTOINCREMENT,
        peer_id TEXT NOT NULL,
        source_ip TEXT NOT NULL,
        source_port INTEGER NOT NULL,
        kind TEXT NOT NULL,
        parent_uuid TEXT NOT NULL,
        filename TEXT NOT NULL,
        attempts INTEGER DEFAULT 0,
        last_error TEXT,
        next_retry_at REAL DEFAULT 0,
        created_at TEXT DEFAULT (datetime('now')),
        updated_at TEXT DEFAULT (datetime('now')),
        UNIQUE(peer_id,kind,parent_uuid,filename)
    )""")
    pending_cols = _table_columns(conn, "sync_pending_files")
    if "next_retry_at" not in pending_cols:
        conn.execute("ALTER TABLE sync_pending_files ADD COLUMN next_retry_at REAL DEFAULT 0")
    # Extend the pre-existing browser offline queue without dropping old rows.
    if _table_columns(conn, "sync_queue"):
        qcols = _table_columns(conn, "sync_queue")
        if "op_id" not in qcols:
            conn.execute("ALTER TABLE sync_queue ADD COLUMN op_id TEXT")
        if "result_json" not in qcols:
            conn.execute("ALTER TABLE sync_queue ADD COLUMN result_json TEXT")
        if "synced_at" not in qcols:
            conn.execute("ALTER TABLE sync_queue ADD COLUMN synced_at TEXT")
        conn.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_sync_queue_op_id ON sync_queue(op_id) WHERE op_id IS NOT NULL")
    conn.commit()
    identity_migration_done = conn.execute("SELECT value FROM sync_meta WHERE key='identity_migration_v2'").fetchone()
    run_identity_migration = not (identity_migration_done and identity_migration_done[0] == '1')

    for table, key_col, natural in SYNC_TABLES:
        cols = _table_columns(conn, table)
        if not cols:
            continue  # جدول غير موجود على هذه النسخة (ميزة قديمة/غير مستخدمة) — تجاهل بأمان

        if not natural and "sync_uuid" not in cols:
            try: conn.execute(f"ALTER TABLE {table} ADD COLUMN sync_uuid TEXT")
            except Exception: pass
        if not natural and "sync_device" not in cols:
            try: conn.execute(f"ALTER TABLE {table} ADD COLUMN sync_device TEXT")
            except Exception: pass
        if "sync_updated_at" not in cols:
            try: conn.execute(f"ALTER TABLE {table} ADD COLUMN sync_updated_at TEXT")
            except Exception: pass
        conn.commit()

        if not natural:
            nat_col = DETERMINISTIC_KEY.get(table)
            if run_identity_migration and table == "patients":
                # patient_number is a local sequence, not a global identity. Derive a
                # stable UUID from demographics so two different people created with
                # the same local number on disconnected devices do not collapse into
                # one row. Existing matching patient records still converge.
                identity_cols = [c for c in ("first_name", "father_name", "mother_name", "family_name", "dob", "phone") if c in cols]
                select_cols = ",".join(["id", "sync_uuid"] + identity_cols)
                rows = conn.execute(f"SELECT {select_cols} FROM patients").fetchall()
                changed_patient_ids = []
                for r in rows:
                    identity = [str(r[c] or "").strip().casefold() for c in identity_cols]
                    if not any(identity):
                        continue
                    candidate = _uuidlib.uuid5(SYNC_NAMESPACE, "patients:" + json.dumps(identity, ensure_ascii=False, separators=(",", ":"))).hex
                    clash = conn.execute("SELECT 1 FROM patients WHERE sync_uuid=? AND id<>?", (candidate, r["id"])).fetchone()
                    if not clash and r["sync_uuid"] != candidate:
                        conn.execute("UPDATE patients SET sync_uuid=? WHERE id=?", (candidate, r["id"]))
                        changed_patient_ids.append(r["id"])
                if changed_patient_ids:
                    # Old change-log keys refer to the previous patient UUIDs. Replace
                    # them with fresh upserts under the new identities so every peer
                    # receives the corrected identities exactly once.
                    conn.execute("DELETE FROM change_log WHERE table_name='patients'")
                    conn.execute("""INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        SELECT 'patients',sync_uuid,'upsert',strftime('%Y-%m-%d %H:%M:%f','now'),?
                        FROM patients WHERE sync_uuid IS NOT NULL""", (device_id,))
                    conn.commit()
            elif run_identity_migration and table == "lab_pricelist" and "lab_id" in cols and "work_name" in cols:
                rows = conn.execute("SELECT id, sync_uuid, lab_id, work_name FROM lab_pricelist").fetchall()
                for r in rows:
                    parent = conn.execute("SELECT sync_uuid FROM lab_accounts WHERE id=?", (r["lab_id"],)).fetchone()
                    if not parent or not parent["sync_uuid"] or not r["work_name"]:
                        continue
                    candidate = _uuidlib.uuid5(SYNC_NAMESPACE, f"lab_pricelist:{parent['sync_uuid']}:{r['work_name']}").hex
                    clash = conn.execute("SELECT 1 FROM lab_pricelist WHERE sync_uuid=? AND id<>?", (candidate, r["id"])).fetchone()
                    if not clash and r["sync_uuid"] != candidate:
                        conn.execute("UPDATE lab_pricelist SET sync_uuid=? WHERE id=?", (candidate, r["id"]))
                conn.commit()
                rows = conn.execute("SELECT id, lab_id, work_name FROM lab_pricelist WHERE sync_uuid IS NULL OR sync_uuid='' ").fetchall()
                for r in rows:
                    parent = conn.execute("SELECT sync_uuid FROM lab_accounts WHERE id=?", (r["lab_id"],)).fetchone()
                    candidate = (_uuidlib.uuid5(SYNC_NAMESPACE, f"lab_pricelist:{parent['sync_uuid']}:{r['work_name']}").hex
                                 if parent and parent["sync_uuid"] and r["work_name"] else _uuidlib.uuid4().hex)
                    conn.execute("UPDATE lab_pricelist SET sync_uuid=? WHERE id=?", (candidate, r["id"]))
                conn.commit()
            elif run_identity_migration and nat_col and nat_col in cols:
                # ترحيل أولي لمعرّفات الجداول ذات المفاتيح الطبيعية؛ لا يُعاد
                # تنفيذه بعد وضع علامة identity_migration_v2.
                rows = conn.execute(f"SELECT id, sync_uuid, {nat_col} FROM {table}").fetchall()
                for r in rows:
                    val = r[nat_col]
                    if val is None or str(val).strip() == "":
                        continue  # لا قيمة طبيعية صالحة — اترك المعرّف الحالي (عشوائي) كما هو
                    candidate = _uuidlib.uuid5(SYNC_NAMESPACE, f"{table}:{val}").hex
                    if r["sync_uuid"] == candidate:
                        continue  # مطابق أصلاً، لا حاجة لأي تعديل
                    clash = conn.execute(
                        f"SELECT 1 FROM {table} WHERE sync_uuid=? AND id<>?", (candidate, r["id"])
                    ).fetchone()
                    if not clash:
                        conn.execute(f"UPDATE {table} SET sync_uuid=? WHERE id=?", (candidate, r["id"]))
                conn.commit()
                # أي سجل ما زال بلا معرّف إطلاقًا (نادر) يأخذ عشوائيًا احتياطيًا
                rows = conn.execute(
                    f"SELECT id, {nat_col} FROM {table} WHERE sync_uuid IS NULL OR sync_uuid=''"
                ).fetchall()
                for r in rows:
                    val = r[nat_col]
                    new_uuid = None
                    if val is not None and str(val).strip() != "":
                        candidate = _uuidlib.uuid5(SYNC_NAMESPACE, f"{table}:{val}").hex
                        clash = conn.execute(
                            f"SELECT 1 FROM {table} WHERE sync_uuid=?", (candidate,)
                        ).fetchone()
                        if not clash:
                            new_uuid = candidate
                    if new_uuid is None:
                        new_uuid = _uuidlib.uuid4().hex  # قيمة غير صالحة/متكررة محليًا — احتياط آمن
                    conn.execute(f"UPDATE {table} SET sync_uuid=? WHERE id=?", (new_uuid, r["id"]))
                conn.commit()
            else:
                conn.execute(
                    f"UPDATE {table} SET sync_uuid = lower(hex(randomblob(16))) "
                    f"WHERE sync_uuid IS NULL OR sync_uuid=''")
            conn.execute(f"UPDATE {table} SET sync_device=? WHERE sync_device IS NULL", (device_id,))
            try:
                conn.execute(f"CREATE UNIQUE INDEX IF NOT EXISTS idx_{table}_syncuuid ON {table}(sync_uuid)")
            except Exception:
                pass
        conn.execute(f"UPDATE {table} SET sync_updated_at=strftime('%Y-%m-%d %H:%M:%f','now') WHERE sync_updated_at IS NULL")
        conn.commit()

        # زرع "تاريخي" لمرة واحدة فقط: إذا كان change_log فارغًا لهذا الجدول (أول ترحيل
        # على الإطلاق)، سجّل كل السجلات الموجودة حاليًا كتغييرات، وإلا فلن يراها أي
        # جهاز يزامن لأول مرة أبدًا — فالـ triggers الجديدة تلتقط فقط ما يُعدَّل بعد
        # إنشائها، لا البيانات القديمة السابقة لوجودها.
        already_seeded = conn.execute(
            "SELECT COUNT(*) FROM change_log WHERE table_name=?", (table,)
        ).fetchone()[0]
        if already_seeded == 0:
            key_expr = key_col if natural else "sync_uuid"
            conn.execute(f"""
                INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                SELECT '{table}', {key_expr}, 'upsert', strftime('%Y-%m-%d %H:%M:%f','now'),
                       (SELECT device_id FROM local_device WHERE id=1)
                FROM {table} WHERE {key_expr} IS NOT NULL
            """)
            conn.commit()

        for trg in (f"trg_{table}_ai", f"trg_{table}_au", f"trg_{table}_ad"):
            conn.execute(f"DROP TRIGGER IF EXISTS {trg}")

        if natural:
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_ai AFTER INSERT ON {table} BEGIN
                    UPDATE {table} SET sync_updated_at=strftime('%Y-%m-%d %H:%M:%f','now') WHERE {key_col}=NEW.{key_col};
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        VALUES ('{table}', NEW.{key_col}, 'upsert', strftime('%Y-%m-%d %H:%M:%f','now'),
                                (SELECT device_id FROM local_device WHERE id=1));
                END;
            """)
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_au AFTER UPDATE ON {table}
                WHEN NEW.sync_updated_at IS OLD.sync_updated_at
                BEGIN
                    UPDATE {table} SET sync_updated_at=strftime('%Y-%m-%d %H:%M:%f','now') WHERE {key_col}=NEW.{key_col};
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        VALUES ('{table}', NEW.{key_col}, 'upsert', strftime('%Y-%m-%d %H:%M:%f','now'),
                                (SELECT device_id FROM local_device WHERE id=1));
                END;
            """)
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_ad AFTER DELETE ON {table} BEGIN
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        VALUES ('{table}', OLD.{key_col}, 'delete', strftime('%Y-%m-%d %H:%M:%f','now'),
                                (SELECT device_id FROM local_device WHERE id=1));
                END;
            """)
        else:
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_ai AFTER INSERT ON {table} BEGIN
                    UPDATE {table} SET
                        sync_uuid = COALESCE(sync_uuid, lower(hex(randomblob(16)))),
                        sync_device = (SELECT device_id FROM local_device WHERE id=1),
                        sync_updated_at = strftime('%Y-%m-%d %H:%M:%f','now')
                    WHERE id = NEW.id;
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        SELECT '{table}', sync_uuid, 'upsert', strftime('%Y-%m-%d %H:%M:%f','now'),
                               (SELECT device_id FROM local_device WHERE id=1)
                        FROM {table} WHERE id = NEW.id;
                END;
            """)
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_au AFTER UPDATE ON {table}
                WHEN NEW.sync_updated_at IS OLD.sync_updated_at
                BEGIN
                    UPDATE {table} SET
                        sync_device = (SELECT device_id FROM local_device WHERE id=1),
                        sync_updated_at = strftime('%Y-%m-%d %H:%M:%f','now')
                    WHERE id = NEW.id;
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        SELECT '{table}', sync_uuid, 'upsert', strftime('%Y-%m-%d %H:%M:%f','now'),
                               (SELECT device_id FROM local_device WHERE id=1)
                        FROM {table} WHERE id = NEW.id;
                END;
            """)
            conn.execute(f"""
                CREATE TRIGGER trg_{table}_ad AFTER DELETE ON {table} BEGIN
                    INSERT INTO change_log(table_name,row_key,op,ts,device_id)
                        VALUES ('{table}', OLD.sync_uuid, 'delete', strftime('%Y-%m-%d %H:%M:%f','now'),
                                (SELECT device_id FROM local_device WHERE id=1));
                END;
            """)
        conn.commit()

    if run_identity_migration:
        conn.execute("INSERT OR REPLACE INTO sync_meta(key,value) VALUES('identity_migration_v2','1')")
        conn.commit()
    conn.close()


# ══════════════════════════════════════════════════════════════════
# التصدير: بناء دفعة تغييرات لمرسلها إلى جهاز آخر طلبها
# ══════════════════════════════════════════════════════════════════

def _export_changes(conn, since_id):
    rows = conn.execute(
        "SELECT id, table_name, row_key, op, ts, device_id FROM change_log WHERE id > ? ORDER BY id ASC",
        (since_id,)
    ).fetchall()
    if not rows:
        return [], since_id

    max_id = max(r["id"] for r in rows)
    latest_op = {}
    for r in rows:
        latest_op[(r["table_name"], r["row_key"])] = (r["op"], r["ts"], r["device_id"])

    items = sorted(latest_op.items(), key=lambda kv: TABLE_ORDER.get(kv[0][0], 999))

    changes = []
    for (table, row_key), (op, change_ts, source_device) in items:
        entry = {"table": table, "row_key": row_key, "op": op, "ts": change_ts, "device_id": source_device}
        if op == "delete":
            changes.append(entry)
            continue

        meta = TABLE_META.get(table)
        if not meta:
            continue
        if meta["natural"]:
            r = conn.execute(f"SELECT * FROM {table} WHERE {meta['key_col']}=?", (row_key,)).fetchone()
        else:
            r = conn.execute(f"SELECT * FROM {table} WHERE sync_uuid=?", (row_key,)).fetchone()
        if r is None:
            continue  # حُذف لاحقًا قبل إرسال هذه الدفعة — تجاهل، سيصل الحذف في دفعة تالية

        data = dict(r)
        for fk_col, parent_table in FK_REMAP.get(table, {}).items():
            parent_local_id = data.pop(fk_col, None)
            parent_uuid = None
            if parent_local_id is not None:
                pr = conn.execute(f"SELECT sync_uuid FROM {parent_table} WHERE id=?", (parent_local_id,)).fetchone()
                if pr:
                    parent_uuid = pr["sync_uuid"]
            data[fk_col + "__uuid"] = parent_uuid
        if table in ("sessions", "lab_orders", "tooth_diagnoses"):
            patient_number = data.pop("patient_number", None)
            patient = conn.execute("SELECT sync_uuid FROM patients WHERE patient_number=?", (patient_number,)).fetchone() if patient_number is not None else None
            data["patient_number__uuid"] = patient["sync_uuid"] if patient else None
            data["patient_number__set"] = patient_number is not None

        entry["row"] = data
        changes.append(entry)

    return changes, max_id


# ══════════════════════════════════════════════════════════════════
# التطبيق: استقبال دفعة تغييرات من جهاز آخر وتطبيقها محليًا
# ══════════════════════════════════════════════════════════════════

FINANCIAL_HISTORY_TABLES = {"sessions", "lab_orders", "doctor_ledger", "staff_ledger", "treasury_entries", "inventory_entries"}


def _canonicalize_sync_uuid(conn, table, local_id, canonical_uuid):
    old = conn.execute(f"SELECT sync_updated_at,sync_device FROM {table} WHERE id=?", (local_id,)).fetchone()
    conn.execute(f"UPDATE {table} SET sync_uuid=? WHERE id=?", (canonical_uuid, local_id))
    if old:
        # The UUID-only merge is identity maintenance, not a business edit. Restore
        # the prior version clock after the trigger has logged the new identity.
        conn.execute(f"UPDATE {table} SET sync_updated_at=?,sync_device=? WHERE id=?",
                     (old["sync_updated_at"], old["sync_device"], local_id))


def _archive_sync_snapshot(conn, table, row_key, reason, local_snapshot=None, incoming_snapshot=None, source_device=None):
    conn.execute("""INSERT INTO sync_conflicts
        (table_name,row_key,reason,local_snapshot,incoming_snapshot,source_device)
        VALUES (?,?,?,?,?,?)""",
        (table, str(row_key), reason,
         json.dumps(local_snapshot, ensure_ascii=False, default=str) if local_snapshot is not None else None,
         json.dumps(incoming_snapshot, ensure_ascii=False, default=str) if incoming_snapshot is not None else None,
         str(source_device or "")[:120]))


def _apply_changes(conn, changes, db_path=None):
    # ملفات الصور الفعلية لا تصل عبر change_log (فقط سطر قاعدة البيانات
    # يصل: اسم الملف، التعليق...). نجمع هنا كل صورة جديدة/محدَّثة رأيناها
    # أثناء هذه الدفعة، ليقوم المتصل (المُستدعي) بجلب الملف الثنائي الفعلي
    # من نفس الجهاز الذي سحبنا منه التغييرات بعد انتهاء هذه الدالة.
    pending_photo_fetches = []
    complete = True
    for entry in changes:
        table = entry["table"]
        op = entry["op"]
        row_key = entry["row_key"]
        meta = TABLE_META.get(table)
        if not meta:
            continue
        key_col = meta["key_col"]
        natural = meta["natural"]

        if op == "delete":
            where_col = key_col if natural else "sync_uuid"
            local_deleted = conn.execute(f"SELECT * FROM {table} WHERE {where_col}=?", (row_key,)).fetchone()
            delete_ts = entry.get("ts")
            if local_deleted and local_deleted["sync_updated_at"] and delete_ts and local_deleted["sync_updated_at"] > delete_ts:
                if table in FINANCIAL_HISTORY_TABLES:
                    _archive_sync_snapshot(conn, table, row_key, "stale_remote_delete_ignored",
                                           dict(local_deleted), {"op": "delete", "ts": delete_ts}, entry.get("device_id"))
                continue
            if local_deleted and table in FINANCIAL_HISTORY_TABLES:
                _archive_sync_snapshot(conn, table, row_key, "remote_delete", dict(local_deleted), None, entry.get("device_id"))
            conn.execute(f"DELETE FROM {table} WHERE {where_col}=?", (row_key,))
            continue

        data = dict(entry.get("row") or {})
        local_cols = _table_columns(conn, table)
        data = {k: v for k, v in data.items() if k in local_cols or k.endswith("__uuid") or k.endswith("__set")}
        _photo_parent_uuid = data.get("patient_id__uuid") if table == "patient_photos" else None
        if table in ("sessions", "lab_orders", "tooth_diagnoses"):
            # New protocol maps patients by UUID. Older messages did not carry
            # these helper fields; retain their original patient_number for
            # backwards compatibility with already queued email messages.
            if "patient_number__set" in data:
                patient_uuid = data.pop("patient_number__uuid", None)
                patient_number_set = bool(data.pop("patient_number__set", False))
                if patient_number_set:
                    patient = conn.execute("SELECT patient_number FROM patients WHERE sync_uuid=?", (patient_uuid,)).fetchone() if patient_uuid else None
                    if not patient:
                        complete = False
                        continue
                    data["patient_number"] = patient["patient_number"]
                else:
                    data["patient_number"] = None
        for fk_col, parent_table in FK_REMAP.get(table, {}).items():
            parent_uuid = data.pop(fk_col + "__uuid", None)
            local_id = None
            if parent_uuid:
                pr = conn.execute(f"SELECT id FROM {parent_table} WHERE sync_uuid=?", (parent_uuid,)).fetchone()
                if not pr:
                    alias = conn.execute("SELECT local_uuid FROM sync_uuid_aliases WHERE table_name=? AND remote_uuid=?",
                                         (parent_table, parent_uuid)).fetchone()
                    if alias:
                        pr = conn.execute(f"SELECT id FROM {parent_table} WHERE sync_uuid=?", (alias["local_uuid"],)).fetchone()
                if pr:
                    local_id = pr["id"]
                else:
                    # الأب لم يصل بعد إلى هذا الجهاز — تخطَّ هذا السجل الآن، سيُعاد إرساله
                    # في دفعة قادمة (change_log على الجهاز المرسل يبقى كما هو).
                    data = None
                    complete = False
                    break
            data[fk_col] = local_id
        if data is None:
            continue

        if table == "patients" and data.get("patient_number") is not None:
            # A patient's number is local to each database. Preserve the local number
            # for an already-known UUID; resolve collisions only for genuinely new rows.
            known_patient = conn.execute(
                "SELECT patient_number FROM patients WHERE sync_uuid=?", (row_key,)
            ).fetchone()
            if known_patient:
                data["patient_number"] = known_patient["patient_number"]
            else:
                clash = conn.execute(
                    "SELECT sync_uuid FROM patients WHERE patient_number=? AND sync_uuid<>?",
                    (data["patient_number"], row_key)
                ).fetchone()
                if clash:
                    if row_key < clash["sync_uuid"]:
                        loser = conn.execute(
                            "SELECT sync_uuid, patient_number, first_name, father_name, family_name "
                            "FROM patients WHERE sync_uuid=?", (clash["sync_uuid"],)
                        ).fetchone()
                        new_num = (conn.execute("SELECT MAX(patient_number) FROM patients").fetchone()[0] or 0) + 1
                        label = f"{loser['first_name'] or ''} {loser['father_name'] or ''} {loser['family_name'] or ''}".strip()
                        conn.execute("UPDATE patients SET patient_number=? WHERE sync_uuid=?",
                                     (new_num, loser["sync_uuid"]))
                        conn.execute(
                            "UPDATE sessions SET patient_number=? WHERE patient_number=? AND patient_label=?",
                            (new_num, loser["patient_number"], label))
                        conn.execute(
                            "UPDATE lab_orders SET patient_number=? WHERE patient_number=? AND patient_label=?",
                            (new_num, loser["patient_number"], label))
                        conn.execute("UPDATE tooth_diagnoses SET patient_number=? WHERE patient_number=?",
                                     (new_num, loser["patient_number"]))
                        print(f"[sync] تعارض رقم مريض: أُعيد ترقيم '{label}' من "
                              f"{loser['patient_number']} إلى {new_num}")
                    else:
                        new_num = (conn.execute("SELECT MAX(patient_number) FROM patients").fetchone()[0] or 0) + 1
                        print(f"[sync] تعارض رقم مريض: السجل الوارد يُعاد ترقيمه إلى {new_num}")
                        data["patient_number"] = new_num


        incoming_updated_at = data.get("sync_updated_at")

        if natural:
            local = conn.execute(f"SELECT * FROM {table} WHERE {key_col}=?", (row_key,)).fetchone()
        else:
            local = conn.execute(f"SELECT * FROM {table} WHERE sync_uuid=?", (row_key,)).fetchone()

        # Merge independently-created lab accounts/prices that have the same
        # schema-enforced natural identity, even if their first UUIDs differ.
        # Use a deterministic canonical UUID so both sides converge.
        if local is None and table == "lab_accounts" and data.get("name"):
            local = conn.execute("SELECT * FROM lab_accounts WHERE name=?", (data["name"],)).fetchone()
            if local:
                canonical = _uuidlib.uuid5(SYNC_NAMESPACE, f"lab_accounts:{data['name']}").hex
                _canonicalize_sync_uuid(conn, "lab_accounts", local["id"], canonical)
                conn.execute("INSERT OR REPLACE INTO sync_uuid_aliases(table_name,remote_uuid,local_uuid) VALUES('lab_accounts',?,?)",
                             (row_key, canonical))
                data["sync_uuid"] = canonical
                row_key = canonical
                local = conn.execute("SELECT * FROM lab_accounts WHERE sync_uuid=?", (canonical,)).fetchone()
        elif local is None and table == "lab_pricelist" and data.get("lab_id") is not None and data.get("work_name"):
            local = conn.execute("SELECT * FROM lab_pricelist WHERE lab_id=? AND work_name=?",
                                 (data["lab_id"], data["work_name"])).fetchone()
            if local:
                parent = conn.execute("SELECT sync_uuid FROM lab_accounts WHERE id=?", (data["lab_id"],)).fetchone()
                canonical = _uuidlib.uuid5(SYNC_NAMESPACE,
                    f"lab_pricelist:{parent['sync_uuid'] if parent else data['lab_id']}:{data['work_name']}").hex
                _canonicalize_sync_uuid(conn, "lab_pricelist", local["id"], canonical)
                conn.execute("INSERT OR REPLACE INTO sync_uuid_aliases(table_name,remote_uuid,local_uuid) VALUES('lab_pricelist',?,?)",
                             (row_key, canonical))
                data["sync_uuid"] = canonical
                row_key = canonical
                local = conn.execute("SELECT * FROM lab_pricelist WHERE sync_uuid=?", (canonical,)).fetchone()

        if local is None:
            cols = [c for c in data.keys() if c != "id"]
            if not cols:
                continue
            placeholders = ",".join("?" for _ in cols)
            colnames = ",".join(cols)
            values = [data[c] for c in cols]
            try:
                conn.execute(f"INSERT INTO {table} ({colnames}) VALUES ({placeholders})", values)
                # الـ AFTER INSERT trigger يُعيد ختم sync_updated_at/sync_device بوقت هذا
                # الجهاز تلقائيًا (لأنه لا يفرّق بين إدراج حقيقي من التطبيق وإدراج ناتج عن
                # مزامنة). نُصحّح ذلك فورًا لنحافظ على الطابع الزمني الأصلي لصاحب السجل،
                # وإلا تنكسر مقارنات "الأحدث يفوز" بين الأجهزة. هذا التصحيح لا يُطلق الـ
                # trigger من جديد لأنه يغيّر sync_updated_at فعليًا (شرط WHEN لا يتحقق).
                where_col = key_col if natural else "sync_uuid"
                if natural:
                    conn.execute(f"UPDATE {table} SET sync_updated_at=? WHERE {where_col}=?",
                                 (data.get("sync_updated_at"), row_key))
                else:
                    conn.execute(f"UPDATE {table} SET sync_updated_at=?, sync_device=? WHERE {where_col}=?",
                                 (data.get("sync_updated_at"), data.get("sync_device"), row_key))
            except Exception as ex:
                print(f"[sync] فشل إدراج سجل جديد في {table}: {ex}")
                continue
            if table == "patient_photos" and _photo_parent_uuid and data.get("filename"):
                pending_photo_fetches.append((_photo_parent_uuid, data["filename"], data.get("patient_id")))
        else:
            if table == "patient_photos" and _photo_parent_uuid and data.get("filename"):
                pending_photo_fetches.append((_photo_parent_uuid, data["filename"], data.get("patient_id")))
            local_updated_at = local["sync_updated_at"]
            if table in FINANCIAL_HISTORY_TABLES:
                local_data = dict(local)
                business_keys = [k for k in data if k in local_data and not k.startswith("sync_") and k != "id"]
                differs = any(local_data.get(k) != data.get(k) for k in business_keys)
                if differs:
                    if local_updated_at and incoming_updated_at and local_updated_at >= incoming_updated_at:
                        _archive_sync_snapshot(conn, table, row_key, "incoming_version_not_applied",
                                               local_data, data, entry.get("device_id"))
                    else:
                        _archive_sync_snapshot(conn, table, row_key, "local_version_replaced",
                                               local_data, data, entry.get("device_id"))
            if local_updated_at and incoming_updated_at and local_updated_at >= incoming_updated_at:
                continue  # المحلي أحدث أو بنفس اللحظة — تُحفَظ النسخة المالية الواردة في سجل التعارضات
            set_cols = [c for c in data.keys() if c != "id"]
            if not set_cols:
                continue
            set_clause = ",".join(f"{c}=?" for c in set_cols)
            values = [data[c] for c in set_cols] + [row_key]
            where_col = key_col if natural else "sync_uuid"
            try:
                conn.execute(f"UPDATE {table} SET {set_clause} WHERE {where_col}=?", values)
            except Exception as ex:
                print(f"[sync] فشل تحديث سجل في {table}: {ex}")
                continue
            if table == "patient_photos" and _photo_parent_uuid and data.get("filename"):
                pending_photo_fetches.append((_photo_parent_uuid, data["filename"], data.get("patient_id")))

    conn.commit()
    # De-duplicate repeated file requests in the same batch.
    pending_photo_fetches = list(dict.fromkeys(pending_photo_fetches))
    return pending_photo_fetches, complete


# ══════════════════════════════════════════════════════════════════
# Offline browser queue — authenticated endpoint is exposed by clinic_server.
# Only a fixed allow-list and columns discovered from SQLite are accepted.
# ══════════════════════════════════════════════════════════════════

OFFLINE_ALLOWED_TABLES = {"patients", "sessions", "lab_orders", "lab_pricelist", "lab_accounts"}
OFFLINE_PROTECTED_COLUMNS = {"sync_uuid", "sync_device", "sync_updated_at"}


def apply_offline_queue(conn, items, device_id="browser"):
    if not isinstance(items, list):
        items = [items]
    results = []
    for item in items[:100]:
        if not isinstance(item, dict):
            results.append({"op_id": "", "ok": False, "error": "صيغة العملية غير صالحة"})
            continue
        op_id = str(item.get("op_id") or _uuidlib.uuid4().hex)[:80]
        table = str(item.get("table") or "")
        action = str(item.get("action") or "").upper()
        data = item.get("data") or {}
        if not isinstance(data, dict) or table not in OFFLINE_ALLOWED_TABLES or action not in {"INSERT", "UPDATE", "DELETE"}:
            results.append({"op_id": op_id, "ok": False, "error": "عملية أو جدول غير مسموح"})
            continue
        existing = conn.execute("SELECT synced,result_json FROM sync_queue WHERE op_id=?", (op_id,)).fetchone() if "sync_queue" in _existing_tables(conn) else None
        if existing and existing["synced"]:
            results.append({"op_id": op_id, "ok": True, "duplicate": True, "result": json.loads(existing["result_json"] or "{}")})
            continue
        cols = _table_columns(conn, table)
        if not cols:
            results.append({"op_id": op_id, "ok": False, "error": "الجدول غير موجود"})
            continue
        clean = {k: v for k, v in data.items() if k in cols and k not in OFFLINE_PROTECTED_COLUMNS}
        try:
            conn.execute("SAVEPOINT offline_item")
            if action == "INSERT":
                clean.pop("id", None)
                if not clean:
                    raise ValueError("لا توجد حقول صالحة للإضافة")
                names = list(clean)
                sql = f"INSERT INTO {table} ({','.join(chr(34)+n+chr(34) for n in names)}) VALUES ({','.join('?' for _ in names)})"
                cur = conn.execute(sql, [clean[n] for n in names])
                result = {"id": cur.lastrowid}
            elif action == "UPDATE":
                row_id = data.get("id")
                clean.pop("id", None)
                if row_id is None or not clean:
                    raise ValueError("يلزم رقم السجل وحقول التعديل")
                if "updated_at" in cols:
                    expected = item.get("base_updated_at") or data.get("__base_updated_at")
                    if not expected:
                        raise ValueError("يلزم إرفاق base_updated_at للتحقق من عدم تعارض التعديل")
                    local = conn.execute(f"SELECT updated_at FROM {table} WHERE id=?", (row_id,)).fetchone()
                    if not local:
                        raise ValueError("السجل المطلوب تعديله غير موجود")
                    if str(local["updated_at"] or "") != str(expected):
                        raise ValueError("تعارض: تغيّر السجل على الخادم منذ تحميله؛ لم يُطبّق التعديل")
                clean.pop("__base_updated_at", None)
                names = list(clean)
                sql = f"UPDATE {table} SET {','.join(chr(34)+n+chr(34)+'=?' for n in names)} WHERE id=?"
                cur = conn.execute(sql, [clean[n] for n in names] + [row_id])
                if cur.rowcount == 0:
                    raise ValueError("السجل المطلوب تعديله غير موجود")
                result = {"id": row_id}
            else:
                row_id = data.get("id")
                if row_id is None:
                    raise ValueError("يلزم رقم السجل للحذف")
                row = conn.execute(f"SELECT * FROM {table} WHERE id=?", (row_id,)).fetchone()
                if not row:
                    raise ValueError("السجل المطلوب حذفه غير موجود")
                if "updated_at" in cols:
                    expected = item.get("base_updated_at") or data.get("__base_updated_at")
                    if not expected or str(row["updated_at"] or "") != str(expected):
                        raise ValueError("تعارض: لا يمكن حذف سجل تغيّر منذ تحميله")
                if table == "patients":
                    pnum = row["patient_number"]
                    refs = sum(conn.execute(f"SELECT COUNT(*) FROM {t} WHERE patient_number=?", (pnum,)).fetchone()[0]
                               for t in ("sessions", "lab_orders", "tooth_diagnoses") if t in _existing_tables(conn))
                    refs += conn.execute("SELECT COUNT(*) FROM patient_photos WHERE patient_id=?", (row_id,)).fetchone()[0] if "patient_photos" in _existing_tables(conn) else 0
                    if refs:
                        raise ValueError("لا يمكن حذف مريض مرتبط بجلسات أو طلبات أو تشخيصات أو صور")
                elif table == "lab_accounts":
                    refs = conn.execute("SELECT COUNT(*) FROM lab_pricelist WHERE lab_id=?", (row_id,)).fetchone()[0]
                    refs += conn.execute("SELECT COUNT(*) FROM lab_orders WHERE lab_id=?", (row_id,)).fetchone()[0]
                    if refs:
                        raise ValueError("لا يمكن حذف حساب مخبر مرتبط بأسعار أو طلبات")
                elif table == "sessions" and "doctor_ledger" in _existing_tables(conn):
                    if conn.execute("SELECT COUNT(*) FROM doctor_ledger WHERE session_id=?", (row_id,)).fetchone()[0]:
                        raise ValueError("لا يمكن حذف جلسة مرتبطة بحركة في حساب الطبيب")
                cur = conn.execute(f"DELETE FROM {table} WHERE id=?", (row_id,))
                result = {"id": row_id}
            conn.execute("RELEASE SAVEPOINT offline_item")
            result_json = json.dumps(result, ensure_ascii=False)
            if "sync_queue" in _existing_tables(conn):
                conn.execute("""INSERT OR IGNORE INTO sync_queue
                    (op_id,device_id,action,table_name,row_data,queued_at,synced,result_json,synced_at)
                    VALUES (?,?,?,?,?,datetime('now'),1,?,datetime('now'))""",
                    (op_id, str(device_id)[:120], action, table, json.dumps(data, ensure_ascii=False), result_json))
            results.append({"op_id": op_id, "ok": True, "result": result})
        except Exception as ex:
            try: conn.execute("ROLLBACK TO SAVEPOINT offline_item"); conn.execute("RELEASE SAVEPOINT offline_item")
            except Exception: pass
            results.append({"op_id": op_id, "ok": False, "error": str(ex)[:300]})
    conn.commit()
    return {"ok": all(r["ok"] for r in results), "applied": sum(1 for r in results if r["ok"] and not r.get("duplicate")), "results": results}


def _existing_tables(conn):
    return {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}


# ══════════════════════════════════════════════════════════════════
# سيرفر HTTP صغير لتبادل التغييرات (يستمع على SYNC_PORT)
# ══════════════════════════════════════════════════════════════════

class SyncHandler(BaseHTTPRequestHandler):
    db_path = None

    def log_message(self, *a):
        pass  # سكوت — لا داعي لطباعة كل طلب مزامنة

    def do_GET(self):
        parsed = urlparse(self.path)
        qs = parse_qs(parsed.query)
        try:
            if parsed.path == "/photo_file":
                self._serve_photo_file(qs)
                return
            if parsed.path == "/gallery_file":
                self._serve_gallery_file(qs)
                return
            conn = _connect(self.db_path)
            try:
                if parsed.path == "/health":
                    self._json({"device_id": get_device_id(self.db_path), "ok": True})
                elif parsed.path == "/export":
                    since = int((qs.get("since") or ["0"])[0])
                    changes, max_id = _export_changes(conn, since)
                    self._json({"device_id": get_device_id(self.db_path),
                                "changes": changes, "max_id": max_id})
                elif parsed.path == "/gallery_list":
                    self._json({"device_id": get_device_id(self.db_path),
                                "items": _gallery_list_for_export(conn, self.db_path)})
                else:
                    self.send_response(404); self.end_headers()
            finally:
                conn.close()
        except Exception as ex:
            body = str(ex).encode("utf-8")
            self.send_response(500)
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    def _serve_photo_file(self, qs):
        """يخدم البايتات الفعلية لصورة مريض واحدة بناءً على sync_uuid المريض
        (وليس id المحلي، لأنه يختلف بين الأجهزة) + اسم الملف."""
        patient_uuid = (qs.get("patient_uuid") or [""])[0]
        filename = _safe_photo_filename((qs.get("filename") or [""])[0])
        if not patient_uuid or not filename:
            self.send_response(400); self.end_headers(); return
        conn = _connect(self.db_path)
        try:
            pr = conn.execute("SELECT id FROM patients WHERE sync_uuid=?", (patient_uuid,)).fetchone()
        finally:
            conn.close()
        if not pr:
            self.send_response(404); self.end_headers(); return
        fpath = os.path.join(_patient_photos_root(self.db_path), str(pr["id"]), filename)
        if not os.path.isfile(fpath):
            self.send_response(404); self.end_headers(); return
        with open(fpath, "rb") as f:
            content = f.read()
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(len(content)))
        self.end_headers()
        self.wfile.write(content)

    def _serve_gallery_file(self, qs):
        kind = (qs.get("kind") or [""])[0]
        parent_uuid = (qs.get("uuid") or [""])[0]
        idx_s = (qs.get("idx") or [""])[0]
        table = GALLERY_KIND_TABLE.get(kind)
        if not table or not parent_uuid or not idx_s.isdigit():
            self.send_response(400); self.end_headers(); return
        idx = int(idx_s)
        conn = _connect(self.db_path)
        try:
            pr = conn.execute(f"SELECT id FROM {table} WHERE sync_uuid=?", (parent_uuid,)).fetchone()
        finally:
            conn.close()
        if not pr:
            self.send_response(404); self.end_headers(); return
        root = _gallery_photos_root(self.db_path)
        fpath = os.path.join(root, f"{kind}_{pr['id']}_{idx}.jpg")
        if not os.path.isfile(fpath):
            legacy = os.path.join(root, f"{kind}_{pr['id']}.jpg")
            fpath = legacy if idx == 0 and os.path.isfile(legacy) else None
        if not fpath or not os.path.isfile(fpath):
            self.send_response(404); self.end_headers(); return
        with open(fpath, "rb") as f:
            content = f.read()
        self.send_response(200)
        self.send_header("Content-Type", "application/octet-stream")
        self.send_header("Content-Length", str(len(content)))
        self.end_headers()
        self.wfile.write(content)

    def _json(self, obj):
        body = json.dumps(obj, default=str, ensure_ascii=False).encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)


def start_sync_server(db_path, port=SYNC_PORT):
    SyncHandler.db_path = db_path
    srv = ThreadingHTTPServer(("0.0.0.0", port), SyncHandler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


# ══════════════════════════════════════════════════════════════════
# اكتشاف الأجهزة على الشبكة المحلية عبر بث UDP
# ══════════════════════════════════════════════════════════════════

def _all_local_ipv4():
    """يجمع كل عناوين IPv4 لكل واجهات الشبكة الفعلية على هذا الجهاز (وليس فقط
    الواجهة المستخدَمة للخروج الافتراضي للإنترنت). هذا مهم جدًا على جهاز يبثّ
    نقطة اتصال (hotspot): مساره الافتراضي للإنترنت قد يكون شبكة الجوال، بينما
    نقطة الاتصال نفسها واجهة منفصلة تمامًا بشبكة IP مختلفة — فالاعتماد فقط على
    "أفضل مسار للإنترنت" يفوّت واجهة نقطة الاتصال تمامًا."""
    ips = set()
    for cmd in (["ip", "addr"], ["ifconfig"]):
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, timeout=3).stdout
            for m in re.finditer(r'inet (\d+\.\d+\.\d+\.\d+)', out):
                ip = m.group(1)
                if not ip.startswith("127."):
                    ips.add(ip)
            if ips:
                break
        except Exception:
            continue
    # احتياط أخير (يعمل على ويندوز، وكحل أخير في أي مكان): عنوان مسار الخروج
    # الافتراضي فقط، لا يُرسِل أي بيانات فعليًا.
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(0.5)
        s.connect(("8.8.8.8", 80))
        ips.add(s.getsockname()[0])
        s.close()
    except Exception:
        pass
    return ips


def _local_broadcast_addrs():
    """يحسب عنوان البث لكل شبكة متصلة بها واجهة محلية فعلية (بافتراض قناع /24
    الشائع)، بالإضافة إلى عناوين احتياطية معروفة لأشكال نقاط الاتصال الشائعة."""
    addrs = {"255.255.255.255", "192.168.43.255", "192.168.1.255"}
    for ip in _all_local_ipv4():
        parts = ip.split(".")
        if len(parts) == 4:
            addrs.add(".".join(parts[:3] + ["255"]))
    return addrs


def _discovery_loop(db_path, sync_port):
    device_id = get_device_id(db_path)
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    except Exception:
        pass
    try:
        sock.bind(("0.0.0.0", DISCOVERY_PORT))
    except Exception as ex:
        print(f"[sync] تعذّر فتح منفذ الاكتشاف {DISCOVERY_PORT}: {ex}")
        return
    print(f"[sync] بدء اكتشاف الأجهزة على الشبكة عبر UDP {DISCOVERY_PORT} ...")
    sock.settimeout(2.0)
    last_announce = 0.0
    while True:
        now = time.time()
        if now - last_announce > 5:
            msg = json.dumps({"device_id": device_id, "sync_port": sync_port}).encode()
            for bcast in _local_broadcast_addrs():
                try: sock.sendto(msg, (bcast, DISCOVERY_PORT))
                except Exception: pass
            last_announce = now
        try:
            data, addr = sock.recvfrom(2048)
            info = json.loads(data.decode())
            peer_id = info.get("device_id")
            if peer_id and peer_id != device_id:
                if peer_id not in KNOWN_PEERS:
                    print(f"[sync] تم اكتشاف جهاز جديد على الشبكة: {peer_id} على {addr[0]}:"
                          f"{info.get('sync_port', SYNC_PORT)}")
                KNOWN_PEERS[peer_id] = (addr[0], info.get("sync_port", SYNC_PORT), time.time())
        except socket.timeout:
            pass
        except Exception:
            pass


# ══════════════════════════════════════════════════════════════════
# حلقة المزامنة الدورية: نسحب من كل جهاز نراه على الشبكة
# ══════════════════════════════════════════════════════════════════

def _fetch_photo_file(db_path, ip, port, patient_uuid, filename, local_patient_id):
    """يجلب ملف صورة واحد فعلي من الجهاز الذي وصل منه سطر patient_photos،
    فقط إن كان الملف غير موجود محليًا أصلاً (لتفادي إعادة تنزيل نفس الصورة
    في كل دورة مزامنة)."""
    if not local_patient_id or not filename:
        return
    safe_name = _safe_photo_filename(filename)
    if not safe_name:
        return
    local_dir = os.path.join(_patient_photos_root(db_path), str(local_patient_id))
    local_path = os.path.join(local_dir, safe_name)
    if os.path.isfile(local_path):
        return  # موجود أصلاً — لا حاجة لإعادة التنزيل
    url = f"http://{ip}:{port}/photo_file?patient_uuid={patient_uuid}&filename={urllib.parse.quote(safe_name)}"
    with urllib.request.urlopen(url, timeout=20) as resp:
        content = resp.read()
    if not content:
        return
    os.makedirs(local_dir, exist_ok=True)
    tmp_path = local_path + ".part"
    with open(tmp_path, "wb") as f:
        f.write(content)
    os.replace(tmp_path, local_path)  # كتابة ذرية — لا يظهر ملف ناقص لأي قارئ متزامن
    print(f"[sync] تم جلب صورة جديدة: مريض محلي {local_patient_id} / {safe_name} من {ip}")


def _next_local_gallery_idx(db_path, kind, local_eid):
    """نفس منطق clinic_server.py (max الموجود +1) حتى لا نصطدم بصورة محلية
    التُقطت فعلياً على هذا الجهاز بنفس الرقم."""
    existing = [f["idx"] for f in _local_gallery_files(db_path)
                if f["kind"] == kind and f["local_eid"] == local_eid]
    return (max(existing) + 1) if existing else 0


def _sync_gallery_with_peer(conn, db_path, ip, port):
    """يسحب من الجهاز الآخر كل صور المعرض المسطّح (مريض/جلسة/طبيب) غير
    الموجودة محلياً بعد، مطابقةً بواسطة بصمة المحتوى — تُعطي نفس النتيجة
    بغض النظر عن مسار وصول الصورة (مباشرة أو عبر جهاز ثالث)."""
    with urllib.request.urlopen(f"http://{ip}:{port}/gallery_list", timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    items = payload.get("items", [])
    if not items:
        return
    fetched = 0
    for item in items:
        kind, parent_uuid, idx, digest = item.get("kind"), item.get("uuid"), item.get("idx"), item.get("hash")
        table = GALLERY_KIND_TABLE.get(kind)
        if not table or not parent_uuid or idx is None or not digest:
            continue
        already = conn.execute(
            "SELECT 1 FROM gallery_sync_pulled WHERE kind=? AND parent_uuid=? AND content_hash=?",
            (kind, parent_uuid, digest)).fetchone()
        if already:
            continue
        pr = conn.execute(f"SELECT id FROM {table} WHERE sync_uuid=?", (parent_uuid,)).fetchone()
        if not pr:
            continue  # السجل الأب لم يصل بعد على هذا الجهاز — سيُعاد المحاولة الدورة القادمة
        local_eid = pr["id"]
        url = f"http://{ip}:{port}/gallery_file?kind={kind}&uuid={parent_uuid}&idx={idx}"
        try:
            with urllib.request.urlopen(url, timeout=20) as resp:
                content = resp.read()
        except Exception as ex:
            print(f"[sync] فشل جلب صورة معرض ({kind}/{parent_uuid}/{idx}) من {ip}: {ex}")
            continue
        if not content:
            continue
        import hashlib as _hashlib
        if _hashlib.sha256(content).hexdigest()[:24] != digest:
            print(f"[sync] بصمة صورة معرض غير مطابقة من {ip} — تم تجاهلها")
            continue
        new_idx = _next_local_gallery_idx(db_path, kind, local_eid)
        root = _gallery_photos_root(db_path)
        os.makedirs(root, exist_ok=True)
        final_path = os.path.join(root, f"{kind}_{local_eid}_{new_idx}.jpg")
        tmp_path = final_path + ".part"
        with open(tmp_path, "wb") as f:
            f.write(content)
        os.replace(tmp_path, final_path)
        conn.execute(
            "INSERT OR REPLACE INTO gallery_sync_pulled (kind,parent_uuid,content_hash,local_idx,pulled_at) "
            "VALUES (?,?,?,?,datetime('now'))", (kind, parent_uuid, digest, new_idx))
        conn.commit()
        fetched += 1
    if fetched:
        print(f"[sync] تم جلب {fetched} صورة معرض جديدة من {ip}")


def _queue_pending_photo(conn, peer_id, ip, port, patient_uuid, filename):
    safe_name = _safe_photo_filename(filename)
    if not safe_name:
        return
    conn.execute("""INSERT INTO sync_pending_files
        (peer_id,source_ip,source_port,kind,parent_uuid,filename)
        VALUES (?,?,?,?,?,?)
        ON CONFLICT(peer_id,kind,parent_uuid,filename) DO UPDATE SET
            source_ip=excluded.source_ip, source_port=excluded.source_port,
            updated_at=datetime('now')""",
        (peer_id, ip, int(port), "patient_photo", patient_uuid, safe_name))


def _retry_pending_photo_files(conn, db_path, peer_id=None):
    sql = "SELECT * FROM sync_pending_files WHERE kind='patient_photo'"
    args = []
    if peer_id:
        sql += " AND peer_id=?"; args.append(peer_id)
    sql += " AND COALESCE(next_retry_at,0)<=?"
    args.append(time.time())
    rows = conn.execute(sql + " ORDER BY id LIMIT 100", args).fetchall()
    for row in rows:
        patient = conn.execute("SELECT id FROM patients WHERE sync_uuid=?", (row["parent_uuid"],)).fetchone()
        if not patient:
            continue
        local_dir = os.path.join(_patient_photos_root(db_path), str(patient["id"]))
        local_path = os.path.join(local_dir, row["filename"])
        if os.path.isfile(local_path):
            conn.execute("DELETE FROM sync_pending_files WHERE id=?", (row["id"],))
            continue
        try:
            _fetch_photo_file(db_path, row["source_ip"], row["source_port"], row["parent_uuid"], row["filename"], patient["id"])
            if os.path.isfile(local_path):
                conn.execute("DELETE FROM sync_pending_files WHERE id=?", (row["id"],))
        except Exception as ex:
            next_attempt = int(row["attempts"] or 0) + 1
            delay = min(300, 5 * (2 ** min(next_attempt, 6)))
            conn.execute("UPDATE sync_pending_files SET attempts=?,last_error=?,next_retry_at=?,updated_at=datetime('now') WHERE id=?",
                         (next_attempt, str(ex)[:500], time.time() + delay, row["id"]))
    conn.commit()


def _sync_with_peer(db_path, ip, port):
    conn = _connect(db_path)
    try:
        with urllib.request.urlopen(f"http://{ip}:{port}/health", timeout=5) as resp:
            remote = json.loads(resp.read().decode())
        remote_id = remote["device_id"]

        row = conn.execute(
            "SELECT last_pulled_change_id FROM sync_peers WHERE device_id=?", (remote_id,)
        ).fetchone()
        since = row["last_pulled_change_id"] if row else 0

        with urllib.request.urlopen(f"http://{ip}:{port}/export?since={since}", timeout=20) as resp:
            payload = json.loads(resp.read().decode())

        changes = payload.get("changes", [])
        max_id = payload.get("max_id", since)
        apply_complete = True
        if changes:
            pending_photos, apply_complete = _apply_changes(conn, changes, db_path)
            print(f"[sync] طُبِّق/فُحص {len(changes)} تغييرًا من الجهاز {remote_id} ({ip})")
            for patient_uuid, filename, local_patient_id in pending_photos:
                _queue_pending_photo(conn, remote_id, ip, port, patient_uuid, filename)
            conn.commit()
        conn.execute("UPDATE sync_pending_files SET source_ip=?,source_port=? WHERE peer_id=?",
                     (ip, int(port), remote_id))
        conn.commit()
        _retry_pending_photo_files(conn, db_path, remote_id)

        try:
            _sync_gallery_with_peer(conn, db_path, ip, port)
        except Exception as ex:
            print(f"[sync] فشل مزامنة معرض الصور مع {remote_id} ({ip}): {ex}")

        # Do not move the peer cursor past unresolved parent references. The same
        # batch will be retried after the missing parent arrives.
        cursor_to_save = max_id if apply_complete else since
        conn.execute("""
            INSERT INTO sync_peers(device_id,last_ip,last_synced_at,last_pulled_change_id)
            VALUES (?,?,datetime('now'),?)
            ON CONFLICT(device_id) DO UPDATE SET
                last_ip=excluded.last_ip,
                last_synced_at=excluded.last_synced_at,
                last_pulled_change_id=excluded.last_pulled_change_id
        """, (remote_id, ip, cursor_to_save))
        conn.commit()
    finally:
        conn.close()


def _sync_loop(db_path):
    while True:
        time.sleep(SYNC_INTERVAL_SEC)
        for dev_id, (ip, port, last_seen) in list(KNOWN_PEERS.items()):
            if time.time() - last_seen > PEER_STALE_SEC:
                continue
            try:
                _sync_with_peer(db_path, ip, port)
            except Exception as ex:
                print(f"[sync] تعذّرت المزامنة مع {dev_id}@{ip}: {ex}")


# ══════════════════════════════════════════════════════════════════
# نقطة الدخول: استدعِ هذه من main() في clinic_server.py
# ══════════════════════════════════════════════════════════════════

def start_sync_engine(db_path, sync_port=SYNC_PORT):
    migrate_sync_schema(db_path)
    start_sync_server(db_path, sync_port)
    threading.Thread(target=_discovery_loop, args=(db_path, sync_port), daemon=True).start()
    threading.Thread(target=_sync_loop, args=(db_path,), daemon=True).start()
    start_email_sync(db_path)
    for service_name, starter in list(_AUXILIARY_TRANSPORTS):
        try:
            starter()
            print(f"[sync] تشغيل القناة المساندة: {service_name}")
        except Exception as ex:
            print(f"[sync] تعذّر تشغيل القناة المساندة {service_name}: {ex}")
    print(f"[sync] تشغيل محرك المزامنة الموحد — device_id={get_device_id(db_path)}  "
          f"LAN={sync_port}  UDP={DISCOVERY_PORT}  Email poll={EMAIL_POLL_SECONDS}s")


# ══════════════════════════════════════════════════════════════════
# Email transport — integrated into this engine (same protocol as LAN)
# ══════════════════════════════════════════════════════════════════
SUBJECT_TAG = "CLINICSYNCMAIL"
EMAIL_POLL_SECONDS = 60
EMAIL_MAX_ATTACH_BYTES = 4 * 1024 * 1024  # ~4MB لكل رسالة كحد احترازي


# ══════════════════════════════════════════════════════════════════
# الترحيل: جداول محلية بحتة (لا تُزامَن هي نفسها عبر sync_engine)
# ══════════════════════════════════════════════════════════════════

def migrate_email_schema(db_path):
    conn = _connect(db_path)
    # حالة محلية بحتة (أين توقّف هذا الجهاز بالذات عن الإرسال) — يجب ألا
    # تدخل ضمن app_settings المُزامَنة، وإلا تشارك كل الأجهزة نفس المؤشر خطأً.
    conn.execute("""CREATE TABLE IF NOT EXISTS email_sync_state (
        key TEXT PRIMARY KEY, value TEXT
    )""")
    # منع إعادة معالجة نفس رسالة البريد مرتين (سواء وردت أثناء تشغيل
    # البرنامج أو كانت موجودة مسبقاً في الصندوق قبل تفعيل هذه الميزة).
    conn.execute("""CREATE TABLE IF NOT EXISTS email_sync_seen (
        msg_uid    TEXT PRIMARY KEY,
        processed_at TEXT
    )""")
    # تتبّع أي صور أُرسلت فعلاً عبر البريد من هذا الجهاز، لتفادي إعادة إرفاقها
    # في كل دورة (منفصل تماماً عن gallery_sync_pulled الخاص بمزامنة الشبكة).
    conn.execute("""CREATE TABLE IF NOT EXISTS email_photo_sent (
        kind_tag   TEXT NOT NULL,
        photo_key  TEXT NOT NULL,
        sent_at    TEXT,
        PRIMARY KEY (kind_tag, photo_key)
    )""")
    conn.commit()
    conn.close()


def _local_state_get(conn, key, default=''):
    r = conn.execute("SELECT value FROM email_sync_state WHERE key=?", (key,)).fetchone()
    return r['value'] if r else default


def _local_state_set(conn, key, value):
    conn.execute("INSERT OR REPLACE INTO email_sync_state (key,value) VALUES (?,?)", (key, value))
    conn.commit()


def _setting(conn, key, default=''):
    r = conn.execute("SELECT value FROM app_settings WHERE key=?", (key,)).fetchone()
    return r['value'] if r and r['value'] else default


def email_sync_enabled(conn):
    return _setting(conn, 'email_sync_enabled', '0') == '1'


def _email_config(conn):
    return {
        'address':   _setting(conn, 'email_sync_address', ''),
        'password':  _setting(conn, 'email_sync_password', ''),
        'imap_host': _setting(conn, 'email_sync_imap_host', 'imap.gmail.com'),
        'imap_port': int(_setting(conn, 'email_sync_imap_port', '993') or 993),
        'smtp_host': _setting(conn, 'email_sync_smtp_host', 'smtp.gmail.com'),
        'smtp_port': int(_setting(conn, 'email_sync_smtp_port', '465') or 465),
    }


# ══════════════════════════════════════════════════════════════════
# الإرسال: تصدير التغييرات المحلية (كل الجداول) + الصور المعلَّقة كمرفقات
# ══════════════════════════════════════════════════════════════════

def _collect_pending_photo_attachments(conn, db_path):
    """يجمع كل صورة (من نظامي الصور معاً: patient_photos والمعرض المسطّح)
    لم تُرسَل عبر البريد بعد من هذا الجهاز."""
    out = []  # (kind_tag, photo_key, mime_filename, content_bytes)

    root_pp = _patient_photos_root(db_path)
    rows = conn.execute(
        "SELECT sync_uuid, patient_id, filename FROM patient_photos WHERE sync_uuid IS NOT NULL"
    ).fetchall()
    for r in rows:
        already = conn.execute(
            "SELECT 1 FROM email_photo_sent WHERE kind_tag='PP' AND photo_key=?", (r['sync_uuid'],)
        ).fetchone()
        if already:
            continue
        pat = conn.execute("SELECT sync_uuid FROM patients WHERE id=?", (r['patient_id'],)).fetchone()
        if not pat or not pat['sync_uuid']:
            continue
        fpath = os.path.join(root_pp, str(r['patient_id']), r['filename'])
        if not os.path.isfile(fpath):
            continue
        with open(fpath, 'rb') as f:
            content = f.read()
        fname = f"PP__{pat['sync_uuid']}__{r['filename']}"
        out.append(('PP', r['sync_uuid'], fname, content))

    root_gal = _gallery_photos_root(db_path)
    for f in _local_gallery_files(db_path):
        table = GALLERY_KIND_TABLE.get(f['kind'])
        if not table:
            continue
        pr = conn.execute(f"SELECT sync_uuid FROM {table} WHERE id=?", (f['local_eid'],)).fetchone()
        if not pr or not pr['sync_uuid']:
            continue
        digest = _file_hash_cached(conn, root_gal, f['filename'])
        if not digest:
            continue
        key = f"{f['kind']}|{pr['sync_uuid']}|{digest}"
        already = conn.execute(
            "SELECT 1 FROM email_photo_sent WHERE kind_tag='GAL' AND photo_key=?", (key,)
        ).fetchone()
        if already:
            continue
        fpath = os.path.join(root_gal, f['filename'])
        if not os.path.isfile(fpath):
            continue
        with open(fpath, 'rb') as fh:
            content = fh.read()
        fname = f"GAL__{f['kind']}__{pr['sync_uuid']}__{digest}.jpg"
        out.append(('GAL', key, fname, content))

    return out


def _send_once(conn, db_path):
    cfg = _email_config(conn)
    if not cfg['address'] or not cfg['password']:
        return

    since = int(_local_state_get(conn, 'email_sync_last_sent_id', '0') or 0)
    changes, max_id = _export_changes(conn, since)
    photo_attachments = _collect_pending_photo_attachments(conn, db_path)
    if not changes and not photo_attachments:
        return  # لا شيء جديد لإرساله هذه الدورة — توفير على حصة الإرسال

    device_id = get_device_id(db_path)
    msg = MIMEMultipart()
    msg['From'] = cfg['address']
    msg['To'] = cfg['address']  # نفس الصندوق المشترك يُستخدَم كناقل بين كل الأجهزة
    msg['Subject'] = f"{SUBJECT_TAG}|{device_id}|{max_id}"
    msg.attach(MIMEText(
        f"مزامنة تلقائية من الجهاز {device_id} — {len(changes)} تغيير، "
        f"{len(photo_attachments)} صورة معلَّقة", 'plain', 'utf-8'))

    part = MIMEBase('application', 'json')
    part.set_payload(json.dumps(changes, default=str, ensure_ascii=False).encode('utf-8'))
    encoders.encode_base64(part)
    part.add_header('Content-Disposition', 'attachment', filename='changes.json')
    msg.attach(part)

    total_size = 0
    attached_keys = []
    for kind_tag, photo_key, fname, content in photo_attachments:
        if attached_keys and (total_size + len(content) > EMAIL_MAX_ATTACH_BYTES):
            break  # البقية تُرسَل في دورة لاحقة بدل رسالة ضخمة واحدة قد تُرفَض
        p = MIMEBase('application', 'octet-stream')
        p.set_payload(content)
        encoders.encode_base64(p)
        p.add_header('Content-Disposition', 'attachment', filename=fname)
        msg.attach(p)
        total_size += len(content)
        attached_keys.append((kind_tag, photo_key))

    try:
        with smtplib.SMTP_SSL(cfg['smtp_host'], cfg['smtp_port'], timeout=30) as s:
            s.login(cfg['address'], cfg['password'])
            s.sendmail(cfg['address'], [cfg['address']], msg.as_string())
    except Exception as ex:
        print(f"[email-sync] فشل الإرسال (SMTP): {ex}")
        return

    _local_state_set(conn, 'email_sync_last_sent_id', str(max_id))
    for kind_tag, photo_key in attached_keys:
        conn.execute(
            "INSERT OR REPLACE INTO email_photo_sent (kind_tag,photo_key,sent_at) VALUES (?,?,datetime('now'))",
            (kind_tag, photo_key))
    conn.commit()
    print(f"[email-sync] أُرسلت رسالة مزامنة: {len(changes)} تغيير، {len(attached_keys)} صورة")


def _send_loop(db_path):
    while True:
        try:
            conn = _connect(db_path)
            try:
                if email_sync_enabled(conn):
                    _send_once(conn, db_path)
            finally:
                conn.close()
        except Exception as ex:
            print(f"[email-sync] خطأ في حلقة الإرسال: {ex}")
        time.sleep(EMAIL_POLL_SECONDS)


# ══════════════════════════════════════════════════════════════════
# الاستقبال: قراءة الوارد (القديم وغير المُعالَج + الجديد) وتطبيقه محلياً
# ══════════════════════════════════════════════════════════════════

def _apply_pp_attachment(conn, db_path, fname, content):
    try:
        _, patient_uuid, orig_name = fname.split('__', 2)
    except ValueError:
        return True
    orig_name = _safe_photo_filename(orig_name)
    if not orig_name:
        return True
    pr = conn.execute("SELECT id FROM patients WHERE sync_uuid=?", (patient_uuid,)).fetchone()
    if not pr:
        return False  # لا نؤشّر الرسالة كمُعالجة؛ ستُعاد المحاولة بعد وصول سجل المريض
    local_dir = os.path.join(_patient_photos_root(db_path), str(pr['id']))
    os.makedirs(local_dir, exist_ok=True)
    local_path = os.path.join(local_dir, orig_name)
    if os.path.isfile(local_path):
        return True
    tmp = local_path + '.part'
    with open(tmp, 'wb') as f:
        f.write(content)
    os.replace(tmp, local_path)
    return True


def _apply_gal_attachment(conn, db_path, fname, content):
    try:
        _, kind, parent_uuid, digest_ext = fname.split('__', 3)
    except ValueError:
        return True
    digest = digest_ext.rsplit('.', 1)[0]
    table = GALLERY_KIND_TABLE.get(kind)
    if not table:
        return True
    already = conn.execute(
        "SELECT 1 FROM gallery_sync_pulled WHERE kind=? AND parent_uuid=? AND content_hash=?",
        (kind, parent_uuid, digest)).fetchone()
    if already:
        return True
    pr = conn.execute(f"SELECT id FROM {table} WHERE sync_uuid=?", (parent_uuid,)).fetchone()
    if not pr:
        return False
    if hashlib.sha256(content).hexdigest()[:24] != digest:
        print("[email-sync] بصمة صورة معرض غير مطابقة — تم تجاهلها")
        return True
    local_eid = pr['id']
    new_idx = _next_local_gallery_idx(db_path, kind, local_eid)
    root = _gallery_photos_root(db_path)
    os.makedirs(root, exist_ok=True)
    final_path = os.path.join(root, f"{kind}_{local_eid}_{new_idx}.jpg")
    tmp = final_path + '.part'
    with open(tmp, 'wb') as f:
        f.write(content)
    os.replace(tmp, final_path)
    conn.execute(
        "INSERT OR REPLACE INTO gallery_sync_pulled (kind,parent_uuid,content_hash,local_idx,pulled_at) "
        "VALUES (?,?,?,?,datetime('now'))", (kind, parent_uuid, digest, new_idx))
    conn.commit()
    return True


def _process_sync_message(conn, db_path, msg):
    complete = True
    parts = list(msg.walk())
    # Apply row data before files regardless of MIME part order.
    for part in parts:
        if part.get_filename() == 'changes.json':
            payload = part.get_payload(decode=True)
            if payload is not None:
                try:
                    changes = json.loads(payload.decode('utf-8'))
                    _, rows_complete = _apply_changes(conn, changes, db_path)
                    complete = complete and rows_complete
                except Exception as ex:
                    print(f"[email-sync] ملف changes.json غير صالح: {ex}")
                    complete = False
    for part in parts:
        fname = part.get_filename()
        if not fname:
            continue
        payload = part.get_payload(decode=True)
        if payload is None:
            continue
        if fname == 'changes.json':
            continue
        elif fname.startswith('PP__'):
            complete = _apply_pp_attachment(conn, db_path, fname, payload) and complete
        elif fname.startswith('GAL__'):
            complete = _apply_gal_attachment(conn, db_path, fname, payload) and complete
    return complete


def _recv_once(conn, db_path):
    cfg = _email_config(conn)
    if not cfg['address'] or not cfg['password']:
        return
    my_device_id = get_device_id(db_path)
    M = None
    try:
        M = imaplib.IMAP4_SSL(cfg['imap_host'], cfg['imap_port'], timeout=30)
        M.login(cfg['address'], cfg['password'])
        M.select('INBOX')
        # البحث بعنوان الرسالة يشمل كل الرسائل المطابقة، القديمة والجديدة
        # معاً — هذا هو بالضبط ما يحقق "الاطلاع على الوارد السابق غير
        # المُزامَن قبلاً"، وليس فقط الجديد الذي يصل أثناء التشغيل.
        typ, data = M.search(None, f'(HEADER Subject "{SUBJECT_TAG}")')
        uids = data[0].split() if data and data[0] else []
        applied = 0
        for uid in uids:
            uid_s = uid.decode() if isinstance(uid, bytes) else str(uid)
            already = conn.execute("SELECT 1 FROM email_sync_seen WHERE msg_uid=?", (uid_s,)).fetchone()
            if already:
                continue
            typ2, msgdata = M.fetch(uid, '(RFC822)')
            if typ2 != 'OK' or not msgdata or not msgdata[0]:
                continue
            raw = msgdata[0][1]
            msg = _email_lib.message_from_bytes(raw)
            subject = msg.get('Subject', '') or ''
            parts = subject.split('|')
            sender_device = parts[1] if len(parts) > 1 else ''
            if sender_device and sender_device != my_device_id:
                complete = _process_sync_message(conn, db_path, msg)
                if complete:
                    applied += 1
                    conn.execute(
                        "INSERT OR REPLACE INTO email_sync_seen (msg_uid,processed_at) VALUES (?,datetime('now'))",
                        (uid_s,))
                    conn.commit()
                else:
                    # Leave the UID unseen so the message is retried after its parent rows arrive.
                    conn.rollback()
            else:
                conn.execute(
                    "INSERT OR REPLACE INTO email_sync_seen (msg_uid,processed_at) VALUES (?,datetime('now'))",
                    (uid_s,))
                conn.commit()
        if applied:
            print(f"[email-sync] طُبِّقت {applied} رسالة مزامنة واردة")
    except Exception as ex:
        print(f"[email-sync] فشل الاستقبال (IMAP): {ex}")
    finally:
        if M is not None:
            try:
                M.logout()
            except Exception:
                pass


def _recv_loop(db_path):
    while True:
        try:
            conn = _connect(db_path)
            try:
                if email_sync_enabled(conn):
                    _recv_once(conn, db_path)
            finally:
                conn.close()
        except Exception as ex:
            print(f"[email-sync] خطأ في حلقة الاستقبال: {ex}")
        time.sleep(EMAIL_POLL_SECONDS)


# ══════════════════════════════════════════════════════════════════
# نقطة الدخول
# ══════════════════════════════════════════════════════════════════

def start_email_sync(db_path):
    migrate_email_schema(db_path)
    threading.Thread(target=_send_loop, args=(db_path,), daemon=True).start()
    threading.Thread(target=_recv_loop, args=(db_path,), daemon=True).start()
