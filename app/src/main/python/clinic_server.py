#!/data/data/com.termux/files/usr/bin/python3
# clinic_server.py — Dental clinic web server
# Run: bash ~/.termux/scripts/start_clinic.sh

import sqlite3, json, os, re, hashlib, threading, subprocess, sys, base64, socket, struct, time
import html as _html
from datetime import datetime, date, timedelta
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs, unquote, quote
import urllib.request


# Offline browser client is embedded here; no separate JS file is required.
OFFLINE_CLIENT_JS = r"""/*
 * Clinic Offline Queue
 * - Durable browser-side queue (IndexedDB, with localStorage fallback).
 * - Idempotent operation IDs; only acknowledged operations are removed.
 * - Automatic retry when connectivity returns and periodic background retry.
 * - Exposes window.queueAction(table, action, data) for application actions.
 *
 * This is an offline action queue, not a complete offline copy of the clinic DB.
 * A page/form must call queueAction (or use data-offline-table attributes) to
 * queue a mutation while disconnected.
 */
(function () {
  'use strict';
  if (window.ClinicOffline && window.ClinicOffline.ready) return;

  const DB_NAME = 'clinic_offline_queue_v2';
  const STORE = 'operations';
  const LS_KEY = 'clinic_offline_queue_v2';
  const DEVICE_KEY = 'clinic_browser_device_id';
  const MAX_BATCH = 50;
  let syncing = false;
  let dbPromise = null;

  function makeId() {
    if (window.crypto && typeof window.crypto.randomUUID === 'function') return window.crypto.randomUUID();
    return 'op-' + Date.now().toString(36) + '-' + Math.random().toString(36).slice(2) + '-' + Math.random().toString(36).slice(2);
  }
  function deviceId() {
    try {
      let id = localStorage.getItem(DEVICE_KEY);
      if (!id) { id = 'browser-' + makeId(); localStorage.setItem(DEVICE_KEY, id); }
      return id;
    } catch (_) { return 'browser-session'; }
  }
  function openDB() {
    if (!('indexedDB' in window)) return Promise.resolve(null);
    if (dbPromise) return dbPromise;
    dbPromise = new Promise((resolve) => {
      try {
        const req = indexedDB.open(DB_NAME, 1);
        req.onupgradeneeded = () => {
          const db = req.result;
          if (!db.objectStoreNames.contains(STORE)) db.createObjectStore(STORE, { keyPath: 'op_id' });
        };
        req.onsuccess = () => resolve(req.result);
        req.onerror = () => resolve(null);
        req.onblocked = () => resolve(null);
      } catch (_) { resolve(null); }
    });
    return dbPromise;
  }
  function lsRead() {
    try { const v = JSON.parse(localStorage.getItem(LS_KEY) || '[]'); return Array.isArray(v) ? v : []; }
    catch (_) { return []; }
  }
  function lsWrite(items) {
    try { localStorage.setItem(LS_KEY, JSON.stringify(items)); return true; }
    catch (_) { return false; }
  }
  async function allItems() {
    const db = await openDB();
    if (!db) return lsRead();
    return new Promise((resolve) => {
      try {
        const req = db.transaction(STORE, 'readonly').objectStore(STORE).getAll();
        req.onsuccess = () => resolve(req.result || []);
        req.onerror = () => resolve(lsRead());
      } catch (_) { resolve(lsRead()); }
    });
  }
  async function putItem(item) {
    const db = await openDB();
    if (!db) {
      const items = lsRead();
      const index = items.findIndex(x => x.op_id === item.op_id);
      if (index >= 0) items[index] = item; else items.push(item);
      if (!lsWrite(items)) throw new Error('مساحة التخزين المحلية غير كافية');
      return;
    }
    return new Promise((resolve, reject) => {
      try {
        const tx = db.transaction(STORE, 'readwrite');
        tx.objectStore(STORE).put(item);
        tx.oncomplete = () => resolve();
        tx.onerror = () => reject(tx.error || new Error('تعذّر حفظ العملية محلياً'));
      } catch (e) { reject(e); }
    });
  }
  async function removeItems(ids) {
    const idSet = new Set(ids);
    const db = await openDB();
    if (!db) { lsWrite(lsRead().filter(x => !idSet.has(x.op_id))); return; }
    return new Promise((resolve) => {
      try {
        const tx = db.transaction(STORE, 'readwrite');
        const store = tx.objectStore(STORE);
        ids.forEach(id => store.delete(id));
        tx.oncomplete = () => resolve();
        tx.onerror = () => { lsWrite(lsRead().filter(x => !idSet.has(x.op_id))); resolve(); };
      } catch (_) { lsWrite(lsRead().filter(x => !idSet.has(x.op_id))); resolve(); }
    });
  }
  async function updateItem(item) { return putItem(item); }

  function ensureStatus() {
    let el = document.getElementById('clinic-offline-status');
    if (el) return el;
    el = document.createElement('div');
    el.id = 'clinic-offline-status';
    el.setAttribute('role', 'status');
    el.style.cssText = 'position:fixed;z-index:99999;bottom:10px;left:10px;max-width:calc(100vw - 20px);padding:7px 11px;border-radius:9px;background:#263238;color:#fff;font:12px sans-serif;box-shadow:0 2px 8px #0003;opacity:.92;direction:rtl;display:none';
    document.body.appendChild(el);
    return el;
  }
  async function showStatus(message, visible) {
    if (!document.body) return;
    const el = ensureStatus();
    el.textContent = message;
    el.style.display = visible === false ? 'none' : 'block';
    const count = (await allItems()).length;
    if (!message && count === 0) el.style.display = 'none';
  }
  async function queueAction(table, action, data, options) {
    const op = {
      op_id: makeId(), table: String(table || ''), action: String(action || '').toUpperCase(),
      data: data && typeof data === 'object' ? data : {},
      base_updated_at: options && options.baseUpdatedAt ? options.baseUpdatedAt : (data && data.__base_updated_at ? data.__base_updated_at : null),
      device_id: deviceId(), queued_at: new Date().toISOString(), attempts: 0
    };
    await putItem(op);
    await showStatus('تم حفظ العملية محلياً — بانتظار الاتصال (' + (await allItems()).length + ')');
    if (navigator.onLine) syncQueue();
    return op.op_id;
  }
  async function syncQueue() {
    if (syncing || !navigator.onLine) return;
    syncing = true;
    try {
      const items = await allItems();
      if (!items.length) { await showStatus('', false); return; }
      await showStatus('توجد ' + items.length + ' عملية بانتظار المزامنة');
      const batch = items.slice(0, MAX_BATCH);
      const response = await fetch('/api/sync_queue', {
        method: 'POST', credentials: 'same-origin', cache: 'no-store',
        headers: { 'Content-Type': 'application/json', 'X-Clinic-Device': deviceId() },
        body: JSON.stringify(batch)
      });
      const contentType = response.headers.get('content-type') || '';
      if (!contentType.includes('application/json')) throw new Error('انتهت جلسة الدخول أو أن الخادم غير متاح');
      const result = await response.json();
      const rows = Array.isArray(result.results) ? result.results : [];
      const acknowledged = rows.filter(x => x.ok).map(x => x.op_id);
      await removeItems(acknowledged);
      const failed = rows.filter(x => !x.ok);
      for (const item of batch) {
        if (acknowledged.includes(item.op_id)) continue;
        const current = (await allItems()).find(x => x.op_id === item.op_id);
        if (current) { current.attempts = (current.attempts || 0) + 1; current.last_error = (failed.find(x => x.op_id === item.op_id) || {}).error || 'لم يؤكد الخادم العملية'; await updateItem(current); }
      }
      const remaining = await allItems();
      if (!remaining.length) await showStatus('اكتملت مزامنة العمليات المحفوظة', true);
      else await showStatus('تمت مزامنة المقبول؛ بقيت ' + remaining.length + ' عملية تحتاج إلى مراجعة أو إعادة محاولة');
      if (!remaining.length) setTimeout(() => showStatus('', false), 4500);
    } catch (error) {
      await showStatus('تعذّرت المزامنة — ستُعاد المحاولة تلقائياً: ' + (error && error.message ? error.message : 'انقطاع الاتصال'));
    } finally { syncing = false; }
  }

  // Optional declarative integration: mark a form with data-offline-table and
  // data-offline-action to queue its fields instead of losing them offline.
  document.addEventListener('submit', async function (event) {
    const form = event.target;
    if (!form || !form.matches || !form.matches('form[data-offline-table]')) return;
    if (navigator.onLine) return;
    event.preventDefault();
    const table = form.getAttribute('data-offline-table');
    const action = form.getAttribute('data-offline-action') || 'INSERT';
    const data = {};
    new FormData(form).forEach((value, key) => {
      if (value instanceof File) {
        // Files are deliberately not queued in this lightweight record queue.
        if (value.size) data.__offline_file_warning = 'يتعذر حفظ مرفقات الصور دون اتصال';
      } else data[key] = value;
    });
    try {
      await queueAction(table, action, data);
      alert(data.__offline_file_warning || 'حُفظت العملية محلياً وستُرسل عند عودة الاتصال.');
    } catch (e) { alert('تعذّر حفظ العملية محلياً: ' + e.message); }
  }, true);

  window.queueAction = queueAction;
  window.syncQueue = syncQueue;
  window.ClinicOffline = { ready: true, queueAction, syncQueue, getPending: allItems, deviceId };
  window.addEventListener('online', syncQueue);
  window.addEventListener('offline', () => showStatus('الاتصال بالخادم غير متاح حالياً — يمكن حفظ العمليات المعلّمة للعمل دون اتصال'));
  window.addEventListener('load', syncQueue);
  setInterval(syncQueue, 20000);
  if (!navigator.onLine) showStatus('أنت غير متصل — العمليات المعلّمة يمكن حفظها محلياً');
})();
"""

# Storage root: Termux keeps its historical location; the Android APK sets
# CLINIC_DATA_DIR to the app-private files/clinic directory before import.
_DATA_ROOT = os.environ.get("CLINIC_DATA_DIR") or os.path.expanduser("~/.termux/clinic")
DB_PATH = os.path.join(_DATA_ROOT, "clinic.db")
PORT    = 5000
REPORT_PORT = 5001
PHOTO_DIR = os.path.join(_DATA_ROOT, "photos")
REPORTS_DIR = os.path.join(_DATA_ROOT, "patient_reports")
os.makedirs(REPORTS_DIR, exist_ok=True)
FONT_DIR = os.path.join(_DATA_ROOT, "fonts")
_lock   = threading.Lock()

def _n(v):
    """Safe numeric cast — handles None, empty string, and text values from imports."""
    try: return float(v) if v is not None and str(v).strip() not in ('', 'None') else 0.0
    except: return 0.0

def _i(v):
    """Safe int cast via _n."""
    return int(_n(v))

# ── Simple session store (in-memory, keyed by cookie token) ──────────────────
import secrets as _secrets
_sessions = {}   # token -> {'user': username, 'ts': datetime}
SESSION_COOKIE = "clinic_user"
SESSION_HOURS  = 12

def _get_session_user(handler):
    """Return logged-in username from cookie, or None."""
    cookie_header = handler.headers.get("Cookie", "")
    for part in cookie_header.split(";"):
        part = part.strip()
        if part.startswith(SESSION_COOKIE + "="):
            token = part[len(SESSION_COOKIE)+1:].strip()
            entry = _sessions.get(token)
            if entry:
                age = (datetime.now() - entry["ts"]).total_seconds() / 3600
                if age < SESSION_HOURS:
                    return entry["user"]
                else:
                    _sessions.pop(token, None)
    return None

def _create_session(username):
    """Create a new session token for the user."""
    token = _secrets.token_hex(24)
    _sessions[token] = {"user": username, "ts": datetime.now()}
    return token

def _get_user_role(username):
    """Return role of user: admin|doctor|assistant|receptionist"""
    try:
        conn = get_db()
        try:
            row = conn.execute("SELECT role FROM users WHERE username=? AND (active=1 OR active IS NULL)", (username,)).fetchone()
            role = (row['role'] or '') if row else ''
        except Exception:
            role = ''          # column may not exist on old DB yet
        conn.close()
        if role: return role
        return 'admin' if username == 'admin' else 'assistant'
    except:
        return 'admin' if username == 'admin' else 'assistant'

def get_db():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False, timeout=10)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA busy_timeout=5000")
    return conn

def mkhash(s): return hashlib.md5(s.encode()).hexdigest()

def parse_memento_date(raw):
    """Parse Memento-exported dates (DD/MM/YYYY HH:MM:SS) to ISO YYYY-MM-DD HH:MM:SS."""
    if not raw or not str(raw).strip():
        return None
    raw = str(raw).strip()
    for fmt in ("%d/%m/%Y %H:%M:%S", "%d/%m/%Y %H:%M", "%d/%m/%Y",
                "%Y-%m-%dT%H:%M:%S", "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%d"):
        try:
            return datetime.strptime(raw, fmt).strftime("%Y-%m-%d %H:%M:%S")
        except ValueError:
            continue
    return None

def audit(conn, action, table, record_id, user, details=""):
    """Write an audit log entry. Caller must commit."""
    now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    try:
        conn.execute(
            "INSERT INTO audit_log (action,table_name,record_id,user_name,details,ts)"
            " VALUES (?,?,?,?,?,?)",
            (action, table, str(record_id) if record_id is not None else None, user, details, now)
        )
    except Exception:
        pass  # Never crash the main operation due to audit failure

def safe_redirect_url(url):
    """Encode URL safely for HTTP Location header"""
    try:
        url.encode('latin-1')
        return url
    except (UnicodeEncodeError, UnicodeDecodeError):
        if '?' in url:
            base, qs = url.split('?', 1)
            return base + '?' + quote(qs, safe='=&+_/')
        return quote(url, safe='/:?=&+_')

def _clinic_shifts(conn, clinic_n):
    """Returns (hours_configured: bool, shifts_by_day: {weekday: [(start,end),...]})."""
    hour_rows = conn.execute(
        "SELECT day_of_week, start_time, end_time FROM clinic_hours WHERE clinic_number=?",
        (clinic_n,)).fetchall()
    shifts_by_day = {}
    for r in hour_rows:
        shifts_by_day.setdefault(r['day_of_week'], []).append((r['start_time'], r['end_time']))
    return len(hour_rows) > 0, shifts_by_day


def _get_busy_ranges(conn, clinic_n, from_date_str):
    busy = conn.execute(
        "SELECT start_datetime, session_period FROM sessions "
        "WHERE clinic_number=? AND start_datetime IS NOT NULL "
        "AND COALESCE(session_status,'upcoming') != 'cancelled' "
        "AND start_datetime >= ?",
        (clinic_n, from_date_str)).fetchall()
    ranges = []
    for b in busy:
        try:
            bdt = datetime.fromisoformat((b['start_datetime'] or '').replace('T', ' ')[:16])
            bdt_end = bdt + timedelta(minutes=int(b['session_period'] or 30))
            ranges.append((bdt, bdt_end))
        except Exception:
            pass
    return ranges


def find_next_free_slot(conn, clinic_n, period, start_dt, max_days=14, day_window=None, only_weekday=None):
    """Shared slot-finding logic (also used by /api/next_free_slot for the booking
    picker UI) — walks forward in 15-min steps from start_dt looking for a gap of at
    least `period` minutes with no conflicting session in clinic `clinic_n`.

    If official working hours are configured for this clinic (see clinic_hours table),
    candidate slots must fit entirely within one configured shift for that weekday.
    If NO hours are configured for this clinic at all, every time of day is considered
    open (nothing is auto-restricted) — this only affects slot *search*, never manual
    session entry, which remains unrestricted regardless of these hours.

    day_window: optional ('HH:MM','HH:MM') to additionally restrict the search to a
    time-of-day range (e.g. "الفترة الصباحية"), on top of/independent from clinic_hours.

    only_weekday: optional Python weekday int (0=Monday..6=Sunday) to only consider a
    specific day of the week (e.g. "يوم الثلاثاء") — every other weekday is skipped
    entirely rather than returning whatever's chronologically nearest regardless of day.

    IMPORTANT: this NEVER returns a datetime earlier than the actual current moment,
    even if start_dt itself was in the past (e.g. the user asked for an hour that has
    already gone by today) — such requests are always clamped forward to "now"."""
    hours_configured, shifts_by_day = _clinic_shifts(conn, clinic_n)

    def _fits(slot_dt, slot_end_dt):
        if slot_dt.date() != slot_end_dt.date():
            return False
        if only_weekday is not None and slot_dt.weekday() != only_weekday:
            return False
        if day_window:
            if not (slot_dt.strftime('%H:%M') >= day_window[0] and slot_end_dt.strftime('%H:%M') <= day_window[1]):
                return False
        if not hours_configured:
            return True
        shifts = shifts_by_day.get(slot_dt.weekday(), [])
        if not shifts:
            return False  # this weekday has no configured shift at all -> closed
        s_str, e_str = slot_dt.strftime('%H:%M'), slot_end_dt.strftime('%H:%M')
        return any(s_str >= sh_start and e_str <= sh_end for sh_start, sh_end in shifts)

    now_dt = datetime.now()
    slot = max(start_dt, now_dt).replace(second=0, microsecond=0)
    mins_extra = 15 - (slot.minute % 15) if (slot.minute % 15) else 0
    slot += timedelta(minutes=mins_extra)
    # Searching for one specific weekday only needs many fewer 15-min steps but many
    # more days of range (e.g. "كل ثلاثاء لمدة ٨ أسابيع"), so widen the day budget.
    effective_max_days = max_days if only_weekday is None else max(max_days, 60)
    busy_ranges = _get_busy_ranges(conn, clinic_n, slot.strftime('%Y-%m-%d'))
    for _ in range(effective_max_days * 24 * 4):
        slot_end = slot + timedelta(minutes=period)
        conflict = any(slot < be and slot_end > bs for bs, be in busy_ranges)
        if not conflict and _fits(slot, slot_end):
            return slot
        slot += timedelta(minutes=15)
    return None


def list_free_slots_for_day(conn, clinic_n, period, target_date, day_window=None, max_results=12):
    """List ALL free slots on one specific date (not just the nearest one).
    Falls back to a sensible default window (09:00–21:00) if this clinic has no
    official hours configured at all, since listing literally 24h of slots isn't useful."""
    hours_configured, shifts_by_day = _clinic_shifts(conn, clinic_n)
    shifts = shifts_by_day.get(target_date.weekday())
    if hours_configured and not shifts:
        return []  # this weekday explicitly has no shift configured -> closed
    if not shifts:
        shifts = [('09:00', '21:00')]  # no hours configured anywhere for this clinic
    if day_window:
        # Intersect each shift with the requested morning/evening window
        clipped = []
        for sh_start, sh_end in shifts:
            s = max(sh_start, day_window[0]); e = min(sh_end, day_window[1])
            if s < e: clipped.append((s, e))
        shifts = clipped

    day_start = datetime.combine(target_date, datetime.min.time())
    now_dt = datetime.now()
    busy_ranges = _get_busy_ranges(conn, clinic_n, target_date.strftime('%Y-%m-%d'))
    busy_ranges = [(bs, be) for bs, be in busy_ranges if bs.date() == target_date]
    results = []
    for sh_start, sh_end in shifts:
        cur = day_start + timedelta(hours=int(sh_start[:2]), minutes=int(sh_start[3:5]))
        shift_end = day_start + timedelta(hours=int(sh_end[:2]), minutes=int(sh_end[3:5]))
        while cur + timedelta(minutes=period) <= shift_end and len(results) < max_results:
            cur_end = cur + timedelta(minutes=period)
            # Never list a slot that has already passed (relevant when target_date is today)
            if cur >= now_dt and not any(cur < be and cur_end > bs for bs, be in busy_ranges):
                results.append(cur)
            cur += timedelta(minutes=period)
    return results



# ── SMS ───────────────────────────────────────────────────
class _SafeSMSValues(dict):
    def __missing__(self, key):
        return ''

def format_sms_template(conn, key, default, **values):
    """Read an admin-editable SMS template and safely substitute named fields."""
    try:
        row = conn.execute("SELECT value FROM app_settings WHERE key=?", ('sms_template_' + key,)).fetchone()
        template = (row['value'] if row and row['value'] else default)
    except Exception:
        template = default
    try:
        return str(template).format_map(_SafeSMSValues({k: '' if v is None else str(v) for k, v in values.items()}))
    except Exception:
        return str(template)

def sms_patient_context(conn, patient_number):
    """Return reusable patient and account placeholders for SMS templates."""
    vals = {'patient_number': patient_number or '',
            'patient_first_name': '', 'patient_family_name': '', 'patient_phone': '',
            'patient_balance': 0, 'patient_total_cost': 0, 'patient_total_paid': 0}
    if patient_number in (None, ''):
        return vals
    try:
        row = conn.execute("SELECT first_name,family_name,phone FROM patients WHERE patient_number=?", (patient_number,)).fetchone()
        if row:
            vals.update(patient_first_name=row['first_name'] or '',
                        patient_family_name=row['family_name'] or '',
                        patient_phone=row['phone'] or '')
        sums = conn.execute("""SELECT COALESCE(SUM(total_cost),0), COALESCE(SUM(total_paid),0),
                            COALESCE(SUM(CASE WHEN remaining IS NOT NULL THEN remaining
                                ELSE MAX(COALESCE(total_cost,0)-COALESCE(total_paid,0),0) END),0)
                            FROM sessions WHERE patient_number=?""", (patient_number,)).fetchone()
        if sums:
            vals.update(patient_total_cost=round(_n(sums[0]),2), patient_total_paid=round(_n(sums[1]),2),
                        patient_balance=round(_n(sums[2]),2))
    except Exception:
        pass
    return vals

def send_sms(number, message):
    try:
        if os.environ.get("CLINIC_ANDROID_APP") == "1":
            from com.clinic.server import SmsBridge
            if SmsBridge.sendSms(str(number), str(message)):
                return True, "تم إرسال الرسالة عبر خدمة Android"
            return False, "تعذّر الإرسال؛ تحقق من صلاحية SMS ووجود شريحة SIM"
        result = subprocess.run(["termux-sms-send", "-n", number, message],
            capture_output=True, text=True, timeout=15)
        if result.returncode == 0:
            return True, "تم الإرسال"
        return False, result.stderr or "فشل الإرسال"
    except Exception as e:
        return False, str(e)


# ── SMS APPOINTMENT SYNC (بديل/تكميلي لمزامنة sync_engine عبر الواي فاي) ──
# فكرة العمل: عند إضافة موعد مستقبلي على جهاز، وإذا كانت مزامنة الـSMS مفعّلة،
# تُرسل رسالة نصية مُشفَّرة بصيغة بسيطة إلى أرقام الأجهزة الأخرى المُحدَّدة.
# كل جهاز يراقب صندوق الوارد (رسائل جديدة + القديمة التي وردت أثناء إغلاق
# البرنامج) عبر termux-sms-list، ويستخرج منها المواعيد ويضيفها محلياً،
# مع تفادي التكرار عبر row_hash وجدول sms_sync_seen.
SMS_SYNC_TAG = "CLINICSYNC1"
SMS_SYNC_POLL_SECONDS = 20


def _sms_sync_norm_number(n):
    """يقارن الأرقام بتجاهل الفراغات/الشرطات ورمز الدولة، للتعامل مع
    اختلاف صيغة الرقم بين المُرسِل (كما يظهر في السجل) والمُسجَّل يدوياً."""
    n = re.sub(r'[^0-9]', '', n or '')
    return n[-9:] if len(n) >= 9 else n


def sms_sync_enabled(conn):
    r = conn.execute("SELECT value FROM app_settings WHERE key='sms_sync_enabled'").fetchone()
    return bool(r and r['value'] == '1')


def sms_sync_broadcast_new_appointment(session_row):
    """تُستدعى بعد إضافة موعد مستقبلي جديد. تُرسل SMS بشكل غير حاجب
    (thread منفصل لكل رقم) حتى لا تُبطئ حفظ الموعد."""
    try:
        conn = get_db()
        if not sms_sync_enabled(conn):
            conn.close(); return
        targets = conn.execute(
            "SELECT phone_number FROM sms_sync_devices WHERE selected=1").fetchall()
        conn.close()
        if not targets:
            return
        payload = "~".join(str(session_row.get(k, '') or '') for k in
            ('row_hash', 'patient_label', 'patient_number', 'start_datetime',
             'treatment_type', 'tooth_number', 'session_period', 'clinic_number'))
        message = SMS_SYNC_TAG + "|" + payload
        for t in targets:
            num = t['phone_number']
            threading.Thread(target=smart_send_sms, args=(num, message, 'sync'), daemon=True).start()
    except Exception:
        pass


def _sms_sync_parse_and_apply(conn, body):
    """يُحلل رسالة مزامنة واحدة ويضيف الموعد محلياً إن لم يكن موجوداً."""
    try:
        payload = body.split("|", 1)[1]
        parts = payload.split("~")
        (row_hash, patient_label, patient_number, start_datetime,
         treatment_type, tooth_number, session_period, clinic_number) = (parts + [''] * 8)[:8]
        if not row_hash or not start_datetime:
            return
        exists = conn.execute("SELECT id FROM sessions WHERE row_hash=?", (row_hash,)).fetchone()
        if exists:
            return
        with _lock:
            conn.execute(
                """INSERT INTO sessions (row_hash, patient_label, patient_number, start_datetime,
                   treatment_type, tooth_number, session_period, clinic_number,
                   session_status, created_by, created_at)
                   VALUES (?,?,?,?,?,?,?,?,?,?,datetime('now'))""",
                (row_hash, patient_label, patient_number or None, start_datetime,
                 treatment_type, tooth_number, session_period or None,
                 clinic_number or 1, 'upcoming', 'sms_sync'))
            new_id = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
            audit(conn, 'CREATE', 'sessions', new_id, 'sms_sync', f'موعد مستلم عبر SMS — {patient_label}')
            conn.commit()
    except Exception:
        pass


def sms_sync_poll_once():
    """يفحص صندوق وارد الرسائل (الجديد والقديم) بحثاً عن رسائل مزامنة لم
    تُعالَج بعد، من أرقام مسجَّلة كأجهزة عيادة، ويطبّقها محلياً."""
    conn = get_db()
    try:
        if not sms_sync_enabled(conn):
            return
        device_rows = conn.execute("SELECT phone_number FROM sms_sync_devices").fetchall()
        known_numbers = {_sms_sync_norm_number(r['phone_number']) for r in device_rows}
        if not known_numbers:
            return
        if os.environ.get("CLINIC_ANDROID_APP") == "1":
            from com.clinic.server import SmsBridge
            messages = json.loads(str(SmsBridge.listInboxJson()))
        else:
            result = subprocess.run(
                ["termux-sms-list", "-l", "100", "-t", "inbox"],
                capture_output=True, text=True, timeout=20)
            if result.returncode != 0 or not result.stdout.strip():
                return
            messages = json.loads(result.stdout)
        for msg in messages:
            body = (msg.get('body') or '')
            if not body.startswith(SMS_SYNC_TAG + "|"):
                continue
            sender = msg.get('number') or msg.get('sender') or msg.get('address') or ''
            if _sms_sync_norm_number(sender) not in known_numbers:
                continue  # تجاهل أي رسالة بنفس الصيغة من رقم غير مسجَّل (أمان)
            sms_key = str(msg.get('_id') or msg.get('threadid', '') ) + ':' + str(msg.get('received') or msg.get('date') or '')
            seen = conn.execute("SELECT 1 FROM sms_sync_seen WHERE sms_key=?", (sms_key,)).fetchone()
            if seen:
                continue
            _sms_sync_parse_and_apply(conn, body)
            with _lock:
                conn.execute("INSERT OR IGNORE INTO sms_sync_seen (sms_key, processed_at) VALUES (?, datetime('now'))",
                             (sms_key,))
                conn.commit()
    except Exception:
        pass
    finally:
        conn.close()


def sms_sync_poll_loop():
    while True:
        try:
            sms_sync_poll_once()
        except Exception:
            pass
        time.sleep(SMS_SYNC_POLL_SECONDS)


def start_sms_sync_poller():
    threading.Thread(target=sms_sync_poll_loop, daemon=True).start()


# ── إرسال SMS ذكي: SIM محلي → ترحيل عبر واي فاي → صندوق انتظار ─────────
# يحل مشكلة الأجهزة التي لا تملك شريحة SIM (حواسب/أجهزة لوحية) بحيث لا
# تُفقَد الرسائل — سواء كانت رسائل مرضى/موردين ("general") أو رسائل
# مزامنة المواعيد ("sync").
LAN_RELAY_PORT = 8475          # منفذ UDP خاص بهذه الميزة فقط
LAN_ANNOUNCE_SECONDS = 12
LAN_PEER_TIMEOUT = 40           # اعتبار الجهاز "غير متصل" إن لم يُسمع منه خلال هذه المدة
SMS_OUTBOX_RETRY_SECONDS = 30
SMS_OUTBOX_MAX_ATTEMPTS = 200   # ~100 دقيقة عند فشل الترحيل المتكرر قبل التخلي

_lan_peers = {}       # device_id -> {'ip', 'has_sim', 'phone_number', 'last_seen'}
_lan_peers_lock = threading.Lock()
_sim_cache = {'has_sim': False, 'checked_at': 0}


def get_local_device_id():
    conn = get_db()
    try:
        r = conn.execute("SELECT value FROM app_settings WHERE key='local_device_id'").fetchone()
        if r and r['value']:
            return r['value']
        new_id = hashlib.md5((socket.gethostname() + str(time.time()) + str(os.getpid())).encode()).hexdigest()[:16]
        with _lock:
            conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES ('local_device_id',?)", (new_id,))
            conn.commit()
        return new_id
    finally:
        conn.close()


def device_has_sim(force=False):
    """يفحص وجود شريحة SIM جاهزة عبر termux-telephony-deviceinfo، مع تخزين
    مؤقت للنتيجة (الفحص عبر subprocess بطيء نسبياً) يُحدَّث كل ~60 ثانية."""
    now = time.time()
    if not force and (now - _sim_cache['checked_at'] < 60):
        return _sim_cache['has_sim']
    has_sim = False
    try:
        if os.environ.get("CLINIC_ANDROID_APP") == "1":
            from com.clinic.server import SmsBridge
            has_sim = bool(SmsBridge.hasSim())
        else:
            r = subprocess.run(["termux-telephony-deviceinfo"], capture_output=True, text=True, timeout=8)
            if r.returncode == 0 and r.stdout.strip():
                info = json.loads(r.stdout)
                has_sim = str(info.get('sim_state', '')).upper() == 'READY'
    except Exception:
        has_sim = False
    _sim_cache['has_sim'] = has_sim
    _sim_cache['checked_at'] = now
    return has_sim


def _outbox_enabled(conn, feature):
    key = 'sms_outbox_enabled_sync' if feature == 'sync' else 'sms_outbox_enabled_general'
    r = conn.execute("SELECT value FROM app_settings WHERE key=?", (key,)).fetchone()
    return bool(r and r['value'] == '1')


def _lan_fresh_peers():
    now = time.time()
    with _lan_peers_lock:
        return {k: v for k, v in _lan_peers.items() if now - v['last_seen'] <= LAN_PEER_TIMEOUT}


def sms_sync_device_is_on_lan(conn, phone_number):
    """هل الجهاز المرتبط برقم المزامنة هذا مرئي حالياً على الشبكة المحلية؟
    (إن كان كذلك، مزامنة sync_engine عبر الشبكة تكفي ولا حاجة لإرسال SMS)."""
    row = conn.execute("SELECT device_id FROM sms_sync_devices WHERE phone_number=?", (phone_number,)).fetchone()
    if not row or not row['device_id']:
        return False
    return row['device_id'] in _lan_fresh_peers()


def _lan_announce_loop():
    dev_id = get_local_device_id()
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    while True:
        try:
            conn = get_db()
            local_number = conn.execute("SELECT value FROM app_settings WHERE key='local_phone_number'").fetchone()
            local_number = local_number['value'] if local_number else ''
            conn.close()
            pkt = json.dumps({'type': 'CLINIC_CAP', 'device_id': dev_id,
                               'has_sim': device_has_sim(), 'phone_number': local_number,
                               'ts': time.time()}).encode()
            sock.sendto(pkt, ('<broadcast>', LAN_RELAY_PORT))
        except Exception:
            pass
        time.sleep(LAN_ANNOUNCE_SECONDS)


def _lan_listen_loop():
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    try:
        sock.bind(('0.0.0.0', LAN_RELAY_PORT))
    except Exception as ex:
        print(f"  [SMS Relay] failed to bind UDP {LAN_RELAY_PORT}: {ex}")
        return
    my_id = get_local_device_id()
    while True:
        try:
            raw, addr = sock.recvfrom(4096)
            pkt = json.loads(raw.decode())
            ptype = pkt.get('type')

            if ptype == 'CLINIC_CAP':
                dev_id = pkt.get('device_id')
                if not dev_id or dev_id == my_id:
                    continue
                with _lan_peers_lock:
                    _lan_peers[dev_id] = {'ip': addr[0], 'has_sim': bool(pkt.get('has_sim')),
                                           'phone_number': pkt.get('phone_number') or '',
                                           'last_seen': time.time()}
                # ربط الرقم بمعرف الجهاز تلقائياً أول مرة يُشاهَد فيها على الشبكة
                num = pkt.get('phone_number')
                if num:
                    conn = get_db()
                    try:
                        row = conn.execute("SELECT id,device_id FROM sms_sync_devices WHERE phone_number=?", (num,)).fetchone()
                        if row and row['device_id'] != dev_id:
                            with _lock:
                                conn.execute("UPDATE sms_sync_devices SET device_id=? WHERE id=?", (dev_id, row['id']))
                                conn.commit()
                    except Exception:
                        pass
                    finally:
                        conn.close()

            elif ptype == 'CLINIC_SMS_RELAY':
                feature = pkt.get('feature', 'general')
                conn = get_db()
                try:
                    if device_has_sim() and _outbox_enabled(conn, feature):
                        ok, _ = send_sms(pkt.get('number', ''), pkt.get('message', ''))
                        ack = json.dumps({'type': 'CLINIC_SMS_RELAY_ACK',
                                           'outbox_id': pkt.get('outbox_id'), 'ok': ok}).encode()
                        sock.sendto(ack, (addr[0], LAN_RELAY_PORT))
                finally:
                    conn.close()

            elif ptype == 'CLINIC_SMS_RELAY_ACK':
                oid = pkt.get('outbox_id')
                if oid:
                    conn = get_db()
                    with _lock:
                        conn.execute("UPDATE sms_outbox SET status=? WHERE id=?",
                                     ('sent' if pkt.get('ok') else 'pending', oid))
                        conn.commit()
                    conn.close()
        except Exception:
            pass


def smart_send_sms(number, message, feature='general'):
    """نقطة الإرسال الموحّدة لكل رسائل SMS في البرنامج (تذكيرات مرضى،
    دفعات، إشعارات موردين، ومزامنة المواعيد). تُقرِّر تلقائياً: إرسال
    مباشر (SIM محلي) ← ترحيل عبر جهاز آخر على الواي فاي ← تخزين بصندوق
    الانتظار لإعادة المحاولة لاحقاً. لا تُغيِّر شيئاً عن السلوك القديم إن
    كان صندوق الإرسال معطَّلاً لهذه الميزة."""
    conn = get_db()
    try:
        if feature == 'sync' and sms_sync_device_is_on_lan(conn, number):
            return True, 'لا حاجة لإرسال SMS — الجهاز متصل حالياً عبر الشبكة المحلية'

        if device_has_sim():
            return send_sms(number, message)

        if not _outbox_enabled(conn, feature):
            # نفس السلوك القديم: محاولة إرسال مباشرة (ستفشل بدون SIM)
            return send_sms(number, message)

        # لا يوجد SIM محلي وصندوق الإرسال مفعّل: أدخل الرسالة لصندوق
        # الانتظار، وحاول الترحيل فوراً إن وُجد جهاز آخر يملك SIM على الشبكة
        with _lock:
            conn.execute(
                "INSERT INTO sms_outbox (feature,phone_number,message,status,attempts,created_at) "
                "VALUES (?,?,?,'pending',0,datetime('now'))", (feature, number, message))
            outbox_id = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
            conn.commit()
        _try_relay_outbox_row(conn, outbox_id, feature, number, message)
        return True, 'تم وضع الرسالة في صندوق الانتظار للإرسال عند توفر جهاز مرتبط بشريحة'
    finally:
        conn.close()


def _try_relay_outbox_row(conn, outbox_id, feature, number, message):
    peers = _lan_fresh_peers()
    sim_peer = next((p for p in peers.values() if p['has_sim']), None)
    if not sim_peer:
        return False
    try:
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        pkt = json.dumps({'type': 'CLINIC_SMS_RELAY', 'outbox_id': outbox_id,
                           'feature': feature, 'number': number, 'message': message}).encode()
        sock.sendto(pkt, (sim_peer['ip'], LAN_RELAY_PORT))
        sock.close()
        with _lock:
            conn.execute("UPDATE sms_outbox SET status='relay_sent', attempts=attempts+1, last_attempt_at=datetime('now') WHERE id=?", (outbox_id,))
            conn.commit()
        return True
    except Exception:
        return False


def sms_outbox_retry_loop():
    while True:
        try:
            conn = get_db()
            rows = conn.execute(
                "SELECT * FROM sms_outbox WHERE status IN ('pending','relay_sent') AND attempts < ?",
                (SMS_OUTBOX_MAX_ATTEMPTS,)).fetchall()
            for row in rows:
                if device_has_sim():
                    ok, _ = send_sms(row['phone_number'], row['message'])
                    with _lock:
                        conn.execute("UPDATE sms_outbox SET status=?, attempts=attempts+1, last_attempt_at=datetime('now') WHERE id=?",
                                     ('sent' if ok else 'pending', row['id']))
                        conn.commit()
                    continue
                _try_relay_outbox_row(conn, row['id'], row['feature'], row['phone_number'], row['message'])
            # تنظيف الرسائل المتعثرة منذ زمن طويل (تجاوزت الحد الأقصى للمحاولات)
            conn.execute("UPDATE sms_outbox SET status='expired' WHERE status IN ('pending','relay_sent') AND attempts >= ?",
                         (SMS_OUTBOX_MAX_ATTEMPTS,))
            conn.commit()
            conn.close()
        except Exception:
            pass
        time.sleep(SMS_OUTBOX_RETRY_SECONDS)


def start_sms_relay_system():
    threading.Thread(target=_lan_announce_loop, daemon=True).start()
    threading.Thread(target=_lan_listen_loop, daemon=True).start()
    threading.Thread(target=sms_outbox_retry_loop, daemon=True).start()

# ── HTML HELPERS ──────────────────────────────────────────
FLOATING_WIDGETS = """
<!-- ══════════════════ FLOATING UI — FIXED ANDROID RTL ══════════════════ -->

<!-- Now-session mini panel -->
<div id="nowPanel" style="position:fixed;right:16px;bottom:80px;width:min(300px,calc(100vw - 32px));background:white;border-radius:12px;box-shadow:0 8px 28px rgba(0,0,0,.22);display:none;z-index:1200;overflow:hidden;border:1px solid #ddd">
  <div style="background:#2980b9;color:white;padding:10px 14px;font-weight:bold;font-size:13px;display:flex;justify-content:space-between;align-items:center">
    <span>⏱ الجلسة الحالية والقادمة</span>
    <span id="now_close" style="cursor:pointer;font-size:18px;line-height:1;padding:0 4px" onclick="document.getElementById('nowPanel').style.display='none';_nowOpen=false;">✕</span>
  </div>
  <div id="nowContent" style="padding:12px;font-size:13px;direction:rtl;max-height:50vh;overflow-y:auto">
    <div style="color:#999;text-align:center;padding:12px">جاري التحميل...</div>
  </div>
</div>

<!-- FAB row — fixed at bottom right -->
<div id="fabRow" style="position:fixed;right:16px;bottom:16px;display:flex;flex-direction:row-reverse;gap:10px;z-index:1300;align-items:center">
  <!-- Page-specific action buttons injected by JS -->
</div>

<style>
</style>

<script>
(function(){
/* ── state ── */
var _nowOpen=false;

/* ── helpers ── */
function byId(id){return document.getElementById(id);}
function closeAll(){
  if(_nowOpen){byId('nowPanel').style.display='none';_nowOpen=false;}
}

/* ── Page-aware FAB buttons (exactly up to 2, direct actions, no popup menu) ── */
function makePageFab(a, color){
  var el=document.createElement(a.href?'a':'div');
  el.style.cssText='width:52px;height:52px;background:'+color+';border-radius:50%;display:flex;align-items:center;justify-content:center;cursor:pointer;box-shadow:0 4px 14px rgba(0,0,0,.35);font-size:22px;flex-shrink:0;-webkit-tap-highlight-color:transparent;color:white;text-decoration:none';
  el.title=a.label;
  el.textContent=a.icon;
  el.className='page-fab';
  if(a.href) el.href=a.href;
  if(a.onclick){
    el.addEventListener('click',function(e){
      e.preventDefault();
      try{eval(a.onclick);}catch(ex){}
    });
  }
  return el;
}
function setPageFabs(actions){
  var row=byId('fabRow');
  row.querySelectorAll('.page-fab').forEach(function(el){el.remove();});
  var colors=['#2980b9','#8e44ad'];
  actions.forEach(function(a,i){
    row.appendChild(makePageFab(a, colors[i % colors.length]));
  });
}

/* ── Now-session panel ── */
function esc2(t){return String(t||'').replace(/[&<>"]/g,function(c){return({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'})[c];});}
function refreshNow(){
  fetch('/api/now_sessions').then(function(r){return r.json();}).then(function(d){
    var c=byId('nowContent'),h='';
    function mkCard(s,bg,bdr,label){
      var url='/sessions/'+s.id+'/edit';
      return '<a href="'+url+'" style="display:block;text-decoration:none;background:'+bg+';border:1px solid '+bdr+
        ';border-radius:8px;padding:9px 12px;margin-bottom:8px;cursor:pointer">'+
        '<div style="font-size:11px;color:'+bdr+';font-weight:bold;margin-bottom:3px">'+label+'</div>'+
        '<div style="font-weight:bold;font-size:14px;color:#1a6b3c">'+esc2(s.patient_name)+'</div>'+
        '<div style="font-size:12px;color:#555">'+esc2(s.time_str)+(s.treatment_type?' — '+esc2(s.treatment_type):'')+' </div>'+
        (s.tooth_number?'<div style="font-size:11px;color:#888">سن '+esc2(s.tooth_number)+'</div>':'')+
        '<div style="font-size:11px;color:#aaa;margin-top:3px">انقر للفتح ←</div>'+
        '</a>';
    }
    if(d.current) h+=mkCard(d.current,'#fff8f0','#e67e22','▶ الجلسة الحالية');
    if(!d.current) h='<div style="color:#999;text-align:center;padding:16px">لا توجد جلسة حالية</div>';
    c.innerHTML=h;
  }).catch(function(){byId('nowContent').innerHTML='<div style="color:#c00;padding:10px">خطأ في التحميل</div>';});
}
function refreshNext(){
  fetch('/api/now_sessions').then(function(r){return r.json();}).then(function(d){
    var c=byId('nowContent'),h='';
    if(d.next){
      var s=d.next,url='/sessions/'+s.id+'/edit';
      h='<a href="'+url+'" style="display:block;text-decoration:none;background:#f0f7ff;border:1px solid #2980b9;border-radius:8px;padding:9px 12px;cursor:pointer">'+
        '<div style="font-size:11px;color:#2980b9;font-weight:bold;margin-bottom:3px">⏭ الجلسة القادمة</div>'+
        '<div style="font-weight:bold;font-size:14px;color:#1a6b3c">'+esc2(s.patient_name)+'</div>'+
        '<div style="font-size:12px;color:#555">'+esc2(s.time_str)+(s.treatment_type?' — '+esc2(s.treatment_type):'')+'</div>'+
        (s.tooth_number?'<div style="font-size:11px;color:#888">سن '+esc2(s.tooth_number)+'</div>':'')+
        '<div style="font-size:11px;color:#aaa;margin-top:3px">انقر للفتح ←</div>'+
        '</a>';
    } else {
      h='<div style="color:#999;text-align:center;padding:16px">لا توجد جلسة قادمة اليوم</div>';
    }
    c.innerHTML=h;
  }).catch(function(){byId('nowContent').innerHTML='<div style="color:#c00;padding:10px">خطأ في التحميل</div>';});
}
var _nowMode='current';
function toggleNow(mode){
  mode=mode||'current';
  _nowMode=mode;
  var p=byId('nowPanel');
  _nowOpen=!_nowOpen;
  p.style.display=_nowOpen?'block':'none';
  if(_nowOpen){ if(mode==='next') refreshNext(); else refreshNow(); }
}
setInterval(function(){if(_nowOpen){ if(_nowMode==='next') refreshNext(); else refreshNow(); }}, 120000);

/* ── Page-aware FAB init ──
   EDIT / NEW FORMS  → 💾 حفظ only
   CALENDAR PAGE     → ⏱ current-session only (no calendar button)
   SESSION EDIT PAGE → ⏭ next-session (if current session is active now)
   ALL OTHER PAGES   → 📅 calendar + ⏱ current-session */
(function(){
  var path=window.location.pathname.replace(/[/]+$/,'');
  var SAVE_ONCLICK="(function(){var f=document.getElementById('mainForm')||document.querySelector('#mainForm,form[action]');if(f){if(f.requestSubmit)f.requestSubmit();else f.submit();}})()";

  // Edit / new forms: save only
  var isEditForm = path.match(/[/]edit$/) ||
    path==='/sessions/new' ||
    path==='/patients/new' ||
    path==='/lab/new' ||
    path==='/inventory/new' ||
    path==='/suppliers/new' ||
    path.match(/[/]new$/);

  if(isEditForm){
    setPageFabs([{icon:'💾', label:'حفظ', onclick: SAVE_ONCLICK}]);
    return;
  }

  // Calendar page: no calendar button, only current-session
  if(path==='/calendar'||path==='/schedule'){
    setPageFabs([{icon:'⏱', label:'الجلسة الحالية', onclick:"toggleNow('current')"}]);
    return;
  }

  // All other pages: calendar + current-session
  setPageFabs([
    {icon:'📅', label:'التقويم', href:'/calendar'},
    {icon:'⏱',  label:'الجلسة الحالية', onclick:"toggleNow('current')"}
  ]);
})();

/* ── Close AI chat on outside click/tap ── */
document.addEventListener('click',function(e){
  var keep=['fabRow','nowPanel'];
  var inside=keep.some(function(id){var el=byId(id);return el&&el.contains(e.target);});
  if(!inside)closeAll();
});

/* ── Nav hamburger toggle ── */
/* ── Generic read-only side panel (patient card / session picker / slot picker) ── */
/* ── Generic Enter-to-add tag chips (used for "سمات" / features fields) ──
   wrapId: container that holds the chips + the text input
   inputId: the free-text input where the user types and presses Enter
   hiddenId: hidden input that holds the final comma-separated value submitted with the form */
window.initTagChips=function(wrapId, inputId, hiddenId){
  var wrap=document.getElementById(wrapId);
  var inp=document.getElementById(inputId);
  var hid=document.getElementById(hiddenId);
  if(!wrap||!inp||!hid) return;
  function values(){
    return Array.prototype.slice.call(wrap.querySelectorAll('.tagchip')).map(function(c){return c.dataset.v;});
  }
  function sync(){ hid.value = values().join(', '); }
  function addChip(v){
    v=(v||'').trim();
    if(!v) return;
    if(values().indexOf(v)!==-1){ inp.value=''; return; }
    var c=document.createElement('span');
    c.className='tagchip'; c.dataset.v=v;
    c.style.cssText='background:#1a6b3c;color:white;border-radius:4px;padding:3px 8px;font-size:13px;cursor:pointer;margin:2px;white-space:nowrap';
    c.textContent=v+' ×';
    c.addEventListener('click',function(){ c.remove(); sync(); });
    wrap.insertBefore(c, inp);
    inp.value='';
    sync();
  }
  // pre-fill chips from hidden value (e.g. when editing an existing record)
  (hid.value||'').split(',').forEach(function(v){ if(v.trim()) addChip(v); });
  inp.addEventListener('keydown', function(e){
    if(e.key==='Enter'){ e.preventDefault(); addChip(inp.value); }
  });
  inp.addEventListener('blur', function(){ if(inp.value.trim()) addChip(inp.value); });
};

/* ── Debounced live search: navigates as the user types (no Enter needed) ── */
window.debounceSearch=function(input, urlBase, paramName){
  paramName = paramName || 'search';
  clearTimeout(input._dbTimer);
  input._dbTimer = setTimeout(function(){
    var v = input.value.trim();
    var url = urlBase + '?' + paramName + '=' + encodeURIComponent(v);
    if(window.location.pathname + window.location.search !== url) location.href = url;
  }, 500);
};

window.openSidePanel=function(url,title){
  var ov=document.getElementById('gsPanelOverlay');
  if(!ov){
    ov=document.createElement('div'); ov.id='gsPanelOverlay'; ov.className='gs-overlay';
    ov.innerHTML='<div class="gs-panel">'+
      '<div class="gs-panel-head"><span id="gsPanelTitle"></span><button type="button" onclick="closeSidePanel()" class="gs-panel-close">✕</button></div>'+
      '<iframe id="gsPanelFrame" class="gs-panel-frame"></iframe></div>';
    document.body.appendChild(ov);
    ov.addEventListener('click',function(e){ if(e.target===ov) closeSidePanel(); });
  }
  document.getElementById('gsPanelTitle').textContent=title||'';
  document.getElementById('gsPanelFrame').src=url;
  ov.style.display='flex';
};
window.closeSidePanel=function(){
  var ov=document.getElementById('gsPanelOverlay');
  if(ov) ov.style.display='none';
};
window.addEventListener('message',function(ev){
  if(ev.data && ev.data.gsPanelAction==='close') closeSidePanel();
});

/* ── Back button: browser history back, with a same-origin guard so it never
   leaves the app or lands on an external referrer ── */
window.goBack=function(){
  if(document.referrer && document.referrer.indexOf(window.location.origin)===0 && history.length>1){
    history.back();
  } else {
    location.href='/';
  }
};
(function(){
  var p=window.location.pathname.replace(/[/]+$/,'');
  var btn=document.getElementById('backBtn');
  if(btn && (p===''||p==='/')) btn.style.display='none';
})();

window.toggleNav=function(){
  var n=document.getElementById('mainNav');
  var btn=document.getElementById('navToggle');
  if(n&&n.classList.contains('open')){n.classList.remove('open');if(btn)btn.textContent='\u2630';}
  else if(n){n.classList.add('open');if(btn)btn.textContent='\u2715';}
};
(function(){
  var nav=document.getElementById('mainNav');
  if(nav){nav.querySelectorAll('a').forEach(function(a){
    a.addEventListener('click',function(){
      nav.classList.remove('open');
      var b=document.getElementById('navToggle');
      if(b)b.textContent='\u2630';
    });
  });}
})();

/* ── now_open: auto-set time & calc duration on save ── */
(function(){
  var params=new URLSearchParams(window.location.search);
  if(params.get('now_open')!=='1')return;
  var openTs=Date.now();
  var dtEl=document.getElementById('f_dt');
  if(dtEl&&!dtEl.value){
    var n=new Date();
    var pad=function(v){return v<10?'0'+v:v;};
    dtEl.value=n.getFullYear()+'-'+pad(n.getMonth()+1)+'-'+pad(n.getDate())+'T'+pad(n.getHours())+':'+pad(n.getMinutes());
  }
  var form=document.querySelector('form');
  if(form){
    form.addEventListener('submit',function(){
      var diff=Math.round((Date.now()-openTs)/60000);
      var spEl=document.getElementById('f_sp');
      if(spEl&&diff>0)spEl.value=diff;
    });
  }
})();

})(); /* end IIFE */
</script>"""

def html_login(error=''):
    err_html = f'<div class="alert alert-error" style="margin-bottom:14px">{error}</div>' if error else ''
    return f"""<!DOCTYPE html>
<html dir="rtl" lang="ar">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>تسجيل الدخول — عيادة د. ماهر</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;500;700;800&display=swap" rel="stylesheet">
<style>
*{{box-sizing:border-box;margin:0;padding:0}}
body{{font-family:'Tajawal','Segoe UI',system-ui,Arial,sans-serif;background:radial-gradient(circle at 30% 20%,#1a8a52 0%,#0f5c34 60%,#0a3d24 100%);direction:rtl;display:flex;align-items:center;justify-content:center;min-height:100vh;padding:16px}}
.card{{background:white;border-radius:20px;padding:36px 32px;max-width:360px;width:100%;box-shadow:0 20px 60px rgba(0,0,0,.35)}}
h2{{color:#0f6b3a;margin-bottom:6px;font-size:22px;font-weight:800;text-align:center}}
.sub{{color:#8a978f;font-size:13px;text-align:center;margin-bottom:26px}}
label{{display:block;font-size:12px;color:#5b6d64;margin-bottom:5px;font-weight:600}}
input{{width:100%%;padding:11px 13px;border:1.5px solid #dce3df;border-radius:10px;font-size:15px;direction:rtl;margin-bottom:16px;transition:border-color .15s,box-shadow .15s}}
input:focus{{border-color:#178a4c;outline:none;box-shadow:0 0 0 3px #e6f6ec}}
button{{width:100%%;background:linear-gradient(135deg,#178a4c,#0f6b3a);color:white;border:none;border-radius:10px;padding:12px;font-size:15px;font-weight:700;cursor:pointer;box-shadow:0 4px 14px rgba(15,107,58,.3);transition:transform .1s,opacity .15s}}
button:hover{{opacity:.92}}button:active{{transform:scale(.98)}}
.alert-error{{background:#fbe0de;color:#a3312a;border:1px solid #f5c1bd;padding:10px 14px;border-radius:9px;font-size:13px}}
</style>
</head>
<body>
<div class="card">
  <h2>🦷 عيادة د. ماهر</h2>
  <div class="sub">تسجيل الدخول إلى نظام الإدارة</div>
  {err_html}
  <form method="POST" action="/login">
    <div><label>اسم المستخدم</label><input name="username" autocomplete="username" autofocus></div>
    <div><label>كلمة المرور</label><input name="password" type="password" autocomplete="current-password"></div>
    <button type="submit">دخول</button>
  </form>
</div>
</body></html>"""

def html_page(title, body, current_user='', role='assistant'):
    is_admin = role == 'admin'
    is_doctor = role in ('admin', 'doctor')
    nav_audit = "<a href='/audit'>سجل النشاط</a>" if is_admin else ""
    nav_users = "<a href='/users'>المستخدمون</a>" if is_admin else ""
    nav_export = "<a href='/export'>تصدير/استيراد</a>" if is_admin else ""
    nav_inventory = "<a href='/inventory'>المستودع والموردون</a>"
    nav_suppliers = ""  # merged into inventory tab
    nav_treasury = "<a href='/treasury'>الصندوق المالي</a>" if is_admin else ""
    nav_stats = "<a href='/statistics'>الإحصائيات</a>" if is_admin else ""
    nav_dq = "<a href='/data-quality'>جودة البيانات</a>" if is_admin else ""
    nav_labs = "<a href='/labs/accounts'>حسابات المخابر</a><a href='/settings/sms_templates'>قوالب SMS</a>" if is_admin else ""
    nav_doctors = "<a href='/doctors'>الأطباء</a><a href='/doctors/accounts'>حسابات الأطباء</a><a href='/staff'>الطاقم والرواتب</a><a href='/payroll'>مستحقات نهاية الشهر</a>" if is_admin else ("<a href='/doctors/accounts'>حسابي المالي</a>" if role == 'doctor' else "")
    nav_hours = "<a href='/clinic-hours'>ساعات الدوام</a>" if is_admin else ""
    nav_choicelists = "<a href='/choicelists'>قوائم الاختيار (الاقتراحات)</a>" if is_admin else ""
    role_badge = f'<span style="font-size:10px;background:rgba(255,255,255,.2);border-radius:8px;padding:1px 7px;margin-left:4px">{role}</span>' if role else ''
    return f"""<!DOCTYPE html>
<html dir="rtl" lang="ar">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} — عيادة د. ماهر</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Tajawal:wght@400;500;700;800&display=swap" rel="stylesheet">
<style>
*{{box-sizing:border-box;margin:0;padding:0}}
:root{{--brand:#178a4c;--brand-dark:#0f6b3a;--brand-light:#e6f6ec;--radius:14px;--shadow:0 4px 16px rgba(15,45,30,.08)}}
body{{font-family:'Tajawal','Segoe UI',system-ui,Arial,sans-serif;background:#f2f6f4;color:#20302a;direction:rtl;padding-bottom:90px;-webkit-font-smoothing:antialiased}}
.topbar{{background:linear-gradient(135deg,var(--brand) 0%,var(--brand-dark) 100%);color:white;padding:0;position:sticky;top:0;z-index:300;box-shadow:0 2px 10px rgba(0,0,0,.12)}}
.topbar-inner{{display:flex;align-items:center;justify-content:space-between;padding:12px 14px;gap:8px}}
.topbar-back{{background:rgba(255,255,255,.12);border:none;color:white;font-size:18px;border-radius:8px;cursor:pointer;padding:4px 10px;flex-shrink:0;-webkit-tap-highlight-color:transparent}}
.topbar h1{{font-size:16px;font-weight:700;white-space:nowrap;flex-shrink:0;letter-spacing:.2px}}
.topbar-user{{font-size:11px;color:#d9f2e3;white-space:nowrap;flex-shrink:0}}
.topbar-hamburger{{display:none;background:none;border:none;color:white;font-size:22px;cursor:pointer;padding:2px 6px;flex-shrink:0;line-height:1}}
.topbar nav{{display:flex;flex-wrap:nowrap;overflow-x:auto;align-items:center;-webkit-overflow-scrolling:touch;scrollbar-width:none;padding:0 14px 10px}}
.topbar nav::-webkit-scrollbar{{display:none}}
.topbar nav a{{color:#d9f2e3;text-decoration:none;margin-left:14px;font-size:13px;white-space:nowrap;flex-shrink:0;padding:5px 2px;border-bottom:2px solid transparent;transition:color .15s,border-color .15s}}
.topbar nav a:hover{{color:white;border-color:rgba(255,255,255,.5)}}
.topbar nav a:first-child{{margin-left:0}}
.topbar-search-row{{padding:0 14px 10px}}
.topbar-search{{display:flex;width:100%;max-width:340px}}
.topbar-search input{{width:100%;padding:8px 14px;border-radius:20px;border:none;font-size:13px;direction:rtl;box-shadow:inset 0 1px 3px rgba(0,0,0,.08)}}
@media print{{.topbar,.no-print{{display:none !important}} body{{padding-bottom:0;background:white}} .card{{box-shadow:none;border:1px solid #ddd}}}}
@media(max-width:600px){{
  .topbar-hamburger{{display:block}}
  .topbar nav{{display:none;flex-direction:column;align-items:flex-start;padding:6px 14px 12px;gap:0;border-top:1px solid rgba(255,255,255,.15)}}
  .topbar nav.open{{display:flex}}
  .topbar nav a{{margin-left:0;padding:10px 0;font-size:15px;border-bottom:1px solid rgba(255,255,255,.1);width:100%}}
  .topbar nav a:last-child{{border-bottom:none}}
}}
.gs-overlay{{display:none;position:fixed;inset:0;background:rgba(10,25,18,.5);z-index:2000;align-items:flex-end;justify-content:center;backdrop-filter:blur(2px)}}
.gs-panel{{background:white;width:100%;max-width:480px;height:80vh;border-radius:18px 18px 0 0;display:flex;flex-direction:column;overflow:hidden;box-shadow:0 -8px 30px rgba(0,0,0,.25)}}
.gs-panel-head{{display:flex;justify-content:space-between;align-items:center;padding:12px 16px;background:linear-gradient(135deg,var(--brand),var(--brand-dark));color:white;flex-shrink:0}}
.gs-panel-close{{background:rgba(255,255,255,.15);border:none;border-radius:8px;color:white;font-size:18px;cursor:pointer;padding:2px 10px}}
.gs-panel-frame{{flex:1;border:none;width:100%}}
@media(orientation:landscape) and (min-width:700px){{
  .gs-overlay{{align-items:stretch;justify-content:flex-start}}
  .gs-panel{{max-width:420px;height:100vh;border-radius:0 18px 18px 0}}
}}
.container{{max-width:1100px;margin:18px auto;padding:0 14px 80px}}
.card{{background:white;border-radius:var(--radius);padding:20px;margin-bottom:18px;box-shadow:var(--shadow);border:1px solid rgba(15,45,30,.04)}}
.card h2{{color:var(--brand-dark);margin-bottom:14px;font-size:15px;font-weight:700;border-bottom:2px solid var(--brand-light);padding-bottom:10px;display:flex;align-items:center;justify-content:space-between}}
table{{width:100%%;border-collapse:collapse;font-size:13px}}
th{{background:linear-gradient(135deg,var(--brand),var(--brand-dark));color:white;padding:9px 10px;text-align:right;white-space:nowrap}}
th:first-child{{border-radius:8px 0 0 0}}th:last-child{{border-radius:0 8px 0 0}}
td{{padding:8px 10px;border-bottom:1px solid #eef2f0}}
tr:hover td{{background:var(--brand-light)}}
.btn{{display:inline-block;padding:8px 16px;border-radius:9px;border:none;cursor:pointer;font-size:13px;font-weight:600;text-decoration:none;transition:transform .1s,opacity .15s,box-shadow .15s;box-shadow:0 1px 3px rgba(0,0,0,.1)}}
.btn:active{{transform:scale(.97)}}
.btn-green{{background:linear-gradient(135deg,var(--brand),var(--brand-dark));color:white}}.btn-blue{{background:linear-gradient(135deg,#3498db,#2874a6);color:white}}
.btn-gray{{background:#8a97a3;color:white}}.btn-red{{background:linear-gradient(135deg,#e74c3c,#c0392b);color:white}}
.btn-orange{{background:linear-gradient(135deg,#e67e22,#c26a13);color:white}}
.btn:hover{{opacity:.9;box-shadow:0 3px 8px rgba(0,0,0,.15)}}.btn-sm{{font-size:11px;padding:5px 10px;border-radius:7px}}
input,select,textarea{{width:100%%;padding:9px 11px;border:1.5px solid #dce3df;border-radius:9px;font-size:14px;font-family:inherit;direction:rtl;transition:border-color .15s,box-shadow .15s;background:#fff}}
input:focus,select:focus,textarea:focus{{border-color:var(--brand);outline:none;box-shadow:0 0 0 3px var(--brand-light)}}
.form-row{{display:grid;grid-template-columns:1fr 1fr;gap:12px;margin-bottom:12px}}
.sec-box{{border-radius:var(--radius);padding:14px 14px 4px;margin-bottom:16px;border:1px solid rgba(0,0,0,.05)}}
.sec-box-title{{font-size:13px;font-weight:bold;color:var(--brand-dark);margin-bottom:10px;display:flex;align-items:center;gap:6px}}
.sec-box.sec-1{{background:#eef6f1}}
.sec-box.sec-2{{background:#fdf6ec}}
.sec-box.sec-3{{background:#eef3fb}}
.sec-box.sec-4{{background:#f6f1fa}}
.form-row.three{{grid-template-columns:1fr 1fr 1fr}}.form-row.one{{grid-template-columns:1fr}}
label{{display:block;font-size:12px;color:#5b6d64;margin-bottom:5px;font-weight:600}}
.badge{{display:inline-block;padding:3px 10px;border-radius:12px;font-size:11px;font-weight:600}}
.badge-green{{background:#d4f3df;color:#0f6b3a}}.badge-red{{background:#fbe0de;color:#a3312a}}
.val-display{{background:#f8faf9;border:1px solid #e9eeec;border-radius:9px;padding:7px 11px;min-height:32px;font-size:14px}}
.search-bar{{display:flex;gap:8px;margin-bottom:14px}}.search-bar input{{flex:1}}
.stat-grid{{display:grid;grid-template-columns:repeat(4,1fr);gap:12px;margin-bottom:16px}}
.stat{{background:white;border-radius:var(--radius);padding:16px;text-align:center;box-shadow:var(--shadow);border-top:3px solid var(--brand)}}
.stat .num{{font-size:27px;font-weight:800;color:var(--brand-dark)}}.stat .lbl{{font-size:12px;color:#7c8b83;margin-top:4px}}
.alert{{padding:13px 16px;border-radius:10px;margin-bottom:14px;font-size:14px;font-weight:600;box-shadow:0 2px 6px rgba(0,0,0,.05)}}
.alert-success{{background:#d4f3df;color:#0f6b3a;border:1px solid #b8e8c8}}
.alert-error{{background:#fbe0de;color:#a3312a;border:1px solid #f5c1bd}}
.fin-row{{display:grid;grid-template-columns:1fr 1fr 1fr;gap:10px;margin-bottom:10px}}
.fin-item{{background:#f8faf9;border-radius:10px;padding:13px;text-align:center;border:1px solid #eef2f0}}
.fin-item .val{{font-size:18px;font-weight:bold}}.fin-item .lbl{{font-size:11px;color:#7c8b83}}
.cal-grid{{display:grid;grid-template-columns:repeat(7,1fr);gap:3px;margin-bottom:16px}}
.cal-day{{background:white;border-radius:8px;padding:6px;min-height:60px;cursor:pointer;border:1px solid var(--brand-light);font-size:12px;transition:background .15s}}
.cal-day:hover{{background:var(--brand-light)}}.cal-day.today{{border:2px solid var(--brand);box-shadow:0 0 0 2px var(--brand-light)}}
.cal-day.has-sessions{{background:#d4f3df}}.cal-day .day-num{{font-weight:bold;color:var(--brand-dark);margin-bottom:2px}}
.cal-day .session-dot{{background:var(--brand-dark);color:white;border-radius:10px;padding:1px 5px;font-size:10px;display:inline-block}}
.modal{{display:none;position:fixed;top:0;left:0;width:100%%;height:100%;background:rgba(10,25,18,.5);z-index:2000;align-items:center;justify-content:center;backdrop-filter:blur(2px)}}
.modal-box{{background:white;border-radius:16px;padding:26px;max-width:380px;width:90%;box-shadow:0 12px 40px rgba(0,0,0,.25)}}
.modal-box h3{{color:var(--brand-dark);margin-bottom:16px}}.modal-btns{{display:flex;gap:10px;margin-top:16px;flex-wrap:wrap}}
@media(max-width:600px){{
  .form-row,.form-row.three{{grid-template-columns:1fr}}
  .stat-grid{{grid-template-columns:1fr 1fr}}
  .fin-row{{grid-template-columns:1fr}}
  .cal-grid{{grid-template-columns:repeat(7,1fr)}}
  table{{display:block;overflow-x:auto;-webkit-overflow-scrolling:touch;white-space:nowrap}}
  .container{{padding:0 8px 80px}}
  .card{{padding:14px}}
}}
</style>
</head>
<body>
<div class="topbar">
  <div class="topbar-inner">
    <button class="topbar-back" id="backBtn" onclick="goBack()" aria-label="رجوع" title="رجوع">→</button>
    <h1>🦷 عيادة</h1>
    {('<span class="topbar-user">👤 '+current_user+role_badge+'</span>') if current_user else ''}
    <button class="topbar-hamburger" id="navToggle" onclick="toggleNav()" aria-label="القائمة">☰</button>
  </div>
  <div class="topbar-search-row">
    <form class="topbar-search" action="/patients" method="GET">
      <input type="text" name="search" placeholder="🔍 بحث عن مريض..." oninput="if(typeof debounceSearch==='function')debounceSearch(this,'/patients')">
    </form>
  </div>
  <nav id="mainNav">
    <a href="/">الرئيسية</a>
    <a href="/patients">المرضى</a>
    <a href="/sessions">الجلسات</a>
    <a href="/lab">المخبر</a>
    {nav_labs}
    <a href="/calendar">التقويم</a>
    <a href="/schedule">المواعيد</a>
    {nav_inventory}
    {nav_suppliers}
    {nav_treasury}
    {nav_stats}
    {nav_dq}
    {nav_doctors}
    {nav_hours}
    {nav_choicelists}
    {nav_export}
    {nav_audit}
    {nav_users}
    <a href="/logout" style="color:#fca">خروج</a>
  </nav>
</div>
<div class="container" id="main-container">{body}</div>
<!-- SMS Modal -->
<div class="modal" id="smsModal">
  <div class="modal-box">
    <h3>📱 إرسال رسالة SMS</h3>
    <div style="margin-bottom:10px"><label>الرقم</label><input id="smsNumber" type="tel" placeholder="0912345678"></div>
    <div style="margin-bottom:10px"><label>الرسالة</label><textarea id="smsText" rows="3" placeholder="اكتب رسالتك..."></textarea></div>
    <div class="modal-btns">
      <button class="btn btn-green" onclick="submitSMS()">إرسال</button>
      <button class="btn btn-gray" onclick="document.getElementById('smsModal').style.display='none'">إلغاء</button>
    </div>
    <div id="smsResult" style="margin-top:10px;font-size:13px"></div>
  </div>
</div>
<!-- Confirm Delete Modal -->
<div class="modal" id="delModal">
  <div class="modal-box">
    <h3>تأكيد الحذف</h3>
    <p id="delMsg" style="color:#666;margin-bottom:16px">هل أنت متأكد؟</p>
    <div class="modal-btns">
      <button class="btn btn-red" id="delConfirm">حذف</button>
      <button class="btn btn-gray" onclick="document.getElementById('delModal').style.display='none'">إلغاء</button>
    </div>
  </div>
</div>
{FLOATING_WIDGETS}
<script>
function showSMS(number, defaultMsg){{
  document.getElementById('smsNumber').value = number || '';
  document.getElementById('smsText').value = defaultMsg || '';
  document.getElementById('smsResult').textContent = '';
  document.getElementById('smsModal').style.display = 'flex';
}}
function submitSMS(){{
  var num = document.getElementById('smsNumber').value.trim();
  var msg = document.getElementById('smsText').value.trim();
  if(!num || !msg){{ document.getElementById('smsResult').textContent='الرجاء إدخال الرقم والرسالة'; return; }}
  document.getElementById('smsResult').textContent = 'جاري الإرسال...';
  fetch('/api/send_sms', {{method:'POST', headers:{{'Content-Type':'application/json'}}, body:JSON.stringify({{number:num, message:msg}})}})
    .then(r=>r.json()).then(d=>{{
      document.getElementById('smsResult').textContent = d.ok ? '✅ تم الإرسال بنجاح' : '❌ ' + d.error;
      if(d.ok) setTimeout(()=>document.getElementById('smsModal').style.display='none', 1500);
    }}).catch(()=>document.getElementById('smsResult').textContent='خطأ في الإرسال');
}}
function confirmDel(msg, url, reload){{
  document.getElementById('delMsg').textContent = msg;
  document.getElementById('delModal').style.display = 'flex';
  document.getElementById('delConfirm').onclick = function(){{
    var did = document.getElementById('delConfirm').dataset.id || '';
    fetch(url, {{method:'POST', headers:{{'Content-Type':'application/json'}}, body: JSON.stringify({{id: did}})}})
      .then(()=>{{ document.getElementById('delModal').style.display='none'; if(reload) location.reload(); else location.href=reload; }})
      .catch(e=>alert('خطأ: '+e));
  }};
}}
setTimeout(()=>{{document.querySelectorAll('.alert').forEach(a=>{{a.style.transition='opacity 1s';a.style.opacity='0';setTimeout(()=>a.remove(),1000);}});}},3000);
function calcTotals(){{
  var mc=parseFloat(document.getElementById('f_mc')?.value)||0;
  var ec=parseFloat(document.getElementById('f_ec')?.value)||0;
  var n=parseFloat(document.getElementById('f_tcn')?.value)||1;
  var disc=parseFloat(document.getElementById('f_disc')?.value)||0;
  var tp=parseFloat(document.getElementById('f_tp')?.value)||0;
  var tc=mc*n+ec;
  var el_tc=document.getElementById('f_tc'); if(el_tc)el_tc.value=tc||'';
  var el_rm=document.getElementById('f_rm'); if(el_rm)el_rm.value=tc-disc-tp;
}}
// Offline queue is loaded as a separate file so it can be updated/tested independently.
// Alert auto-hide
setTimeout(function(){{document.querySelectorAll('.alert').forEach(function(a){{a.style.transition='opacity 1s';a.style.opacity='0';setTimeout(function(){{a.remove();}},1000);}});}},3000);
</script>
<script src="/offline_client.js" defer></script>
</body></html>"""

def al(msg, t='success'):
    if not msg: return ''
    if not isinstance(msg, str): msg = str(msg)
    labels = {
        'saved': 'تم الحفظ بنجاح', 'session_saved': 'تم حفظ الجلسة بنجاح',
        'lab_saved': 'تم حفظ طلب المخبر بنجاح', 'price_saved': 'تم حفظ السعر بنجاح',
        'deleted': 'تم الحذف', 'sms_sent': 'تم إرسال الرسالة',
        'name_required': 'الاسم مطلوب'
    }
    if msg in labels: msg = labels[msg]
    elif msg.startswith('added_'): msg = 'تمت الإضافة — رقم المريض ' + msg[6:]
    return f'<div class="alert alert-{t}">{msg}</div>'

# ── REQUEST HANDLER ───────────────────────────────────────
_DENTAL_CHART_JS = r"""
(function(){
  var CID = "__CID__";
  var PNUM = __PNUM__;
  var PID = "__PID__";
  var TT_LIST = __TTLIST_JSON__;
  var MAPS = __MAPS_JSON__;
  var EDITABLE = __EDITABLE__;
  var mode = 'current';
  var selected = [];
  var showPrimary = false;
  var SCALE = 2.5;
  var ZOOM = 1;
  var ZOOM_MIN = 0.6, ZOOM_MAX = 3;

  var DIAG_OPTS = __DIAGOPTS_JSON__;

  // ── قائمة حلقية عامة قابلة لإعادة الاستخدام ──
  // items: [{label, value, color, stroke, textColor}], onSelect(value, item)
  function DentalRingMenu(x, y, items, onSelect){
    var old = document.getElementById('__ringmenu_overlay');
    if(old) old.remove();
    var overlay = document.createElement('div');
    overlay.id = '__ringmenu_overlay';
    overlay.style.cssText = 'position:fixed;inset:0;z-index:500;background:rgba(0,0,0,.06)';
    document.body.appendChild(overlay);
    function close(){ overlay.remove(); }
    overlay.addEventListener('click', function(e){ if(e.target===overlay) close(); });
    var n = items.length || 1;
    var R = Math.min(120, 50 + n*8);
    var vw = window.innerWidth, vh = window.innerHeight;
    var cx = Math.max(R+42, Math.min(x, vw-R-42));
    var cy = Math.max(R+42, Math.min(y, vh-R-42));
    items.forEach(function(it, i){
      var ang = (i/n) * Math.PI*2 - Math.PI/2;
      var bx = cx + R*Math.cos(ang), by = cy + R*Math.sin(ang);
      var btn = document.createElement('div');
      btn.textContent = it.label;
      btn.style.cssText = 'position:fixed;left:'+bx+'px;top:'+by+'px;transform:translate(-50%,-50%);'
        +'width:60px;height:60px;border-radius:50%;display:flex;align-items:center;justify-content:center;'
        +'text-align:center;font-size:10.5px;line-height:1.15;padding:3px;box-sizing:border-box;cursor:pointer;'
        +'background:'+(it.color||'#fff')+';color:'+(it.textColor||'#222')+';'
        +'border:2px solid '+(it.stroke||'#ddd')+';box-shadow:0 3px 10px rgba(0,0,0,.28);user-select:none';
      btn.addEventListener('click', function(ev){ ev.stopPropagation(); close(); onSelect(it.value, it); });
      overlay.appendChild(btn);
    });
    var closeBtn = document.createElement('div');
    closeBtn.textContent = '✕';
    closeBtn.style.cssText = 'position:fixed;left:'+cx+'px;top:'+cy+'px;transform:translate(-50%,-50%);'
      +'width:32px;height:32px;border-radius:50%;background:#333;color:#fff;display:flex;align-items:center;'
      +'justify-content:center;cursor:pointer;font-size:14px;box-shadow:0 2px 8px rgba(0,0,0,.3);z-index:1';
    closeBtn.addEventListener('click', function(ev){ ev.stopPropagation(); close(); });
    overlay.appendChild(closeBtn);
    return {close:close};
  }
  window.DentalRingMenu = DentalRingMenu;

  var TT_COLORS = ['#3d6ba3','#c9762b','#5b8a4a','#8a4f9e','#b5482f','#3a8a86','#a3763d','#6a6a6a','#a33d6b'];
  function openDiagRing(n, x, y){
    var items = DIAG_OPTS.map(function(o){
      return {label:o[1], color:o[2], stroke:o[3], textColor:'#222', value:o[0]};
    });
    DentalRingMenu(x, y, items, function(key){
      var todayStr = new Date().toISOString().slice(0,10);
      fetch('/api/add_tooth_diagnosis', {method:'POST', headers:{'Content-Type':'application/json'},
        body: JSON.stringify({patient_number:PNUM, tooth_number:n, status:key, event_date:todayStr})})
        .then(function(){ location.reload(); });
    });
  }
  function openTreatmentRing(n, x, y){
    var items = TT_LIST.map(function(t, i){
      return {label:t, color:TT_COLORS[i%TT_COLORS.length], stroke:'#fff', textColor:'#fff', value:t};
    });
    DentalRingMenu(x, y, items, function(t){
      location.href = '/sessions/new?patient='+encodeURIComponent(PID||'')+'&tooth='+n+'&tt='+encodeURIComponent(t);
    });
  }
  var SURFACE_OPTS = ['healthy','caries','fractured'];
  var COND_BY_KEY = {};
  DIAG_OPTS.forEach(function(o){ COND_BY_KEY[o[0]] = {label:o[1], color:o[2], stroke:o[3]}; });
  var EXTRA_VISUAL = {
    filling_amalgam:{label:'حشوة أملغم',color:'#1a1a1a'},
    filling_composite:{label:'حشوة كومبوزيت',color:'#fdfcf8'},
    filling_gic:{label:'حشوة GIC',color:'#d9c48a'},
    rct:{label:'قناة معالَجة',color:'#e8829c'},
    crown_final:{label:'تاج (بانتظار مطابقة مادة المخبر)',color:'#b8843a'},
    post_fiber:{label:'وتد ألياف زجاجية',color:'#f2f0e8'},
    post_metal_cast:{label:'قلب ووتد معدني مصبوب',color:'#1a1a1a'},
    crown_zircon:{label:'تاج زيركون كامل',color:'#e07a2c'},
    crown_zircon_emax:{label:'زيركون مع ايماكس',color:'#c9b27a'},
    crown_ceramic:{label:'خزف',color:'#9aa0a6'},
    crown_metal:{label:'معدن',color:'#8a8f94'},
    bridge_pontic:{label:'جسر (فراغ مُعوَّض)',color:'#c9b27a'}
  };
  Object.keys(EXTRA_VISUAL).forEach(function(k){ COND_BY_KEY[k]=EXTRA_VISUAL[k]; });
  var SOURCE_LABEL = {diag:'تشخيص', session:'معالجة'};

  var UPPER = [18,17,16,15,14,13,12,11,21,22,23,24,25,26,27,28];
  var LOWER = [48,47,46,45,44,43,42,41,31,32,33,34,35,36,37,38];
  var UPPER_P = [55,54,53,52,51,61,62,63,64,65];
  var LOWER_P = [85,84,83,82,81,71,72,73,74,75];

  function isUpper(n){ var q=Math.floor(n/10); return q===1||q===2||q===5||q===6; }
  function mesialIsRight(n){ var q=Math.floor(n/10); return q===1||q===4; }

  function toothType(n){
    var l = n%10;
    if(l===1||l===2) return 'incisor';
    if(l===3) return 'canine';
    if(l===4||l===5) return 'premolar';
    return 'molar';
  }
  function shapesFor(type){
    if(type==='incisor') return {crown:'M8 4 C8 1 22 1 22 4 L21 14 Q15 19 9 14 Z',
      root:'M9 14 Q7.5 24 9.5 33 Q11.5 43 15 47 Q18.5 43 20.5 33 Q22.5 24 21 14 Z', neckY:14, apexY:46};
    if(type==='canine') return {crown:'M9 11 L15 2 L21 11 L19.5 18 Q15 22 10.5 18 Z',
      root:'M10.5 18 Q8.5 28 10 38 Q11.5 47 15 50 Q18.5 47 20 38 Q21.5 28 19.5 18 Z', neckY:18, apexY:49};
    if(type==='premolar') return {crown:'M8 7 Q11 2 15 4 Q19 2 22 7 L21 18 Q15 22 9 18 Z',
      root:'M11 18 L19 18 L16 41 L14 41 Z', neckY:18, apexY:40};
    return {crown:'M6 9 Q9 3 13 6 Q15 2 17 6 Q21 3 24 9 L23 20 Q15 25 7 20 Z',
      root:'M9 20 L21 20 L18 42 L17 29 L13 29 L12 42 Z', neckY:20, apexY:41};
  }
  var PREP_CROWN_PATH = 'M10 4 L20 4 L21 15 Q15 19 9 15 Z';

  function colorFor(key){ var c = COND_BY_KEY[key]; return c ? c.color : '#fdfcf8'; }
  function skey(v){ return v ? (v.key || v) : null; }   // يقبل سطحاً كسلسلة قديمة أو كائن {key,source}

  var patCounter = 0;
  function meshPattern(color){
    patCounter++;
    var id = 'meshpat_'+patCounter;
    var pat = '<pattern id="'+id+'" patternUnits="userSpaceOnUse" width="4" height="4" patternTransform="rotate(45)">'
      + '<line x1="0" y1="0" x2="0" y2="4" stroke="'+color+'" stroke-width="1.6"/></pattern>';
    return {id:id, defs:pat};
  }

  function toothShape(n, eff){
    var type = toothType(n);
    var sh = shapesFor(type);
    var status = eff ? eff.status : 'healthy';
    var extracted = status==='missing';
    var crownPath = sh.crown;

    var mesialRight = mesialIsRight(n);
    var surf = (eff && eff.surfaces) ? eff.surfaces : {};
    var mesialKey = skey(mesialRight ? surf['M'] : surf['D']);
    var distalKey = skey(mesialRight ? surf['D'] : surf['M']);
    var middleKey = skey(surf['O']) || skey(surf['B']) || skey(surf['L']);
    var baseColor = colorFor(status);
    var leftColor = mesialRight ? (distalKey?colorFor(distalKey):baseColor) : (mesialKey?colorFor(mesialKey):baseColor);
    var rightColor = mesialRight ? (mesialKey?colorFor(mesialKey):baseColor) : (distalKey?colorFor(distalKey):baseColor);
    var midColor = middleKey ? colorFor(middleKey) : baseColor;

    var defsExtra = '';
    var clipId = 'clip_'+n+'_'+Math.random().toString(36).slice(2,7);
    var bandsMarkup =
      '<clipPath id="'+clipId+'"><path d="'+crownPath+'"/></clipPath>'+
      '<g clip-path="url(#'+clipId+')">'+
        '<rect x="0" y="0" width="12" height="22" fill="'+leftColor+'"/>'+
        '<rect x="12" y="0" width="6" height="22" fill="'+midColor+'"/>'+
        '<rect x="18" y="0" width="12" height="22" fill="'+rightColor+'"/>'+
      '</g>'+
      '<path d="'+crownPath+'" fill="none" stroke="#c9d9d8" stroke-width="1.2"/>';

    // مادة التاج من مطابقة المخبر — تُرسم فوق الأسطح بشفافية جزئية (عدا المعدن)
    if(eff && eff.crown_material){
      var mm = eff.crown_material;
      if(mm==='crown_metal'){
        bandsMarkup += '<path d="'+crownPath+'" fill="'+colorFor('crown_metal')+'" stroke="#5c6266" stroke-width="1.2"/>';
      } else {
        var accent = mm==='crown_zircon' ? '#e07a2c' : (mm==='crown_zircon_emax' ? '#c9b27a' : '#9aa0a6');
        var pat = meshPattern(accent);
        defsExtra += pat.defs;
        bandsMarkup += '<path d="'+crownPath+'" fill="#fdfcf8" opacity="0.5" stroke="'+accent+'" stroke-width="1"/>'
          + '<path d="'+crownPath+'" fill="url(#'+pat.id+')" opacity="0.5"/>';
      }
    }

    var canal = '';
    if(eff && eff.pulp){
      var pc = COND_BY_KEY[eff.pulp==='rct' ? 'rct' : eff.pulp];
      var col = pc ? pc.color : '#d6362b';
      canal = '<line x1="15" y1="'+(sh.neckY+1)+'" x2="15" y2="'+(sh.apexY-1)+'" stroke="'+col+'" stroke-width="1.8" stroke-linecap="round"/>';
    }
    // قلب ووتد (معدني مصبوب أو ألياف): وتد بنصف القناة + تاج محضر صغير بنفس اللون، بدل التاج الطبيعي
    if(eff && eff.post){
      var postColor = eff.post==='post_metal_cast' ? '#1a1a1a' : '#f2f0e8';
      var midY = sh.neckY + (sh.apexY-sh.neckY)*0.45;
      canal += '<line x1="15" y1="'+(sh.neckY+1)+'" x2="15" y2="'+midY+'" stroke="'+postColor+'" stroke-width="2.8" stroke-linecap="round"/>';
      bandsMarkup = '<path d="'+PREP_CROWN_PATH+'" fill="'+postColor+'" stroke="#00000055" stroke-width="1"/>';
    }

    var body;
    if(extracted){
      body = '<g fill="none" stroke="#b9c3c2" stroke-width="1.4" stroke-dasharray="2.5 2.5"><path d="'+crownPath+'"/></g>';
    } else {
      body = '<path d="'+sh.root+'" fill="#e7cfa4" stroke="#c2a672" stroke-width="1"/>' + canal + bandsMarkup;
    }
    var dot = '';
    if(eff && eff.stage_dot){
      var dotColor = eff.stage_dot==='red' ? '#c0392b' : '#e0b400';
      dot = '<circle cx="26" cy="6" r="3.4" fill="'+dotColor+'" stroke="#fff" stroke-width="0.8"/>';
    }
    var flip = isUpper(n) ? 'transform="translate(0,50) scale(1,-1)"' : '';
    var W = Math.round(30*SCALE), H = Math.round(50*SCALE);
    return '<svg width="'+W+'" height="'+H+'" viewBox="0 0 30 50" style="width:'+W+'px;height:'+H+'px;display:block;flex-shrink:0"><defs>'+defsExtra+'</defs><g '+flip+'>'+body+'</g>'+dot+'</svg>';
  }

  function occlusalSvg(n, size, localSel, eff){
    var S=size, cx=S/2, cy=S/2, inner=S*0.34;
    var surf = (eff && eff.surfaces) ? eff.surfaces : {};
    function fillOf(k){ var v=skey(surf[k]); return v ? colorFor(v) : '#fdfcf8'; }
    function strokeOf(k){ return (localSel && localSel.indexOf(k)>=0) ? '#0f6e6e' : '#b7c7c6'; }
    function wOf(k){ return (localSel && localSel.indexOf(k)>=0) ? 3 : 1; }
    // اليسار/اليمين في هذه الصورة يجب أن يطابقا نفس الجهة الفعلية (أنسي/وحشي) كما تُرسم
    // على المنظر البانورامي لنفس السن، وإلا يبدو التحديد معكوساً بصرياً بين النافذتين
    var leftKey = mesialIsRight(n) ? 'D' : 'M';
    var rightKey = mesialIsRight(n) ? 'M' : 'D';
    return '<svg width="'+S+'" height="'+S+'" viewBox="0 0 '+S+' '+S+'">'+
      '<path data-surf="B" fill="'+fillOf('B')+'" stroke="'+strokeOf('B')+'" stroke-width="'+wOf('B')+'" d="M2 2 H'+(S-2)+' L'+(cx+inner/2)+' '+(cy-inner/2)+' H'+(cx-inner/2)+' Z"/>'+
      '<path data-surf="'+rightKey+'" fill="'+fillOf(rightKey)+'" stroke="'+strokeOf(rightKey)+'" stroke-width="'+wOf(rightKey)+'" d="M'+(S-2)+' 2 V'+(S-2)+' L'+(cx+inner/2)+' '+(cy+inner/2)+' V'+(cy-inner/2)+' Z"/>'+
      '<path data-surf="L" fill="'+fillOf('L')+'" stroke="'+strokeOf('L')+'" stroke-width="'+wOf('L')+'" d="M'+(S-2)+' '+(S-2)+' H2 L'+(cx-inner/2)+' '+(cy+inner/2)+' H'+(cx+inner/2)+' Z"/>'+
      '<path data-surf="'+leftKey+'" fill="'+fillOf(leftKey)+'" stroke="'+strokeOf(leftKey)+'" stroke-width="'+wOf(leftKey)+'" d="M2 '+(S-2)+' V2 L'+(cx-inner/2)+' '+(cy-inner/2)+' V'+(cy+inner/2)+' Z"/>'+
      '<rect data-surf="O" fill="'+fillOf('O')+'" stroke="'+strokeOf('O')+'" stroke-width="'+wOf('O')+'" x="'+(cx-inner/2)+'" y="'+(cy-inner/2)+'" width="'+inner+'" height="'+inner+'"/>'+
      '</svg>';
  }

  var SURFACE_LABELS = {O:'إطباقي',B:'دهليزي',L:'لساني/حنكي',M:'أنسي',D:'وحشي'};

  function render(){
    var m = MAPS[mode] || {};
    var grid = document.getElementById(CID+'_grid');
    var GAP = Math.round(6*SCALE/2.5);
    function buildRow(arr){
      var row = document.createElement('div');
      row.style.cssText='display:flex;flex-direction:row;justify-content:center;gap:0px;min-width:max-content;margin:0 auto';
      row.dir = 'ltr'; // الصفحة rtl تعكس ترتيب flex افتراضياً؛ نفرض LTR هنا ليطابق ترتيب المصفوفة الفعلي على الشاشة (اتجاه عقارب الساعة بدءاً من أعلى اليسار)
      arr.forEach(function(n,i){
        if(i===arr.length/2){ var gap=document.createElement('div'); gap.style.width=GAP+'px'; row.appendChild(gap); }
        var col=document.createElement('div');
        col.style.cssText='display:flex;flex-direction:column;align-items:center;flex-shrink:0;width:'+Math.round(30*SCALE)+'px;cursor:'+(EDITABLE?'pointer':'default');
        col.dataset.fdi=n;
        var eff = m[String(n)] || m[n];
        col.innerHTML = toothShape(n, eff) + '<div style="font-family:monospace;font-size:'+Math.round(9*SCALE*0.62)+'px;color:#888">'+n+'</div>';
        var pressTimer=null, longFired=false, hoverTimer=null;
        col.addEventListener('pointerdown', function(ev){
          longFired=false;
          var px=ev.clientX, py=ev.clientY;
          pressTimer=setTimeout(function(){ longFired=true; openTreatmentRing(n, px, py); },480);
        });
        col.addEventListener('pointerup', function(){ clearTimeout(pressTimer); });
        col.addEventListener('pointerleave', function(){ clearTimeout(pressTimer); clearTimeout(hoverTimer); });
        col.addEventListener('mouseenter', function(){
          if(window.matchMedia && window.matchMedia('(hover:hover)').matches){
            hoverTimer = setTimeout(function(){ openOcclusal(n, col, eff); }, 4000);
          }
        });
        col.addEventListener('mouseleave', function(){ clearTimeout(hoverTimer); });
        if(EDITABLE){
          col.addEventListener('click', function(ev){
            if(longFired){ longFired=false; return; }
            openDiagRing(n, ev.clientX, ev.clientY);
          });
        }
        row.appendChild(col);
      });
      return row;
    }
    grid.innerHTML='';
    grid.appendChild(buildRow(UPPER));
    if(showPrimary){
      var lbl1=document.createElement('div'); lbl1.style.cssText='text-align:center;font-size:11px;color:#1a6b3c;font-weight:bold;margin-top:6px'; lbl1.textContent='الأسنان المؤقتة';
      grid.appendChild(lbl1);
      grid.appendChild(buildRow(UPPER_P));
    }
    var divider=document.createElement('div');
    divider.style.cssText='height:8px;border-top:1.5px dashed #ccc;margin:6px 25%';
    grid.appendChild(divider);
    if(showPrimary){ grid.appendChild(buildRow(LOWER_P)); }
    grid.appendChild(buildRow(LOWER));
    renderLegend();
    markSelection();
  }

  function markSelection(){
    var grid=document.getElementById(CID+'_grid');
    grid.querySelectorAll('[data-fdi]').forEach(function(col){
      var n=parseInt(col.dataset.fdi);
      col.style.outline = selected.indexOf(n)>=0 ? '2px solid #1a6b3c' : 'none';
      col.style.borderRadius='4px';
    });
  }

  function toggleSel(n, col){
    var idx=selected.indexOf(n);
    if(idx>=0) selected.splice(idx,1); else selected.push(n);
    markSelection();
    updateSelBar();
  }

  function updateSelBar(){
    var bar=document.getElementById(CID+'_selbar');
    var panel=document.getElementById(CID+'_panel');
    if(selected.length===0){ bar.style.display='none'; panel.style.display='none'; return; }
    bar.style.display='flex';
    bar.innerHTML = 'المحدد: <b style="font-family:monospace">'+selected.slice().sort(function(a,b){return a-b;}).join('، ')+'</b>'
      + ' <button onclick="'+CID+'_openPanel()" style="background:#fff;color:#1a6b3c;border:none;border-radius:14px;padding:4px 10px;font-weight:bold;cursor:pointer">تحديد تشخيص</button>'
      + ' <span onclick="'+CID+'_clearSel()" style="text-decoration:underline;cursor:pointer;font-size:12px">مسح</span>';
  }

  window[CID+'_clearSel'] = function(){ selected=[]; markSelection(); updateSelBar(); };

  window[CID+'_openPanel'] = function(){
    var panel=document.getElementById(CID+'_panel');
    var todayStr = new Date().toISOString().slice(0,10);
    var html = '<div style="font-size:12px;color:#555;margin-bottom:8px">تاريخ التشخيص: '
      + '<input type="date" id="'+CID+'_date" value="'+todayStr+'" style="font-size:12px"></div>'
      + '<div style="display:flex;flex-wrap:wrap;gap:6px">';
    DIAG_OPTS.forEach(function(o){
      html += '<button onclick="'+CID+'_apply(\''+o[0]+'\')" style="border:1px solid #c9d9d8;background:#fff;'
        + 'border-radius:6px;padding:6px 10px;font-size:12px;cursor:pointer">'+o[1]+'</button>';
    });
    html += '</div>';
    panel.innerHTML = html;
    panel.style.display='block';
  };

  window[CID+'_apply'] = function(key){
    var dateEl = document.getElementById(CID+'_date');
    var edate = dateEl ? dateEl.value : '';
    var calls = selected.map(function(n){
      return fetch('/api/add_tooth_diagnosis', {method:'POST', headers:{'Content-Type':'application/json'},
        body: JSON.stringify({patient_number:PNUM, tooth_number:n, status:key, event_date:edate})});
    });
    Promise.all(calls).then(function(){ location.reload(); });
  };

  window[CID+'_delDiag'] = function(id){
    if(!confirm('حذف هذا التشخيص؟')) return;
    fetch('/api/delete_tooth_diagnosis', {method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({id:id})}).then(function(){ location.reload(); });
  };

  // ── نافذة المنظر الإطباقي (توقف ٤ ثوان بالماوس / لمس مطوّل) ──
  var occLocalSel = [];
  var occCurrentTooth = null;
  function openOcclusal(n, anchorEl, eff){
    var old = document.getElementById(CID+'_occpop');
    if(old) old.remove();
    occCurrentTooth = n; occLocalSel = [];
    var pop = document.createElement('div');
    pop.id = CID+'_occpop';
    pop.style.cssText = 'position:fixed;background:#fff;border-radius:10px;box-shadow:0 6px 22px rgba(0,0,0,.25);'
      + 'padding:10px;z-index:200;text-align:center;font-size:12px;max-width:240px';
    document.body.appendChild(pop);
    renderOccPop(eff);
    var r = anchorEl.getBoundingClientRect();
    var top = Math.max(10, r.top - 180);
    var left = Math.max(10, Math.min(r.left - 90, window.innerWidth-250));
    pop.style.top = top+'px'; pop.style.left = left+'px';
    setTimeout(function(){
      document.addEventListener('click', outsideOccClick, {capture:true, once:true});
    }, 50);
  }
  function outsideOccClick(e){
    var pop = document.getElementById(CID+'_occpop');
    if(pop && !pop.contains(e.target)) pop.remove();
  }
  function renderOccPop(eff){
    var pop = document.getElementById(CID+'_occpop');
    if(!pop) return;
    var srcNote = (eff && eff.source) ? (' — <span style="color:#1a6b3c">مصدر حالة السن: '+(SOURCE_LABEL[eff.source]||eff.source)+'</span>') : '';
    var html = '<div style="font-weight:bold;margin-bottom:4px">السن '+occCurrentTooth+' — منظر إطباقي</div>'
      + '<div style="font-size:10px;color:#777;margin-bottom:6px">'+srcNote+'</div>';
    html += '<div id="'+CID+'_occsvg"></div>';
    html += '<div id="'+CID+'_occsurftags" style="font-size:10px;color:#555;margin-top:6px;text-align:right"></div>';
    if(EDITABLE){
      html += '<div style="font-size:10px;color:#777;margin:6px 0">اختر سطحاً أو أكثر ثم حدد التشخيص</div>'
        + '<div id="'+CID+'_occapply" style="display:flex;flex-wrap:wrap;gap:4px;justify-content:center"></div>';
    }
    pop.innerHTML = html;
    document.getElementById(CID+'_occsvg').innerHTML = occlusalSvg(occCurrentTooth, 130, occLocalSel, eff);
    // وسوم توضّح مصدر كل سطح مشغول (تشخيص/معالجة)
    var tagsBox = document.getElementById(CID+'_occsurftags');
    var surf = (eff && eff.surfaces) ? eff.surfaces : {};
    var tagLines = [];
    Object.keys(SURFACE_LABELS).forEach(function(k){
      var v = surf[k];
      if(v && v.source){
        tagLines.push(SURFACE_LABELS[k]+': '+(COND_BY_KEY[v.key]?COND_BY_KEY[v.key].label:v.key)+' ('+(SOURCE_LABEL[v.source]||v.source)+')');
      }
    });
    tagsBox.innerHTML = tagLines.join('<br>');
    if(EDITABLE){
      document.getElementById(CID+'_occsvg').querySelectorAll('[data-surf]').forEach(function(el){
        el.style.cursor='pointer';
        el.onclick=function(){
          var k=el.dataset.surf; var idx=occLocalSel.indexOf(k);
          if(idx>=0) occLocalSel.splice(idx,1); else occLocalSel.push(k);
          renderOccPop(eff);
        };
      });
      var abox = document.getElementById(CID+'_occapply');
      SURFACE_OPTS.forEach(function(k){
        var o = COND_BY_KEY[k];
        var b = document.createElement('button');
        b.textContent = o.label;
        b.style.cssText='border:1px solid #c9d9d8;background:#fff;border-radius:6px;padding:4px 8px;font-size:11px;cursor:pointer';
        b.onclick=function(){
          if(occLocalSel.length===0){ alert('اختر سطحاً واحداً على الأقل'); return; }
          var today = new Date().toISOString().slice(0,10);
          var calls = occLocalSel.map(function(s){
            return fetch('/api/add_tooth_diagnosis', {method:'POST', headers:{'Content-Type':'application/json'},
              body: JSON.stringify({patient_number:PNUM, tooth_number:occCurrentTooth, status:k, surface:s, event_date:today})});
          });
          Promise.all(calls).then(function(){ location.reload(); });
        };
        abox.appendChild(b);
      });
    }
  }

  function renderLegend(){
    var bar=document.getElementById(CID+'_legend');
    var items = DIAG_OPTS.concat(Object.keys(EXTRA_VISUAL).map(function(k){return [k, EXTRA_VISUAL[k].label, EXTRA_VISUAL[k].color, '#0002'];}));
    bar.innerHTML = items.map(function(o){
      return '<span style="display:flex;align-items:center;gap:4px"><i style="width:10px;height:10px;border-radius:3px;'
        + 'display:inline-block;background:'+o[2]+';border:1px solid '+(o[3]||'#0002')+'"></i>'+o[1]+'</span>';
    }).join('') + '<span style="display:flex;align-items:center;gap:4px"><i style="width:10px;height:10px;border-radius:50%;background:#c0392b"></i>غير منتهٍ</span>'
    + '<span style="display:flex;align-items:center;gap:4px"><i style="width:10px;height:10px;border-radius:50%;background:#e0b400"></i>تثبيت مؤقت</span>';
  }

  // ── تكبير/تصغير + إزاحة أفقية/عمودية كاملة (أزرار + سحب بإصبع واحد
  // + قرص بإصبعين + عجلة الفأرة مع Ctrl) — يعمل يدوياً بالكامل دون الاعتماد
  // على تمرير المتصفح، لتفادي مشاكل قصّ المحتوى على شاشات الأندرويد الضيقة ──
  var PANX = 0, PANY = 0;
  function applyZoomTransform(){
    var g = document.getElementById(CID+'_grid');
    if(g) g.style.transform = 'translate(' + PANX.toFixed(1) + 'px,' + PANY.toFixed(1) + 'px) scale(' + ZOOM.toFixed(3) + ')';
  }
  function clampPan(){
    var wrap = document.getElementById(CID+'_gridwrap');
    var g = document.getElementById(CID+'_grid');
    if(!wrap || !g) return;
    var ww = wrap.clientWidth, wh = wrap.clientHeight;
    var gw = g.offsetWidth * ZOOM, gh = g.offsetHeight * ZOOM;
    var minX = Math.min(0, ww - gw), maxX = Math.max(0, ww - gw);
    var minY = Math.min(0, wh - gh), maxY = Math.max(0, wh - gh);
    PANX = Math.max(minX, Math.min(maxX, PANX));
    PANY = Math.max(minY, Math.min(maxY, PANY));
  }
  function zoomAt(newZoom, cx, cy){
    newZoom = Math.max(ZOOM_MIN, Math.min(ZOOM_MAX, newZoom));
    var contentX = (cx - PANX) / ZOOM, contentY = (cy - PANY) / ZOOM;
    ZOOM = newZoom;
    PANX = cx - contentX * ZOOM;
    PANY = cy - contentY * ZOOM;
    clampPan();
    applyZoomTransform();
  }
  window[CID+'_zoom'] = function(dir){
    var wrap = document.getElementById(CID+'_gridwrap');
    var cx = wrap ? wrap.clientWidth/2 : 0, cy = wrap ? wrap.clientHeight/2 : 0;
    zoomAt(ZOOM + dir*0.25, cx, cy);
  };
  function autoFitZoom(_retry){
    var wrap = document.getElementById(CID+'_gridwrap');
    var g = document.getElementById(CID+'_grid');
    if(!wrap || !g) return;
    g.style.transform = 'none';
    var gw = g.scrollWidth || g.offsetWidth;
    var gh = g.scrollHeight || g.offsetHeight;
    var ww = wrap.clientWidth;
    if(ww === 0 && (_retry||0) < 10){
      // الحاوية غير مقاسة بعد (مثلاً داخل تبويب/عنصر لم يُعرض كلياً) — أعد المحاولة
      setTimeout(function(){ autoFitZoom((_retry||0)+1); }, 60);
      return;
    }
    if(gh) wrap.style.height = Math.ceil(gh) + 'px';
    ZOOM = (ww > 0 && gw > ww) ? Math.max(ZOOM_MIN, ww / gw) : 1;
    PANX = Math.max(0, (ww - gw * ZOOM) / 2);
    PANY = 0;
    clampPan();
    applyZoomTransform();
  }
  (function(){
    var wrap = document.getElementById(CID+'_gridwrap');
    if(!wrap) return;
    wrap.style.touchAction = 'none';  // نتولى كل الإيماءات يدوياً (سحب + قرص) بدل تمرير المتصفح
    var pointers = {};
    var dragLast = null;
    var pinchStartDist = null, pinchStartZoom = 1;
    function dist(a, b){ var dx=a.x-b.x, dy=a.y-b.y; return Math.sqrt(dx*dx+dy*dy); }
    function mid(a, b){ return {x:(a.x+b.x)/2, y:(a.y+b.y)/2}; }
    wrap.addEventListener('pointerdown', function(e){
      try{ wrap.setPointerCapture(e.pointerId); }catch(x){}
      pointers[e.pointerId] = {x:e.clientX, y:e.clientY};
      var ids = Object.keys(pointers);
      if(ids.length === 1){
        dragLast = {x:e.clientX, y:e.clientY};
      } else if(ids.length === 2){
        dragLast = null;
        var pts = ids.map(function(id){ return pointers[id]; });
        pinchStartDist = dist(pts[0], pts[1]);
        pinchStartZoom = ZOOM;
      }
    });
    wrap.addEventListener('pointermove', function(e){
      if(!(e.pointerId in pointers)) return;
      pointers[e.pointerId] = {x:e.clientX, y:e.clientY};
      var ids = Object.keys(pointers);
      if(ids.length === 1 && dragLast){
        var dx = e.clientX - dragLast.x, dy = e.clientY - dragLast.y;
        PANX += dx; PANY += dy;
        dragLast = {x:e.clientX, y:e.clientY};
        clampPan();
        applyZoomTransform();
      } else if(ids.length === 2 && pinchStartDist){
        var pts = ids.map(function(id){ return pointers[id]; });
        var d = dist(pts[0], pts[1]);
        var rect = wrap.getBoundingClientRect();
        var m = mid(pts[0], pts[1]);
        zoomAt(pinchStartZoom * (d / pinchStartDist), m.x - rect.left, m.y - rect.top);
      }
    });
    function endPointer(e){
      delete pointers[e.pointerId];
      var ids = Object.keys(pointers);
      if(ids.length < 2) pinchStartDist = null;
      dragLast = (ids.length === 1) ? {x:pointers[ids[0]].x, y:pointers[ids[0]].y} : null;
    }
    wrap.addEventListener('pointerup', endPointer);
    wrap.addEventListener('pointercancel', endPointer);
    wrap.addEventListener('pointerleave', function(e){ if(e.pointerId in pointers) endPointer(e); });
    wrap.addEventListener('wheel', function(e){
      if(!e.ctrlKey) return;  // لا نتدخل بالتمرير العادي، فقط بإيماءة القرص (ctrlKey) على اللابتوب/الفأرة
      e.preventDefault();
      var rect = wrap.getBoundingClientRect();
      zoomAt(ZOOM - e.deltaY * 0.0025 * ZOOM, e.clientX - rect.left, e.clientY - rect.top);
    }, {passive:false});
    // يضبط التكبير تلقائياً ليلائم عرض الشاشة عند التحميل (مهم لشاشات
    // الأندرويد الضيقة كي لا يبقى نصف المخطط مخفياً خارج الشاشة)
    setTimeout(autoFitZoom, 0);
    window.addEventListener('resize', function(){ if(ZOOM<=ZOOM_MIN+0.01) autoFitZoom(); });
  })();

  var modeSel = document.getElementById(CID+'_mode');
  if(modeSel){ modeSel.onchange = function(){ mode = modeSel.value; render(); autoFitZoom(); }; }

  // ── إظهار الأسنان المؤقتة تلقائياً إن وُجد لها تشخيص/معالجة، حتى يُلغي
  // المستخدم ذلك يدوياً أو تُسجَّل كل الأسنان المؤقتة كمفقودة ──
  var PRIM_LS_KEY = 'dchart_showPrimary_' + PNUM;
  function primaryAutoShow(){
    var cur = MAPS['current'] || {};
    var allP = UPPER_P.concat(LOWER_P);
    var withData = allP.filter(function(n){ return !!(cur[String(n)] || cur[n]); });
    if(!withData.length) return {show:false, allMissing:false};
    var allMissing = withData.length === allP.length && withData.every(function(n){
      var e = cur[String(n)] || cur[n];
      return e && e.status === 'missing';
    });
    return {show:!allMissing, allMissing:allMissing};
  }
  var primToggle = document.getElementById(CID+'_primtoggle');
  (function(){
    var auto = primaryAutoShow();
    var stored = null;
    try { stored = window.localStorage.getItem(PRIM_LS_KEY); } catch(e){}
    if(auto.allMissing){
      showPrimary = false;
      try { window.localStorage.removeItem(PRIM_LS_KEY); } catch(e){}
    } else if(stored !== null){
      showPrimary = stored === '1';
    } else {
      showPrimary = auto.show;
    }
    if(primToggle) primToggle.checked = showPrimary;
  })();
  if(primToggle){
    primToggle.onchange = function(){
      showPrimary = primToggle.checked;
      try { window.localStorage.setItem(PRIM_LS_KEY, showPrimary ? '1' : '0'); } catch(e){}
      render();
      autoFitZoom();
    };
  }
  render();
})();
"""

class ClinicHandler(BaseHTTPRequestHandler):
    def log_message(self, *a): pass

    def _hp(self, title, body):
        """html_page wrapper that injects current_user automatically."""
        user = getattr(self, '_current_user', '')
        role = getattr(self, '_user_role', 'assistant')
        return html_page(title, body, user, role)

    def _role(self):
        return getattr(self, '_user_role', 'assistant')

    def _referer_path(self):
        """Path (+query) of the page that linked here, used to pre-fill the
        'return_to' hidden field so save can send the user back where they came from."""
        try:
            ref = self.headers.get('Referer', '')
            if not ref: return ''
            p = urlparse(ref)
            host_hdr = self.headers.get('Host', '')
            if host_hdr and p.netloc and p.netloc != host_hdr:
                return ''  # different origin — ignore
            path = p.path + (('?' + p.query) if p.query else '')
            # Don't loop back to the form page itself
            if path.rstrip('/') == self.path.split('?')[0].rstrip('/'):
                return ''
            return path
        except Exception:
            return ''

    def _return_to(self, data, default, msg_param=''):
        """After saving a card, return the user to the page they opened the form from
        (captured in the hidden 'return_to' field), instead of a fixed destination."""
        rt = (data.get('return_to') or '').strip()
        if rt and rt.startswith('/') and not rt.startswith('//'):
            sep = '&' if '?' in rt else '?'
            return f'{rt}{sep}{msg_param}' if msg_param else rt
        return default

    def _can(self, action):
        """Permission check."""
        r = self._role()
        if r == 'admin': return True
        # Only admin can delete or manage system settings
        if action in ('delete', 'manage_users', 'manage_clinics', 'view_logs', 'access_treasury'): return False
        # Assistants and doctors can view and edit all financials
        if action in ('view_financials', 'edit_discount'): return r in ('doctor', 'assistant')
        # Clinical editing: doctor and assistant
        if action == 'edit_session_clinical': return r in ('doctor', 'assistant')
        # Financial editing: doctor, assistant, receptionist (receptionist = paid only)
        if action == 'edit_session_financial': return r in ('doctor', 'assistant', 'receptionist')
        if action == 'write_features': return r in ('doctor', 'assistant', 'receptionist')
        return True

    def html(self, c, code=200):
        d = c.encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', 'text/html; charset=utf-8')
        self.send_header('Content-Length', len(d))
        self.end_headers(); self.wfile.write(d)

    def jsn(self, obj, code=200):
        d = json.dumps(obj, ensure_ascii=False).encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', 'application/json; charset=utf-8')
        self.send_header('Content-Length', len(d))
        self.end_headers(); self.wfile.write(d)

    def redir(self, url):
        self.send_response(302)
        self.send_header('Location', safe_redirect_url(url))
        self.end_headers()

    def body(self):
        n = int(self.headers.get('Content-Length', 0))
        if not n: return {}
        raw_bytes = self.rfile.read(n)
        ct = self.headers.get('Content-Type', '')
        if 'multipart/form-data' in ct:
            self._multipart_raw = raw_bytes  # store for photo extraction
            self._multipart_ct = ct
            import re as _re
            bm = _re.search(r'boundary=([^;\s]+)', ct)
            result = {}
            if bm:
                sep = ('--' + bm.group(1)).encode()
                for part in raw_bytes.split(sep):
                    if b'Content-Disposition' not in part: continue
                    if b'filename=' in part: continue
                    hdr_end = part.find(b'\r\n\r\n')
                    if hdr_end == -1: continue
                    hdr = part[:hdr_end].decode('utf-8', 'replace')
                    nm = _re.search(r'name="([^"]+)"', hdr)
                    if nm:
                        val = part[hdr_end+4:].rstrip(b'\r\n').decode('utf-8', 'replace')
                        result[nm.group(1)] = val
            return result
        raw = raw_bytes.decode('utf-8', 'replace')
        try: return json.loads(raw)
        except:
            r = {}
            for p in raw.split('&'):
                if '=' in p:
                    k, v2 = p.split('=', 1)
                    r[unquote(k.replace('+', ' '))] = unquote(v2.replace('+', ' '))
            return r

    def do_GET(self):
        pars = urlparse(self.path); path = pars.path.rstrip('/')
        qs = parse_qs(pars.query); q = lambda k: unquote(qs.get(k, [''])[0])

        # ── Login page ────────────────────────────────────
        if path == '/login':
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            d = html_login().encode('utf-8')
            self.send_header('Content-Length', len(d))
            self.end_headers(); self.wfile.write(d); return

        # ── Logout ────────────────────────────────────────
        if path == '/logout':
            cookie_header = self.headers.get("Cookie", "")
            for part in cookie_header.split(";"):
                part = part.strip()
                if part.startswith(SESSION_COOKIE + "="):
                    token = part[len(SESSION_COOKIE)+1:].strip()
                    _sessions.pop(token, None)
            self.send_response(302)
            self.send_header('Location', '/login')
            self.send_header('Set-Cookie', f'{SESSION_COOKIE}=; Max-Age=0; Path=/')
            self.end_headers(); return

        # ── Auth guard ────────────────────────────────────
        current_user = _get_session_user(self)
        if not current_user:
            self.send_response(302)
            self.send_header('Location', '/login')
            self.end_headers(); return

        self._current_user = current_user
        self._user_role = _get_user_role(current_user)
        if path == '/offline_client.js':
            try:
                js_data = OFFLINE_CLIENT_JS.encode('utf-8')
                self.send_response(200)
                self.send_header('Content-Type', 'application/javascript; charset=utf-8')
                self.send_header('Cache-Control', 'no-cache')
                self.send_header('Content-Length', str(len(js_data)))
                self.end_headers()
                self.wfile.write(js_data)
            except Exception as ex:
                self.send_error(500, str(ex))
            return
        try:
            conn = get_db(); m = q('msg'); e = q('err')
            if rx := re.match(r'/photo/(patient|session|doctor)/(\d+)/(\d+)$', path):
                self.serve_photo(rx[1], int(rx[2]), int(rx[3])); conn.close(); return
            elif rx := re.match(r'/photo/(patient|session|doctor)/(\d+)$', path):
                self.serve_photo(rx[1], int(rx[2]), 0); conn.close(); return
            elif rx := re.match(r'/gallery/patient/(\d+)$', path):
                self.pg_gallery_patient(conn, int(rx[1]))
            elif path == '/gallery': self.pg_gallery_all(conn)
            elif path in ('', '/'): self.pg_home(conn, m, e)
            elif path == '/patients': self.pg_patients(conn, q('search'), m, e)
            elif path == '/patients/new': self.pg_patient_form(conn)
            elif rx := re.match(r'/patients/(\d+)$', path): self.pg_patient(conn, int(rx[1]), m, e, embed=bool(q('embed')))
            elif rx := re.match(r'/patients/(\d+)/edit$', path): self.pg_patient_form(conn, int(rx[1]))
            elif path == '/sessions': self.pg_sessions(conn, q('search'), m, e)
            elif path == '/sessions/new': self.pg_session_form(conn, q('patient'), tooth=q('tooth'), tt=q('tt'))
            elif rx := re.match(r'/sessions/(\d+)/duplicate$', path): self.pg_session_form(conn, sid=int(rx[1]), duplicate=True)
            elif rx := re.match(r'/patients/(\d+)/duplicate$', path): self.pg_patient_form(conn, int(rx[1]), duplicate=True)
            elif rx := re.match(r'/lab/(\d+)/duplicate$', path): self.pg_lab_form(conn, lab_id=int(rx[1]), duplicate=True)
            elif rx := re.match(r'/sessions/(\d+)$', path): self.pg_session(conn, int(rx[1]), m, e)
            elif rx := re.match(r'/sessions/(\d+)/edit$', path): self.pg_session_form(conn, sid=int(rx[1]))
            elif path == '/lab': self.pg_lab(conn, q('search'), m, e)
            elif path == '/lab/new': self.pg_lab_form(conn, popup=bool(q('popup')), init_pnum=q('pnum'), init_tooth=q('tooth'))
            elif rx := re.match(r'/lab/(\d+)$', path): self.pg_lab_entry(conn, int(rx[1]), m, e)
            elif rx := re.match(r'/lab/(\d+)/edit$', path): self.pg_lab_form(conn, lab_id=int(rx[1]))
            elif path == '/lab/pricelist': self.pg_lab_pricelist(conn, m, e)
            elif path == '/labs/accounts': self.pg_lab_accounts(conn, m, e)
            elif path == '/settings/sms_templates': self.pg_sms_templates(conn, m, e)
            elif path == '/calendar': self.pg_calendar(conn, q('year'), q('month'))
            elif path == '/schedule': self.pg_schedule(conn, q('date'), m, e)
            elif path == '/api/check_clinic_conflict':
                from datetime import timedelta
                dt_s = q('dt'); clinic_n = int(q('clinic') or 1)
                period = int(q('period') or 30); sid = q('sid') or ''
                conflict_msg = None
                if dt_s and clinic_n:
                    try:
                        s_dt = datetime.fromisoformat(dt_s.replace('T',' ')[:16])
                        s_end = s_dt + timedelta(minutes=period)
                        existing = conn.execute(
                            "SELECT id, patient_label, start_datetime, session_period FROM sessions "
                            "WHERE clinic_number=? AND start_datetime IS NOT NULL AND id != ? "
                            "AND COALESCE(session_status,'upcoming') != 'cancelled'",
                            (clinic_n, int(sid) if sid else -1)).fetchall()
                        for ex in existing:
                            try:
                                ex_dt = datetime.fromisoformat((ex['start_datetime'] or '').replace('T',' ')[:16])
                                ex_p = int(ex['session_period'] or 30)
                                ex_end = ex_dt + timedelta(minutes=ex_p)
                                if s_dt < ex_end and s_end > ex_dt:
                                    conflict_msg = f"{ex['patient_label'] or '—'} ({str(ex['start_datetime'])[:16]})"
                                    break
                            except: continue
                    except Exception: pass
                conn.close()
                self.jsn({'conflict': conflict_msg}); return

            elif path == '/api/next_free_slot':
                clinic_n = int(q('clinic') or 1)
                period = int(q('period') or 30)
                slot = None
                try:
                    slot = find_next_free_slot(conn, clinic_n, period, datetime.now())
                except Exception:
                    pass
                conn.close()
                self.jsn({'slot': slot.strftime('%Y-%m-%dT%H:%M') if slot else None}); return


            elif path == '/api/check_patient_conflict':
                from datetime import timedelta
                dt_s = q('dt'); pnum = q('pnum') or ''
                period = int(q('period') or 30); sid = q('sid') or ''
                conflict = None
                if dt_s and pnum:
                    try:
                        s_dt = datetime.fromisoformat(dt_s.replace('T',' ')[:16])
                        s_end = s_dt + timedelta(minutes=period)
                        existing = conn.execute(
                            "SELECT id, patient_label, start_datetime, session_period, treatment_type FROM sessions "
                            "WHERE patient_number=? AND start_datetime IS NOT NULL AND id != ?",
                            (pnum, int(sid) if sid else -1)).fetchall()
                        for ex in existing:
                            try:
                                ex_dt = datetime.fromisoformat((ex['start_datetime'] or '').replace('T',' ')[:16])
                                ex_p = int(ex['session_period'] or 30)
                                ex_end = ex_dt + timedelta(minutes=ex_p)
                                if s_dt < ex_end and s_end > ex_dt:
                                    conflict = {'id': ex['id'], 'start_datetime': str(ex['start_datetime'])[:16],
                                                'treatment_type': ex['treatment_type'] or ''}
                                    break
                            except: continue
                    except Exception: pass
                conn.close()
                self.jsn({'conflict': conflict}); return
            elif path == '/api/now_sessions': self.api_now_sessions(conn)
            elif path == '/sessions/picker': self.pg_session_picker(conn, q('patient'), q('exclude'))
            elif path == '/calendar/slotpicker': self.pg_slot_picker(conn, q('clinic'), q('date'), q('sid'))
            elif path == '/export': self.pg_export(conn)
            elif path == '/audit': self.pg_audit(conn, q('table'), q('date_from'), q('date_to'))
            elif path == '/users': self.pg_users(conn, q('msg'), q('err'))
            elif path == '/inventory': self.pg_inventory(conn, q('search'), m, e)
            elif path == '/inventory/new': self.pg_inventory_form(conn)
            elif rx := re.match(r'/inventory/(\d+)/edit$', path): self.pg_inventory_form(conn, int(rx[1]))
            elif path == '/treasury': self.pg_treasury(conn, m, e)
            elif path == '/inventory/contacts': self.pg_inventory_contacts(conn, m, e)
            elif path == '/doctors': self.pg_doctors(conn, m, e)
            elif path == '/doctors/accounts': self.pg_doctor_accounts(conn, m, e)
            elif rx := re.match(r'/doctors/accounts/([^/]+)$', path): self.pg_doctor_sessions(conn, unquote(rx[1]), m, e)
            elif path == '/clinic-hours': self.pg_clinic_hours(conn, m, e)
            elif path == '/staff': self.pg_staff(conn, m, e)
            elif path == '/payroll': self.pg_payroll(conn, m, e)
            elif rx := re.match(r'/patients/(\d+)/photos$', path): self.pg_patient_photos(conn, int(rx[1]), m, e)
            elif rx := re.match(r'/photo/patient_extra/(\d+)$', path): self.serve_patient_photo(conn, int(rx[1]))
            elif path == '/suppliers': self.pg_suppliers(conn, m, e)
            elif rx := re.match(r'/suppliers/(\d+)$', path): self.pg_supplier_detail(conn, int(rx[1]), m, e)
            elif path == '/suppliers/new': self.pg_supplier_form(conn)
            elif rx := re.match(r'/suppliers/(\d+)/edit$', path): self.pg_supplier_form(conn, int(rx[1]))
            elif path == '/suppliers': self.pg_suppliers(conn, m, e)
            elif path == '/suppliers/new': self.pg_supplier_form(conn)
            elif rx := re.match(r'/suppliers/(\d+)/edit$', path): self.pg_supplier_form(conn, int(rx[1]))
            elif rx := re.match(r'/suppliers/(\d+)$', path): self.pg_supplier_account(conn, int(rx[1]), m, e)
            elif path == '/statistics': self.pg_statistics(conn, m, e)
            elif rx := re.match(r'/statistics/(\d+)$', path): self.pg_statistics_view(conn, int(rx[1]))
            elif path == '/data-quality': self.pg_data_quality(conn, m, e)
            elif path == '/choicelists': self.pg_choicelists(conn, q('msg'))
            elif rx := re.match(r'/export/(\w+)$', path): self.do_export(conn, rx[1])
            elif path == '/import': self.pg_import()
            else: self.html(self._hp("404", "<div class='card'><h2>الصفحة غير موجودة</h2></div>"), 404)
            conn.close()
        except Exception as ex:
            try: self.html(self._hp("خطأ", f"<div class='card'><div class='alert alert-error'>خطأ: {ex}</div></div>"))
            except: pass

    def do_POST(self):
        pars = urlparse(self.path); path = pars.path.rstrip('/')

        data = self.body()

        # ── Login POST ────────────────────────────────────
        if path == '/login':
            username = data.get('username', '').strip()
            password = data.get('password', '').strip()
            conn2 = get_db()
            row = conn2.execute(
                "SELECT password_hash FROM users WHERE username=? AND (active=1 OR active IS NULL)",
                (username,)).fetchone()
            conn2.close()
            if row and row['password_hash'] == hashlib.md5(password.encode()).hexdigest():
                token = _create_session(username)
                self.send_response(302)
                self.send_header('Location', '/')
                self.send_header('Set-Cookie',
                    f'{SESSION_COOKIE}={token}; Max-Age={SESSION_HOURS*3600}; Path=/; HttpOnly')
                self.end_headers()
            else:
                d = html_login('اسم المستخدم أو كلمة المرور غير صحيحة').encode('utf-8')
                self.send_response(200)
                self.send_header('Content-Type', 'text/html; charset=utf-8')
                self.send_header('Content-Length', len(d))
                self.end_headers(); self.wfile.write(d)
            return

        # ── Auth guard ────────────────────────────────────
        current_user = _get_session_user(self)
        if not current_user:
            self.send_response(302)
            self.send_header('Location', '/login')
            self.end_headers(); return

        self._current_user = current_user
        self._user_role = _get_user_role(current_user)

        try:
            conn = get_db()

            # ── SEND SMS ──────────────────────────────────
            if path == '/api/send_sms':
                number   = data.get('number', '').strip()
                message  = data.get('message', '').strip()
                sms_type = data.get('sms_type', '').strip()       # 'reminder' | 'payment'
                sid_sms  = data.get('session_id', '').strip()
                sid_list = data.get('session_ids') if isinstance(data.get('session_ids'), list) else ([sid_sms] if sid_sms else [])
                if not number or not message:
                    conn.close(); self.jsn({'ok': False, 'error': 'الرقم والرسالة مطلوبان'}); return
                ok, msg2 = smart_send_sms(number, message, 'general')
                if ok and sid_list:
                    with _lock:
                        for _sid in sid_list:
                            if sms_type == 'payment':
                                conn.execute('UPDATE sessions SET payment_sms_sent=COALESCE(payment_sms_sent,0)+1 WHERE id=?', (str(_sid),))
                            elif sms_type == 'reminder':
                                conn.execute('UPDATE sessions SET reminder_sms_count=COALESCE(reminder_sms_count,0)+1 WHERE id=?', (str(_sid),))
                            elif sms_type == 'doctor_reminder':
                                conn.execute('UPDATE sessions SET doctor_reminder_sms_count=COALESCE(doctor_reminder_sms_count,0)+1 WHERE id=?', (str(_sid),))
                        conn.commit()
                conn.close(); self.jsn({'ok': ok, 'error': msg2 if not ok else ''}); return

            # ── DELETE ────────────────────────────────────
            elif path == '/api/delete_patient':
                if not self._can('delete'):
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    audit(conn, 'DELETE', 'patients', data.get('id'), current_user, '')
                    conn.execute("DELETE FROM patients WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return
            elif path == '/api/delete_photo':
                ok = self.delete_photo(data.get('kind',''), data.get('eid',0), data.get('idx',0))
                self.jsn({'ok': ok}); conn.close(); return

            elif path == '/api/delete_session':
                if not self._can('delete'):
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    audit(conn, 'DELETE', 'sessions', data.get('id'), current_user, '')
                    conn.execute("DELETE FROM sessions WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/delete_lab':
                if not self._can('delete'):
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    audit(conn, 'DELETE', 'lab_orders', data.get('id'), current_user, '')
                    conn.execute("DELETE FROM lab_orders WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            # ── حالة تلوين القناة على المخطط البصري الكبير لبطاقة الجلسة (أحمر/أبيض/وردي/منقط) ──
            elif path == '/api/tooth_endo_status':
                try: pnum = int(data.get('patient_number') or 0)
                except Exception: pnum = 0
                tooth = str(data.get('tooth_number') or '').strip()
                if not pnum or not tooth:
                    conn.close(); self.jsn({'ok': False, 'error': 'بيانات ناقصة'}); return
                status = self._dental_canal_status(conn, pnum, tooth)
                conn.close(); self.jsn({'ok': True, 'status': status}); return

            # ── إضافة سريعة لسجل مخبر من داخل بطاقة الجلسة (القسم البصري) —
            # نوع التعويض وعدد القطع يُختاران، وبقية البيانات (المريض/السن/التاريخ)
            # مُستقاة من بطاقة الجلسة نفسها بدل فتح نافذة منفصلة ──
            elif path == '/api/add_lab_quick':
                label = (data.get('patient_label') or '').strip()
                lab_name = (data.get('lab_name') or '').strip()
                lab_id = (data.get('lab_id') or '').strip()
                work_type = (data.get('work_type') or '').strip()
                pieces = (data.get('pieces_count') or '').strip()
                tooth = (data.get('tooth_number') or '').strip()
                send_date = (data.get('send_date') or '').strip() or datetime.now().strftime('%Y-%m-%d')
                try: pnum = int(data.get('patient_number') or (label.split()[0] if label else 0))
                except Exception: pnum = None
                if not work_type or not pnum or not lab_id:
                    conn.close(); self.jsn({'ok': False, 'error': 'حساب المخبر ونوع التعويض والمريض مطلوبة'}); return
                total_price = (data.get('total_price') or '').strip()
                try:
                    if total_price and float(total_price) == 0: total_price = ''
                except Exception:
                    pass
                if not total_price:
                    # لم يُرسل سعر صالح من الواجهة — نحتسبه من مكتبة أسعار المخبر كحل احتياطي
                    _pr = conn.execute(
                        "SELECT cost_usd FROM lab_pricelist WHERE TRIM(work_name)=TRIM(?) AND lab_id=?",
                        (work_type, lab_id or -1)).fetchone()
                    if _pr and _pr['cost_usd']:
                        try: total_price = str(round(float(_pr['cost_usd']) * float(pieces or 1), 2))
                        except Exception: total_price = ''
                try: total_price_val = float(total_price) if total_price else None
                except Exception: total_price_val = None
                with _lock:
                    rh = mkhash(f"{work_type}|{label}|{tooth}|{send_date}|{datetime.now().isoformat()}")
                    cur = conn.execute("""INSERT INTO lab_orders
                        (row_hash,lab_name,lab_id,patient_label,patient_number,work_type,pieces_count,tooth_number,
                         send_date,total_price,created_by,created_at)
                        VALUES (?,?,?,?,?,?,?,?,?,?,?,datetime('now'))""",
                        (rh, lab_name or None, lab_id or None, label or None, pnum, work_type, pieces or None, tooth or None,
                         send_date, total_price_val, current_user))
                    conn.commit()
                    new_lid = cur.lastrowid
                    audit(conn, 'CREATE', 'lab_orders', new_lid, current_user, f'patient={label}')
                    conn.commit()
                if data.get('send_sms') and lab_id:
                    try:
                        _la = conn.execute("SELECT name,phone FROM lab_accounts WHERE id=?", (lab_id,)).fetchone()
                        _lp = str((_la['phone'] if _la else '') or '').strip()
                        if _lp:
                            _pr_sms = conn.execute("SELECT cost_usd FROM lab_pricelist WHERE lab_id=? AND TRIM(work_name)=TRIM(?)", (lab_id, work_type)).fetchone()
                            _price_sms = round(_n(_pr_sms['cost_usd']) * max(1, _i(pieces or 1)), 2) if _pr_sms else _n(total_price_val)
                            _lab_totals = conn.execute('SELECT COALESCE(SUM(total_price),0),COALESCE(SUM(paid),0) FROM lab_orders WHERE lab_id=?',(lab_id,)).fetchone()
                            _lab_total_amount = round(_n(_lab_totals[0]),2)
                            _lab_total_paid = round(_n(_lab_totals[1]),2)
                            _lab_account_balance = round(_lab_total_amount-_lab_total_paid,2)
                            _lp_row = conn.execute('SELECT first_name,family_name FROM patients WHERE patient_number=?',(pnum,)).fetchone()
                            _lp_name = ((str(_lp_row['first_name'] or '')+' '+str(_lp_row['family_name'] or '')).strip() if _lp_row else re.sub(r'^\s*\d+\s*', '', str(label or '')).strip())
                            _lab_ctx = sms_patient_context(conn, pnum)
                            _lm = format_sms_template(conn,'lab','يوجد عمل جديد: {work_type} — المريض {patient_name} — السعر {price}$',**_lab_ctx,work_type=work_type,patient_name=_lp_name,price=_price_sms,paid=data.get('paid') or 0,lab_balance=_lab_account_balance,lab_total_amount=_lab_total_amount,lab_total_paid=_lab_total_paid,order_balance=round(float(_price_sms or 0)-float(data.get('paid') or 0),2),lab_name=_la['name'] if _la else '',lab_phone=_lp,tooth_number=data.get('tooth_number',''),pieces_count=data.get('pieces_count',''),lab_order_id=new_lid,send_date=datetime.now().strftime('%Y-%m-%d'))
                            _ok, _ = smart_send_sms(_lp, _lm, 'general')
                            if _ok: conn.execute("UPDATE lab_orders SET lab_sms_sent_count=COALESCE(lab_sms_sent_count,0)+1 WHERE id=?", (new_lid,)); conn.commit()
                    except Exception as _ex: print('[Quick Lab SMS]', _ex)
                _txt = work_type + (' سن'+tooth if tooth else '') + (' ('+send_date+')' if send_date else '')
                conn.close()
                self.jsn({'ok': True, 'lab': {
                    'id': new_lid, 'pnum': pnum or 0, 'work': work_type, 'tooth': tooth,
                    'date': send_date, 'plabel': label, 'txt': _txt,
                }}); return

            # ── المخطط السني: إضافة/حذف تشخيص مؤرَّخ (بطاقة المريض) ──
            elif path == '/api/add_tooth_diagnosis':
                pnum = data.get('patient_number')
                tooth = data.get('tooth_number')
                status = (data.get('status') or '').strip()
                surface = (data.get('surface') or '').strip() or None
                edate = (data.get('event_date') or '').strip() or datetime.now().strftime('%Y-%m-%d')
                if not pnum or not tooth or not status:
                    conn.close(); self.jsn({'ok': False, 'error': 'بيانات ناقصة'}); return
                with _lock:
                    cur = conn.execute(
                        "INSERT INTO tooth_diagnoses (patient_number,tooth_number,surface,status,event_date,created_by) VALUES (?,?,?,?,?,?)",
                        (pnum, tooth, surface, status, edate, current_user))
                    conn.commit()
                    new_id = cur.lastrowid
                    audit(conn, 'CREATE', 'tooth_diagnoses', new_id, current_user, f'سن {tooth} — {status}')
                    conn.commit()
                conn.close(); self.jsn({'ok': True, 'id': new_id}); return

            elif path == '/api/delete_tooth_diagnosis':
                with _lock:
                    audit(conn, 'DELETE', 'tooth_diagnoses', data.get('id'), current_user, '')
                    conn.execute("DELETE FROM tooth_diagnoses WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            # ── SAVE PATIENT ──────────────────────────────
            elif path == '/patients/save':
                pid = data.get('id', '').strip()
                fname = data.get('first_name', '').strip()
                if not fname: self.redir('/patients/new?err=name_required'); return
                with _lock:
                    if pid:
                        conn.execute("""UPDATE patients SET first_name=?,father_name=?,mother_name=?,
                            family_name=?,phone=?,contact_info=?,dob=?,features=?,updated_at=datetime('now'),
                            last_edited_by=?,last_edited_at=datetime('now') WHERE id=?""",
                            (fname, data.get('father_name') or None, data.get('mother_name') or None,
                             data.get('family_name') or None, data.get('phone') or None,
                             data.get('contact_info') or None, data.get('dob') or None,
                             data.get('features') or None,
                             current_user, pid))
                        audit(conn, 'EDIT', 'patients', pid, current_user, f'name={fname}')
                        conn.commit()
                        if hasattr(self, '_multipart_raw'):
                            self.save_photo_from_request('patient', pid, self._multipart_ct, self._multipart_raw)
                        self.redir(self._return_to(data, f'/patients/{pid}', 'msg=saved'))
                    else:
                        mx = conn.execute("SELECT MAX(patient_number) FROM patients").fetchone()[0] or 0
                        cur = conn.execute("""INSERT INTO patients
                            (patient_number,first_name,father_name,mother_name,family_name,phone,contact_info,dob,features,created_by,created_at)
                            VALUES (?,?,?,?,?,?,?,?,?,?,datetime('now'))""",
                            (mx+1, fname, data.get('father_name') or None, data.get('mother_name') or None,
                             data.get('family_name') or None, data.get('phone') or None,
                             data.get('contact_info') or None, data.get('dob') or None,
                             data.get('features') or None, current_user))
                        conn.commit()
                        new_pid = cur.lastrowid
                        audit(conn, 'CREATE', 'patients', new_pid, current_user, f'name={fname} pnum={mx+1}')
                        conn.commit()
                        if hasattr(self, '_multipart_raw'):
                            self.save_photo_from_request('patient', new_pid, self._multipart_ct, self._multipart_raw)
                        self.redir(self._return_to(data, f'/patients/{new_pid}', f'msg=added_{mx+1}'))

            # ── SAVE SESSION ──────────────────────────────
            elif path == '/sessions/save':
                _pcs=int(data.get('pieces_count') or 1)
                _wt=data.get('work_type','')
                _pr=conn.execute('SELECT cost_usd FROM lab_pricelist WHERE work_name=? AND lab_id=?',(_wt,data.get('lab_id') or -1)).fetchone()
                if _pr and _pr['cost_usd']: data['total_price']=str(round(float(_pr['cost_usd'])*_pcs,2))
                label = data.get('patient_label', '').strip()
                sid = data.get('id', '').strip()
                pdbid = data.get('patient_db_id', '').strip()
                try: pnum = int(label.split()[0])
                except: pnum = None
                if not pdbid and pnum:
                    row = conn.execute("SELECT id FROM patients WHERE patient_number=?", (pnum,)).fetchone()
                    if row: pdbid = str(row['id'])
                def dv(k): return data.get(k, '').strip() or None
                def dvf(k):
                    v2 = data.get(k, '').strip()
                    try: return float(v2) if v2 else None
                    except: return None
                # Merge features_append for receptionist
                feat_append = data.get('features_append', '').strip()
                if feat_append:
                    existing_feat = data.get('features', '') or ''
                    merged = (existing_feat.rstrip('،, ') + ('، ' if existing_feat.strip() else '') + feat_append).strip()
                    data['features'] = merged
                mc = dvf('manual_cost') or 0
                ec = dvf('extra_costs') or 0
                tp = dvf('total_paid') or 0
                teeth_c = max(int(data.get('teeth_count') or 1), 1)
                disc = float(data.get('discount') or 0)
                tc = mc * teeth_c + ec
                # Clinic conflict check
                clinic_num = int(data.get('clinic_number') or 1)
                s_period = int(data.get('session_period') or 30)
                s_dt_str = (data.get('start_datetime') or '').strip()
                if s_dt_str:
                    from datetime import timedelta
                    try:
                        s_dt = datetime.fromisoformat(s_dt_str.replace('T',' ')[:16])
                        s_end = s_dt + timedelta(minutes=s_period)
                        # Find overlapping sessions in same clinic
                        existing = conn.execute(
                            "SELECT id, patient_label, start_datetime, session_period FROM sessions "
                            "WHERE clinic_number=? AND start_datetime IS NOT NULL AND id != ?",
                            (clinic_num, int(sid) if sid else -1)).fetchall()
                        conflict = None
                        for ex in existing:
                            try:
                                ex_dt = datetime.fromisoformat((ex['start_datetime'] or '').replace('T',' ')[:16])
                                ex_period = int(ex['session_period'] or 30)
                                ex_end = ex_dt + timedelta(minutes=ex_period)
                                if s_dt < ex_end and s_end > ex_dt:
                                    conflict = ex
                                    break
                            except: continue
                        if conflict:
                            err_msg = f"تعارض في العيادة {clinic_num}: المريض {conflict['patient_label'] or ''} في {str(conflict['start_datetime'])[:16]}"
                            self.redir(f'/sessions/{"" if not sid else str(sid)+"/"}{"edit" if sid else "new"}?err={quote(err_msg)}')
                            conn.close(); return
                    except Exception: pass
                rem = tc - (tp + disc)
                doc_name = dv('referring_doctor')
                comm_pct = 0.0
                if doc_name:
                    drow = conn.execute("SELECT commission_percent FROM doctors WHERE name=?", (doc_name,)).fetchone()
                    if drow and drow['commission_percent']:
                        comm_pct = max(0.0, min(100.0, _n(drow['commission_percent'])))
                comm_basis = self._get_setting(conn, 'commission_basis', 'total_paid')
                comm_base_amount = tc if comm_basis == 'total_cost' else tp
                comm_amt = round(comm_base_amount * comm_pct / 100, 2) if comm_pct else 0.0
                new_sid = None
                with _lock:
                    # Auto-determine session_status:
                    # - explicitly cancelled (user pressed cancel button): keep 'cancelled'
                    # - explicitly completed (user confirmed cancelled→completed): keep 'completed'
                    # - start_datetime <= now: 'completed' (editing after session started means it happened)
                    # - start_datetime > now: 'upcoming'
                    _override = dv('session_status')
                    _now_str2 = datetime.now().strftime('%Y-%m-%d %H:%M')
                    if _override == 'cancelled':
                        _status = 'cancelled'
                    elif _override == 'completed':
                        _status = 'completed'
                    elif s_dt_str and s_dt_str <= _now_str2:
                        _status = 'completed'
                    else:
                        _status = 'upcoming'
                    if sid:
                        conn.execute("""UPDATE sessions SET patient_label=?,patient_number=?,start_datetime=?,
                            referring_doctor=?,tooth_number=?,teeth_count=?,treatment_type=?,endo_type=?,
                            endo_stage=?,canal_count=?,canals_present=?,canal_details=?,resto_type=?,resto_category=?,
                            resto_material=?,cavity_size=?,prosthetic_stage=?,prosthetic_work=?,color=?,
                            extraction_type=?,surgery_type=?,features=?,photo_tag=?,session_duration=?,
                            clinic_number=?,session_period=?,manual_cost=?,
                            extra_costs=?,discount=?,paid_endo=?,paid_resto=?,paid_prosthetic=?,
                            paid_extraction=?,paid_child=?,paid_surgery=?,paid_perio=?,paid_exam=?,
                            total_cost=?,total_paid=?,remaining=?,description=?,session_status=?,
                            commission_percent=?,commission_amount=?,
                            updated_at=datetime('now'),last_edited_by=?,last_edited_at=datetime('now') WHERE id=?""",
                            (label, pnum, dv('start_datetime'), dv('referring_doctor'),
                             dv('tooth_number'), dv('teeth_count'), dv('treatment_type'),
                             dv('endo_type'), dv('endo_stage'), dv('canal_count'), dv('canals_present'),
                             dv('canal_details'),
                             dv('resto_type'), dv('resto_category'), dv('resto_material'), dv('cavity_size'),
                             dv('prosthetic_stage'), dv('prosthetic_work'), dv('color'),
                             dv('extraction_type'), dv('surgery_type'), dv('features'), dv('photo_tag'),
                             dv('session_duration'), clinic_num, s_period, mc, ec, dvf('discount'),
                             dvf('paid_endo'), dvf('paid_resto'), dvf('paid_prosthetic'),
                             dvf('paid_extraction'), dvf('paid_child'), dvf('paid_surgery'),
                             dvf('paid_perio'), dvf('paid_exam'), tc, tp, rem, dv('description'),
                             _status, comm_pct, comm_amt, current_user, sid))
                        audit(conn, 'EDIT', 'sessions', sid, current_user, f'patient={label}')
                        # Re-sync this session's doctor-commission ledger entry: drop the old
                        # one (if any) and insert a fresh one reflecting the current payment/%,
                        # so edits (e.g. adding a payment on a later visit) stay in sync.
                        conn.execute("DELETE FROM doctor_ledger WHERE entry_type='commission' AND session_id=?", (sid,))
                        if doc_name and comm_amt:
                            conn.execute("""INSERT INTO doctor_ledger
                                (doctor_name,entry_type,amount,session_id,description,entry_date,created_by,created_at)
                                VALUES (?,'commission',?,?,?,date('now'),?,datetime('now'))""",
                                (doc_name, comm_amt, sid, f'حصة من جلسة {label}', current_user))
                    else:
                        rh = mkhash(f"{label}|{dv('start_datetime')}|{dv('tooth_number')}|{datetime.now().isoformat()}")
                        conn.execute("""INSERT INTO sessions (row_hash,patient_label,patient_number,
                            start_datetime,referring_doctor,tooth_number,teeth_count,treatment_type,
                            endo_type,endo_stage,canal_count,canals_present,canal_details,resto_type,resto_category,
                            resto_material,cavity_size,prosthetic_stage,prosthetic_work,color,
                            extraction_type,surgery_type,features,photo_tag,session_duration,
                            clinic_number,session_period,manual_cost,
                            extra_costs,discount,paid_endo,paid_resto,paid_prosthetic,paid_extraction,
                            paid_child,paid_surgery,paid_perio,paid_exam,total_cost,total_paid,
                            remaining,description,session_status,commission_percent,commission_amount,
                            created_by,created_at)
                            VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,datetime('now'))""",
                            (rh, label, pnum, dv('start_datetime'), dv('referring_doctor'),
                             dv('tooth_number'), dv('teeth_count'), dv('treatment_type'),
                             dv('endo_type'), dv('endo_stage'), dv('canal_count'), dv('canals_present'),
                             dv('canal_details'),
                             dv('resto_type'), dv('resto_category'), dv('resto_material'), dv('cavity_size'),
                             dv('prosthetic_stage'), dv('prosthetic_work'), dv('color'),
                             dv('extraction_type'), dv('surgery_type'), dv('features'), dv('photo_tag'),
                             dv('session_duration'), clinic_num, s_period, mc, ec, dvf('discount'),
                             dvf('paid_endo'), dvf('paid_resto'), dvf('paid_prosthetic'),
                             dvf('paid_extraction'), dvf('paid_child'), dvf('paid_surgery'),
                             dvf('paid_perio'), dvf('paid_exam'), tc, tp, rem, dv('description'),
                             _status, comm_pct, comm_amt, current_user))
                        new_sid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                        audit(conn, 'CREATE', 'sessions', new_sid, current_user, f'patient={label}')
                        if doc_name and comm_amt:
                            conn.execute("""INSERT INTO doctor_ledger
                                (doctor_name,entry_type,amount,session_id,description,entry_date,created_by,created_at)
                                VALUES (?,'commission',?,?,?,date('now'),?,datetime('now'))""",
                                (doc_name, comm_amt, new_sid, f'حصة من جلسة {label}', current_user))
                    conn.commit()
                # مزامنة SMS: فقط عند إضافة موعد مستقبلي جديد (وليس تعديل جلسة قديمة)
                if new_sid and _status == 'upcoming':
                    sms_sync_broadcast_new_appointment({
                        'row_hash': rh, 'patient_label': label, 'patient_number': pnum,
                        'start_datetime': dv('start_datetime'), 'treatment_type': dv('treatment_type'),
                        'tooth_number': dv('tooth_number'), 'session_period': s_period,
                        'clinic_number': clinic_num,
                    })
                _photo_sid = sid if sid else (str(new_sid) if new_sid else None)
                if hasattr(self, '_multipart_raw') and _photo_sid:
                    self.save_photo_from_request('session', _photo_sid, self._multipart_ct, self._multipart_raw)
                # Payment SMS if checkbox ticked
                if data.get('send_payment_sms') == '1':
                    _fin_sid = _photo_sid or sid
                    try:
                        _pt_ph_row = conn.execute('SELECT phone FROM patients WHERE patient_number=?', (pnum,)).fetchone()
                        _pt_ph = str(_pt_ph_row['phone'] or '').strip() if _pt_ph_row else ''
                        if _pt_ph:
                            _pay_patient = conn.execute('SELECT first_name,family_name FROM patients WHERE patient_number=?',(pnum,)).fetchone()
                            _pay_name = ((str(_pay_patient['first_name'] or '')+' '+str(_pay_patient['family_name'] or '')).strip() if _pay_patient else label.split(' ',1)[-1])
                            _pay_ctx = sms_patient_context(conn, pnum)
                            _pay_session_row = conn.execute('SELECT tooth_number,teeth_count,treatment_type,referring_doctor,total_cost,total_paid,remaining,start_datetime,id FROM sessions WHERE id=?', (_fin_sid,)).fetchone() if _fin_sid else None
                            _pay_session = dict(tooth_number=(_pay_session_row['tooth_number'] or '') if _pay_session_row else '',teeth_count=(_pay_session_row['teeth_count'] or '') if _pay_session_row else '',treatment_type=(_pay_session_row['treatment_type'] or '') if _pay_session_row else '',doctor_name=(_pay_session_row['referring_doctor'] or '') if _pay_session_row else '',doctor_phone=(str((conn.execute('SELECT phone FROM doctors WHERE name=?',(_pay_session_row['referring_doctor'],)).fetchone() or {'phone':''})['phone'] or '') if _pay_session_row and _pay_session_row['referring_doctor'] else ''),session_cost=(_pay_session_row['total_cost'] or 0) if _pay_session_row else 0,amount_paid=(_pay_session_row['total_paid'] or 0) if _pay_session_row else 0,session_balance=(_pay_session_row['remaining'] or 0) if _pay_session_row else 0,session_id=_fin_sid or '',appointment_date=(str(_pay_session_row['start_datetime'] or '')[:10]) if _pay_session_row else '',appointment_time=(str(_pay_session_row['start_datetime'] or '')[11:16]) if _pay_session_row else '')
                            _pay_msg = format_sms_template(conn,'payment','تم استلام دفعة بقيمة {amount} ل.س من المريض {patient_name} في عيادة {clinic_name}.',**_pay_ctx,**_pay_session,patient_name=_pay_name,amount=int(tp),payment_date=datetime.now().strftime('%Y-%m-%d %H:%M'),clinic_name='د. ماهر السحلي')
                            ok_p, _ = smart_send_sms(_pt_ph, _pay_msg, 'general')
                            if ok_p and _fin_sid:
                                with _lock:
                                    conn.execute('UPDATE sessions SET payment_sms_sent=COALESCE(payment_sms_sent,0)+1 WHERE id=?', (_fin_sid,))
                                    conn.commit()
                    except Exception: pass
                # Appointment SMS to doctor and/or patient, on explicit checkbox only.
                _saved_sid = str(_photo_sid or sid or new_sid or '')
                if _saved_sid and (data.get('send_doctor_appointment_sms') == '1' or data.get('send_patient_appointment_sms') == '1'):
                    try:
                        _saved = conn.execute("SELECT * FROM sessions WHERE id=?", (_saved_sid,)).fetchone()
                        _when = str((_saved['start_datetime'] if _saved else '') or '')
                        _when_ar = _when.replace('T',' ')[:16]
                        _is_edit = bool(sid)
                        _verb = 'تم تعديل موعد' if _is_edit else 'تم تسجيل موعد'
                        _patient_row_sms = conn.execute('SELECT first_name,family_name FROM patients WHERE patient_number=?',(pnum,)).fetchone()
                        _patient_name_sms = ((str(_patient_row_sms['first_name'] or '')+' '+str(_patient_row_sms['family_name'] or '')).strip() if _patient_row_sms else str(label or '').split(' ',1)[-1])
                        _next_line = ''
                        if pnum:
                            _nx = conn.execute("SELECT start_datetime FROM sessions WHERE patient_number=? AND id!=? AND start_datetime>? AND COALESCE(session_status,'upcoming')!='cancelled' ORDER BY start_datetime LIMIT 1", (pnum, _saved_sid, _when)).fetchone()
                            if _nx and _nx['start_datetime']:
                                _next_line = '، والموعد القادم: ' + str(_nx['start_datetime']).replace('T',' ')[:16]
                            else:
                                _next_line = '، لم يُسجَّل موعد قادم بعد'
                        _sms_ctx = sms_patient_context(conn, pnum)
                        _session_sms_row = conn.execute('SELECT tooth_number,teeth_count,treatment_type,total_cost,total_paid,remaining,session_period,id FROM sessions WHERE id=?', (_saved_sid,)).fetchone()
                        _sms_session = dict(tooth_number=(_session_sms_row['tooth_number'] or '') if _session_sms_row else '', teeth_count=(_session_sms_row['teeth_count'] or '') if _session_sms_row else '', treatment_type=(_session_sms_row['treatment_type'] or '') if _session_sms_row else '', session_cost=(_session_sms_row['total_cost'] or 0) if _session_sms_row else 0, amount_paid=(_session_sms_row['total_paid'] or 0) if _session_sms_row else 0, session_balance=(_session_sms_row['remaining'] or 0) if _session_sms_row else 0, duration=(_session_sms_row['session_period'] or 0) if _session_sms_row else 0, doctor_phone=(str((conn.execute('SELECT phone FROM doctors WHERE name=?',(doc_name,)).fetchone() or {'phone':''})['phone'] or '') if doc_name else ''), session_id=_saved_sid)
                        _appt_patient_msg = format_sms_template(conn,'patient_appointment','{verb}: {patient_name}، موعدك يوم {date_time} لدى {doctor_name}{next_appointment} — عيادة {clinic_name}.',**_sms_ctx,**_sms_session,verb=_verb,patient_name=_patient_name_sms,date_time=_when_ar,appointment_date=_when_ar[:10],appointment_time=_when_ar[11:] if len(_when_ar)>10 else '',doctor_name=doc_name or 'الطبيب',next_appointment=_next_line,clinic_name='د. ماهر السحلي')
                        if data.get('send_patient_appointment_sms') == '1':
                            _pr = conn.execute("SELECT phone FROM patients WHERE patient_number=?", (pnum,)).fetchone()
                            _pn = str((_pr['phone'] if _pr else '') or '').strip()
                            if _pn:
                                _ok, _ = smart_send_sms(_pn, _appt_patient_msg, 'general')
                                if _ok:
                                    conn.execute("UPDATE sessions SET reminder_sms_count=COALESCE(reminder_sms_count,0)+1 WHERE id=?", (_saved_sid,))
                        if data.get('send_doctor_appointment_sms') == '1' and doc_name:
                            _dr = conn.execute("SELECT phone FROM doctors WHERE name=?", (doc_name,)).fetchone()
                            _dn = str((_dr['phone'] if _dr else '') or '').strip()
                            if _dn:
                                _doctor_msg = format_sms_template(conn,'doctor_appointment','{verb} لديك موعد مع المريض {patient_name} يوم {date_time}، المدة {duration} دقيقة{next_appointment} — عيادة {clinic_name}.',**_sms_ctx,**_sms_session,verb=_verb,patient_name=_patient_name_sms,date_time=_when_ar,appointment_date=_when_ar[:10],appointment_time=_when_ar[11:] if len(_when_ar)>10 else '',doctor_name=doc_name or '',duration=s_period,next_appointment=_next_line,clinic_name='د. ماهر السحلي')
                                _ok, _ = smart_send_sms(_dn, _doctor_msg, 'general')
                                if _ok:
                                    conn.execute("UPDATE sessions SET doctor_reminder_sms_count=COALESCE(doctor_reminder_sms_count,0)+1 WHERE id=?", (_saved_sid,))
                        conn.commit()
                    except Exception as _sms_ex:
                        print('[Appointment SMS]', _sms_ex)
                self.redir(self._return_to(data,
                    f'/patients/{pdbid}' if pdbid else '/sessions', 'msg=session_saved'))

            # ── SAVE LAB ORDER ────────────────────────────
            elif path == '/lab/save':
                label = data.get('patient_label', '').strip()
                try: pnum = int(label.split()[0])
                except: pnum = None
                lid = data.get('id', '').strip()
                if not data.get('lab_id'):
                    self.redir('/lab/new?err=يجب اختيار حساب المخبر'); return
                def dvf(k):
                    v2 = data.get(k, '').strip()
                    try: return float(v2) if v2 else None
                    except: return None
                with _lock:
                    if lid:
                        conn.execute("""UPDATE lab_orders SET lab_name=?,lab_id=?,patient_label=?,patient_number=?,
                            work_type=?,pieces_count=?,tooth_number=?,send_date=?,price_yasser=?,
                            paid_yasser=?,paid=?,total_price=?,updated_at=datetime('now'),
                            last_edited_by=?,last_edited_at=datetime('now') WHERE id=?""",
                            (data.get('lab_name') or None, data.get('lab_id') or None, label, pnum, data.get('work_type') or None,
                             data.get('pieces_count') or None, data.get('tooth_number') or None,
                             data.get('send_date') or None, dvf('price_yasser'), dvf('paid_yasser'),
                             dvf('paid'), dvf('total_price'), current_user, lid))
                        audit(conn, 'EDIT', 'lab_orders', lid, current_user, f'patient={label}')
                    else:
                        rh = mkhash(f"{data.get('lab_name')}|{label}|{data.get('tooth_number')}|{data.get('send_date')}|{datetime.now().isoformat()}")
                        conn.execute("""INSERT INTO lab_orders (row_hash,lab_name,lab_id,patient_label,patient_number,
                            work_type,pieces_count,tooth_number,send_date,price_yasser,paid_yasser,paid,total_price,created_by,created_at)
                            VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,datetime('now'))""",
                            (rh, data.get('lab_name') or None, data.get('lab_id') or None, label, pnum,
                             data.get('work_type') or None, data.get('pieces_count') or None,
                             data.get('tooth_number') or None, data.get('send_date') or None,
                             dvf('price_yasser'), dvf('paid_yasser'), dvf('paid'), dvf('total_price'), current_user))
                        new_lid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                        audit(conn, 'CREATE', 'lab_orders', new_lid, current_user, f'patient={label}')
                    conn.commit()
                    last_id = conn.execute('SELECT last_insert_rowid()').fetchone()[0] if not lid else lid
                if data.get('send_lab_sms') == '1':
                    try:
                        _lab_acc = conn.execute("SELECT name,phone FROM lab_accounts WHERE id=?", (data.get('lab_id') or '',)).fetchone()
                        _lab_phone = str((_lab_acc['phone'] if _lab_acc else '') or '').strip()
                        if _lab_phone:
                            _pr_sms = conn.execute("SELECT cost_usd FROM lab_pricelist WHERE lab_id=? AND TRIM(work_name)=TRIM(?)", (data.get('lab_id'), data.get('work_type',''))).fetchone()
                            _pcs_sms = max(1, _i(data.get('pieces_count') or 1))
                            _price_sms = round(_n(_pr_sms['cost_usd']) * _pcs_sms, 2) if _pr_sms else _n(data.get('total_price'))
                            _lab_totals = conn.execute('SELECT COALESCE(SUM(total_price),0),COALESCE(SUM(paid),0) FROM lab_orders WHERE lab_id=?',(data.get('lab_id'),)).fetchone()
                            _lab_total_amount = round(_n(_lab_totals[0]),2)
                            _lab_total_paid = round(_n(_lab_totals[1]),2)
                            _lab_account_balance = round(_lab_total_amount-_lab_total_paid,2)
                            _lab_patient_row = conn.execute('SELECT first_name,family_name FROM patients WHERE patient_number=?',(pnum,)).fetchone()
                            _lab_patient_name = ((str(_lab_patient_row['first_name'] or '')+' '+str(_lab_patient_row['family_name'] or '')).strip() if _lab_patient_row else label.split(' ',1)[-1])
                            _lab_ctx = sms_patient_context(conn, pnum)
                            _lab_paid_sms = float(data.get('paid') or 0)
                            _msg_lab = format_sms_template(conn,'lab','إدخال مخبر جديد: {work_type} — المريض {patient_name} — السعر {price}$ — المدفوع للمخبر {paid}$',**_lab_ctx,work_type=data.get('work_type',''),patient_name=_lab_patient_name,price=_price_sms,paid=_lab_paid_sms,lab_balance=_lab_account_balance,lab_total_amount=_lab_total_amount,lab_total_paid=_lab_total_paid,order_balance=round(float(_price_sms or 0)-_lab_paid_sms,2),lab_name=_lab_acc['name'] if _lab_acc else '',lab_phone=_lab_phone, tooth_number=data.get('tooth_number',''),pieces_count=data.get('pieces_count',''),lab_order_id=last_id,send_date=datetime.now().strftime('%Y-%m-%d'))
                            _ok_lab, _ = smart_send_sms(_lab_phone, _msg_lab, 'general')
                            if _ok_lab: conn.execute("UPDATE lab_orders SET lab_sms_sent_count=COALESCE(lab_sms_sent_count,0)+1 WHERE id=?", (last_id,)); conn.commit()
                    except Exception as _lab_sms_ex: print('[Lab SMS]', _lab_sms_ex)
                is_popup = data.get('popup') == '1'
                if is_popup:
                    _wt = data.get('work_type','') or ''
                    _th = data.get('tooth_number','') or ''
                    _dt = data.get('send_date','') or ''
                    _pl = data.get('patient_label','') or ''
                    _txt = _wt + (' سن'+_th if _th else '') + (' ('+_dt+')' if _dt else '') + (' — '+_pl if _pl else '')
                    self.html('<html><body><script>'
                        'window.opener&&window.opener.postMessage({'
                        '  type:"lab_saved",'
                        '  lab:{id:'+str(last_id)+',pnum:'+str(pnum or 0)+','
                        '       work:"'+_wt.replace('"','').replace("'",'')+'",' 
                        '       tooth:"'+_th.replace('"','')+'",' 
                        '       date:"'+_dt.replace('"','')+'",' 
                        '       plabel:"'+_pl.replace('"','').replace("'",'')+'",' 
                        '       txt:"'+_txt.replace('"','').replace("'",'')+'"'
                        '  }},"*");window.close();'
                        '</script></body></html>')
                else:
                    self.redir(self._return_to(data, '/lab', 'msg=lab_saved'))

            # ── SAVE LAB PRICE ────────────────────────────
            elif path == '/settings/sms_templates/save':
                if self._role() != 'admin':
                    self.redir('/settings/sms_templates?err=غير مصرح'); return
                keys = ('payment','patient_appointment','doctor_appointment','doctor_daily','lab','doctor_commission_withdrawal','accounting_commission_withdrawal')
                with _lock:
                    for key in keys:
                        self._set_setting(conn, 'sms_template_' + key, data.get('template_' + key, '').strip())
                    conn.commit()
                self.redir('/settings/sms_templates?msg=saved')

            elif path == '/api/lab_account_action':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok':False,'error':'غير مصرح'}); return
                src = str(data.get('id') or '').strip()
                action = str(data.get('action') or '').strip()
                dst = str(data.get('target_id') or '').strip()
                if not src or action not in ('delete','merge') or (action == 'merge' and (not dst or src == dst)):
                    conn.close(); self.jsn({'ok':False,'error':'بيانات غير صالحة'}); return
                srcrow = conn.execute('SELECT id,name FROM lab_accounts WHERE id=?',(src,)).fetchone()
                if not srcrow:
                    conn.close(); self.jsn({'ok':False,'error':'الحساب غير موجود'}); return
                with _lock:
                    if action == 'delete':
                        used = conn.execute('SELECT COUNT(*) FROM lab_orders WHERE lab_id=?',(src,)).fetchone()[0]
                        if used:
                            conn.close(); self.jsn({'ok':False,'error':'هذا الحساب مرتبط بأعمال مخبرية. استخدم الدمج لنقل أعماله إلى حساب آخر.'}); return
                        conn.execute('DELETE FROM lab_pricelist WHERE lab_id=?',(src,))
                        conn.execute('DELETE FROM lab_accounts WHERE id=?',(src,))
                    else:
                        dstrow = conn.execute('SELECT id,name FROM lab_accounts WHERE id=?',(dst,)).fetchone()
                        if not dstrow:
                            conn.close(); self.jsn({'ok':False,'error':'حساب الدمج غير موجود'}); return
                        # Keep destination prices where names collide; move all other source prices.
                        source_prices = conn.execute('SELECT work_name,cost_usd FROM lab_pricelist WHERE lab_id=?',(src,)).fetchall()
                        for pr in source_prices:
                            exists = conn.execute('SELECT 1 FROM lab_pricelist WHERE lab_id=? AND TRIM(work_name)=TRIM(?)',(dst,pr['work_name'])).fetchone()
                            if exists:
                                conn.execute('DELETE FROM lab_pricelist WHERE lab_id=? AND work_name=?',(src,pr['work_name']))
                            else:
                                conn.execute('UPDATE lab_pricelist SET lab_id=? WHERE lab_id=? AND work_name=?',(dst,src,pr['work_name']))
                        conn.execute('UPDATE lab_orders SET lab_id=?,lab_name=? WHERE lab_id=?',(dst,dstrow['name'],src))
                        conn.execute('DELETE FROM lab_pricelist WHERE lab_id=?',(src,))
                        conn.execute('DELETE FROM lab_accounts WHERE id=?',(src,))
                    conn.commit()
                conn.close(); self.jsn({'ok':True}); return

            elif path == '/labs/accounts/reorder':
                if self._role() != 'admin':
                    self.redir('/labs/accounts?err=غير مصرح'); return
                with _lock:
                    for _id,_ord in zip(data.get('id[]',[]) if isinstance(data.get('id[]'),list) else [data.get('id')], data.get('sort_order[]',[]) if isinstance(data.get('sort_order[]'),list) else [data.get('sort_order')]):
                        try: conn.execute('UPDATE lab_accounts SET sort_order=? WHERE id=?',(int(_ord),_id))
                        except Exception: pass
                    conn.commit()
                self.redir('/labs/accounts?msg=order_saved')

            elif path == '/labs/accounts/save':
                if self._role() != 'admin': self.redir('/labs/accounts?err=غير مصرح'); return
                _aid = data.get('id','').strip(); _aname = data.get('name','').strip(); _aphone = data.get('phone','').strip()
                try: _aorder = int(data.get('sort_order') or 0)
                except Exception: _aorder = 0
                if not _aname: self.redir('/labs/accounts?err=الاسم مطلوب'); return
                with _lock:
                    if _aid:
                        conn.execute("UPDATE lab_accounts SET name=?,phone=?,sort_order=? WHERE id=?", (_aname,_aphone,_aorder,_aid))
                        conn.execute("UPDATE lab_orders SET lab_name=? WHERE lab_id=?", (_aname,_aid))
                    else:
                        conn.execute("INSERT OR IGNORE INTO lab_accounts(name,phone,sort_order) VALUES(?,?,?)", (_aname,_aphone,_aorder))
                    conn.commit()
                self.redir('/labs/accounts?msg=saved')

            elif path == '/api/lab_prices':
                _lid = data.get('lab_id') or ''
                _prs = conn.execute("SELECT work_name,cost_usd FROM lab_pricelist WHERE lab_id=? ORDER BY work_name", (_lid,)).fetchall()
                self.jsn({'prices':{r['work_name']:float(r['cost_usd'] or 0) for r in _prs}}); conn.close(); return

            elif path == '/lab/pricelist/save':
                pid2 = data.get('id', '').strip()
                wname = data.get('work_name', '').strip()
                cost = data.get('cost_usd', '').strip()
                if not wname or not data.get('lab_id'): self.redir('/lab/pricelist?err=يجب اختيار المخبر ونوع العمل'); return
                with _lock:
                    if pid2:
                        conn.execute("UPDATE lab_pricelist SET work_name=?,cost_usd=?,lab_id=?,updated_at=datetime('now') WHERE id=?",
                            (wname, float(cost) if cost else None, data.get('lab_id') or None, pid2))
                    else:
                        conn.execute("INSERT OR IGNORE INTO lab_pricelist (work_name,cost_usd,lab_id) VALUES (?,?,?)",
                            (wname, float(cost) if cost else None, data.get('lab_id') or None))
                    conn.commit()
                self.redir('/lab/pricelist?lab_id=' + quote(str(data.get('lab_id') or '')) + '&msg=price_saved')

            elif path == '/api/delete_price':
                with _lock:
                    conn.execute("DELETE FROM lab_pricelist WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/inventory/save':
                iid = data.get('id', '').strip()
                def ivf(k):
                    v2 = data.get(k, '').strip()
                    try: return float(v2) if v2 else None
                    except: return None
                item_name = data.get('item_name', '').strip()
                if not item_name:
                    self.redir('/inventory?err=الاسم مطلوب'); return
                supplier_id = data.get('supplier_id') or None
                with _lock:
                    if iid:
                        conn.execute("""UPDATE inventory_entries SET item_name=?,quantity=?,total_price=?,paid=?,
                            entry_date=?,notes=?,supplier_id=?,last_edited_by=?,last_edited_at=datetime('now') WHERE id=?""",
                            (item_name, data.get('quantity') or None, ivf('total_price'), ivf('paid'),
                             data.get('entry_date') or None, data.get('notes') or None, supplier_id, current_user, iid))
                        audit(conn, 'EDIT', 'inventory_entries', iid, current_user, item_name)
                    else:
                        conn.execute("""INSERT INTO inventory_entries (item_name,quantity,total_price,paid,
                            entry_date,notes,supplier_id,created_by,created_at) VALUES (?,?,?,?,?,?,?,?,datetime('now'))""",
                            (item_name, data.get('quantity') or None, ivf('total_price'), ivf('paid'),
                             data.get('entry_date') or None, data.get('notes') or None, supplier_id, current_user))
                        new_iid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                        audit(conn, 'CREATE', 'inventory_entries', new_iid, current_user, item_name)
                    conn.commit()
                self.redir(self._return_to(data, '/inventory', 'msg=saved'))

            elif path == '/api/delete_inventory':
                if not self._can('delete'):
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    audit(conn, 'DELETE', 'inventory_entries', data.get('id'), current_user, '')
                    conn.execute("DELETE FROM inventory_entries WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/doctors/save':
                if self._role() != 'admin':
                    self.redir('/doctors?err=غير مصرح'); return
                dname = data.get('name', '').strip()
                did = data.get('id', '').strip()
                dphone = data.get('phone', '').strip()
                daddress = data.get('address', '').strip()
                try: dorder = int(data.get('sort_order') or 0)
                except Exception: dorder = 0
                dlinked = data.get('linked_username', '').strip()
                try: dcomm = max(0.0, min(100.0, float(data.get('commission_percent', '0') or 0)))
                except Exception: dcomm = 0.0
                if not dname:
                    self.redir('/doctors?err=الاسم مطلوب'); return
                with _lock:
                    if did:
                        conn.execute("UPDATE doctors SET name=?,commission_percent=?,phone=?,address=?,sort_order=? WHERE id=?",
                                     (dname, dcomm, dphone, daddress, dorder, did))
                        audit(conn, 'EDIT', 'doctors', did, current_user, f'{dname} comm={dcomm}%')
                        new_did = int(did)
                    else:
                        conn.execute("INSERT OR IGNORE INTO doctors (name,commission_percent,phone,address,sort_order,created_at) VALUES (?,?,?,?,?,datetime('now'))",
                                     (dname, dcomm, dphone, daddress, dorder))
                        audit(conn, 'CREATE', 'doctors', '', current_user, f'{dname} comm={dcomm}%')
                        new_did = conn.execute("SELECT id FROM doctors WHERE name=?", (dname,)).fetchone()['id']
                    # Re-adding a doctor manually cancels any earlier deletion of that name
                    conn.execute("DELETE FROM doctor_exclusions WHERE name=?", (dname,))
                    # Link/unlink a login account to this doctor's financial identity
                    conn.execute("UPDATE users SET linked_doctor_name=NULL WHERE linked_doctor_name=?", (dname,))
                    if dlinked:
                        conn.execute("UPDATE users SET linked_doctor_name=? WHERE username=?", (dname, dlinked))
                    if hasattr(self, '_multipart_raw'):
                        self.save_photo_from_request('doctor', new_did, self._multipart_ct, self._multipart_raw)
                    conn.commit()
                self.redir('/doctors?msg=saved')

            elif path == '/settings/commission_basis':
                if self._role() != 'admin':
                    self.redir('/doctors?err=غير مصرح'); return
                basis = data.get('commission_basis', 'total_paid')
                if basis not in ('total_paid', 'total_cost'): basis = 'total_paid'
                with _lock:
                    self._set_setting(conn, 'commission_basis', basis)
                    conn.commit()
                self.redir('/doctors?msg=تم تحديث طريقة احتساب حصة الأطباء')

            elif path == '/choicelists/save':
                if self._role() != 'admin':
                    self.redir('/choicelists?err=غير مصرح'); return
                self.do_choicelist_save(conn, data)

            elif path == '/staff/save':
                if self._role() != 'admin':
                    self.redir('/staff?err=غير مصرح'); return
                sname = data.get('name', '').strip()
                sid = data.get('id', '').strip()
                spos = data.get('position', '').strip()
                sphone = data.get('phone', '').strip()
                snotes = data.get('notes', '').strip()
                slinked = data.get('linked_username', '').strip()
                try: ssalary = max(0.0, float(data.get('monthly_salary', '0') or 0))
                except Exception: ssalary = 0.0
                if not sname:
                    self.redir('/staff?err=الاسم مطلوب'); return
                with _lock:
                    if sid:
                        conn.execute("""UPDATE staff_members SET name=?,position=?,monthly_salary=?,phone=?,notes=?,linked_username=?
                                        WHERE id=?""", (sname, spos, ssalary, sphone, snotes, slinked or None, sid))
                        audit(conn, 'EDIT', 'staff_members', sid, current_user, sname)
                    else:
                        conn.execute("""INSERT INTO staff_members (name,position,monthly_salary,phone,notes,linked_username,active,created_at)
                                        VALUES (?,?,?,?,?,?,1,datetime('now'))""",
                                     (sname, spos, ssalary, sphone, snotes, slinked or None))
                        audit(conn, 'CREATE', 'staff_members', '', current_user, sname)
                    conn.commit()
                self.redir('/staff?msg=saved')

            elif path == '/staff/deactivate':
                if self._role() != 'admin':
                    self.redir('/staff?err=غير مصرح'); return
                with _lock:
                    conn.execute("UPDATE staff_members SET active=0 WHERE id=?", (data.get('id', ''),))
                    conn.commit()
                self.redir('/staff?msg=تم الحذف')

            elif path == '/staff/pay':
                if self._role() != 'admin':
                    self.redir('/staff?err=غير مصرح'); return
                stf_id = data.get('staff_id', '').strip()
                period = data.get('period', '').strip() or datetime.now().strftime('%Y-%m')
                try: amt = float(data.get('amount', '0') or 0)
                except Exception: amt = 0.0
                if stf_id and amt > 0:
                    with _lock:
                        conn.execute("""INSERT INTO staff_ledger (staff_id,entry_type,amount,period,description,entry_date,created_by,created_at)
                                        VALUES (?,'payment',?,?,?,date('now'),?,datetime('now'))""",
                                     (stf_id, amt, period, f'راتب شهر {period}', current_user))
                        conn.commit()
                self.redir('/payroll?msg=تم تسجيل الدفعة')

            elif path == '/doctors/accounts/withdraw':
                if self._role() != 'admin':
                    self.redir('/doctors/accounts?err=غير مصرح'); return
                wdoc = data.get('doctor_name', '').strip()
                if not wdoc:
                    self.redir('/doctors/accounts?err=يجب اختيار طبيب'); return
                with _lock:
                    bal = self._doctor_balance(conn, wdoc)['balance']
                    try: wamt = float(data.get('amount', '') or 0)
                    except Exception: wamt = 0
                    if wamt <= 0: wamt = bal  # empty/0 amount = withdraw full balance
                    wamt = min(wamt, bal)
                    if wamt <= 0:
                        self.redir('/doctors/accounts?err=لا يوجد رصيد متاح لهذا الطبيب'); return
                    conn.execute("""INSERT INTO doctor_ledger
                        (doctor_name,entry_type,amount,description,entry_date,created_by,created_at)
                        VALUES (?,'withdrawal',?,?,date('now'),?,datetime('now'))""",
                        (wdoc, wamt, data.get('note','').strip() or 'سحب رصيد', current_user))
                    audit(conn, 'CREATE', 'doctor_ledger', '', current_user, f'withdraw {wamt} for {wdoc}')
                    conn.commit()
                _new_doc_balance = self._doctor_balance(conn, wdoc)['balance']
                _withdraw_date = datetime.now().strftime('%Y-%m-%d %H:%M')
                _accounting_phone = self._get_setting(conn, 'accounting_phone', '').strip()
                _doctor_row_sms = conn.execute("SELECT phone FROM doctors WHERE name=?", (wdoc,)).fetchone()
                _doctor_phone_sms = (_doctor_row_sms['phone'] or '').strip() if _doctor_row_sms else ''
                _sms_common = dict(doctor_name=wdoc, amount=int(wamt), doctor_balance=int(_new_doc_balance), date=_withdraw_date,
                                   description=data.get('note','').strip() or 'سحب حصة الطبيب', created_by=current_user, clinic_name='عيادة الأسنان')
                if _accounting_phone:
                    _accounting_msg = format_sms_template(conn,'accounting_commission_withdrawal',
                        'تم سحب مبلغ {amount} ل.س من حصة الطبيب {doctor_name}. الرصيد المتبقي {doctor_balance} ل.س. بواسطة {created_by} بتاريخ {date}.', **_sms_common)
                    smart_send_sms(_accounting_phone, _accounting_msg, 'general')
                if data.get('send_doctor_sms') == '1' and _doctor_phone_sms:
                    _doctor_withdraw_msg = format_sms_template(conn,'doctor_commission_withdrawal',
                        'تم سحب مبلغ {amount} ل.س من حسابك. الرصيد المتبقي {doctor_balance} ل.س بتاريخ {date}.', **_sms_common)
                    smart_send_sms(_doctor_phone_sms, _doctor_withdraw_msg, 'general')
                self.redir(f'/doctors/accounts?msg=تم سحب {int(wamt):,} ل.س لحساب {wdoc}')

            elif path == '/api/delete_doctor':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    row = conn.execute("SELECT name FROM doctors WHERE id=?", (data.get('id'),)).fetchone()
                    conn.execute("DELETE FROM doctors WHERE id=?", (data.get('id'),))
                    if row and row['name']:
                        # Remember this name so the auto-import-from-sessions step
                        # (in pg_doctors) never silently brings it back.
                        conn.execute("INSERT OR REPLACE INTO doctor_exclusions (name,excluded_at) VALUES (?,datetime('now'))",
                                     (row['name'],))
                        audit(conn, 'DELETE', 'doctors', data.get('id'), current_user, row['name'])
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/clinic-hours/save':
                if self._role() != 'admin':
                    self.redir('/clinic-hours?err=غير مصرح'); return
                clinic_n = data.get('clinic_number', '1').strip() or '1'
                day_w = data.get('day_of_week', '').strip()
                st = data.get('start_time', '').strip()
                et = data.get('end_time', '').strip()
                if day_w == '' or not st or not et:
                    self.redir('/clinic-hours?err=يرجى تعبئة اليوم ووقت البداية والنهاية'); return
                if st >= et:
                    self.redir('/clinic-hours?err=وقت البداية يجب أن يسبق وقت النهاية'); return
                with _lock:
                    conn.execute(
                        "INSERT INTO clinic_hours (clinic_number, day_of_week, start_time, end_time) VALUES (?,?,?,?)",
                        (int(clinic_n), int(day_w), st, et))
                    audit(conn, 'CREATE', 'clinic_hours', '', current_user, f'عيادة {clinic_n} يوم {day_w}: {st}-{et}')
                    conn.commit()
                self.redir('/clinic-hours?msg=saved')

            elif path == '/api/delete_clinic_hour':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    conn.execute("DELETE FROM clinic_hours WHERE id=?", (data.get('id'),))
                    audit(conn, 'DELETE', 'clinic_hours', data.get('id'), current_user, '')
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/patients/photo_upload':
                pid2 = int(data.get('patient_id', 0))
                if not pid2:
                    self.redir(f'/patients/{pid2}?err=معرّف المريض مفقود'); return
                import os as _os
                photo_dir = _os.path.join(_DATA_ROOT, 'patient_photos', str(pid2))
                _os.makedirs(photo_dir, exist_ok=True)
                files_uploaded = 0
                uploaded = (self.parse_multipart_files(self._multipart_ct, self._multipart_raw, 'photo')
                            if hasattr(self, '_multipart_raw') else [])
                for fname, fbytes in uploaded:
                    if not fbytes: continue
                    safe_name = f"{int(datetime.now().timestamp()*1000)}_{fname.replace('/','_').replace('..','')}"
                    with open(_os.path.join(photo_dir, safe_name), 'wb') as fh_: fh_.write(fbytes)
                    with _lock:
                        conn.execute("""INSERT INTO patient_photos (patient_id,filename,caption,features,created_by,created_at)
                            VALUES (?,?,?,?,?,datetime('now'))""",
                            (pid2, safe_name, data.get('caption') or None, data.get('features') or None, current_user))
                        conn.commit()
                    files_uploaded += 1
                self.redir(f'/patients/{pid2}?msg=تم رفع {files_uploaded} صورة')

            elif path == '/api/delete_patient_photo':
                pid2 = int(data.get('patient_id') or 0)
                photo_id = data.get('id')
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                row = conn.execute("SELECT filename FROM patient_photos WHERE id=?", (photo_id,)).fetchone()
                if row:
                    import os as _os2
                    try: _os2.remove(_os2.path.join(_DATA_ROOT, 'patient_photos', str(pid2), row["filename"]) )
                    except Exception: pass
                    with _lock:
                        conn.execute("DELETE FROM patient_photos WHERE id=?", (photo_id,))
                        conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/suppliers/save':
                if self._role() != 'admin':
                    self.redir('/?err=غير مصرح'); return
                sid2 = data.get('id', '').strip()
                sname = data.get('name', '').strip()
                if not sname:
                    self.redir('/suppliers/new?err=الاسم مطلوب'); return
                try: climit = float(data.get('credit_limit','').strip()) if data.get('credit_limit','').strip() else None
                except: climit = None
                # Handle multiple extra phones submitted as list
                extra_phones_raw = data.get('extra_phone[]') or data.get('extra_phone') or []
                extra_labels_raw = data.get('extra_phone_label[]') or data.get('extra_phone_label') or []
                if isinstance(extra_phones_raw, str): extra_phones_raw = [extra_phones_raw]
                if isinstance(extra_labels_raw, str): extra_labels_raw = [extra_labels_raw]
                with _lock:
                    if sid2:
                        conn.execute("""UPDATE suppliers SET name=?,phone=?,address=?,notes=?,credit_limit=? WHERE id=?""",
                            (sname, data.get('phone') or None, data.get('address') or None,
                             data.get('notes') or None, climit, sid2))
                        real_sid = int(sid2)
                        audit(conn, 'EDIT', 'suppliers', sid2, current_user, sname)
                    else:
                        conn.execute("""INSERT INTO suppliers (name,phone,address,notes,credit_limit,created_at)
                            VALUES (?,?,?,?,?,datetime('now'))""",
                            (sname, data.get('phone') or None, data.get('address') or None,
                             data.get('notes') or None, climit))
                        real_sid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                        audit(conn, 'CREATE', 'suppliers', real_sid, current_user, sname)
                    # Refresh extra phones: delete old, re-insert
                    conn.execute("DELETE FROM supplier_phones WHERE supplier_id=?", (real_sid,))
                    for ph, lbl in zip(extra_phones_raw, extra_labels_raw):
                        ph = ph.strip()
                        if ph:
                            conn.execute("INSERT INTO supplier_phones (supplier_id,phone,label,created_at) VALUES (?,?,?,datetime('now'))",
                                (real_sid, ph, lbl.strip() or None))
                    conn.commit()
                self.redir(f'/suppliers/{real_sid}?msg=saved')

            elif path == '/api/delete_supplier':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                sid2 = data.get('id')
                used = conn.execute("SELECT COUNT(*) FROM inventory_entries WHERE supplier_id=?", (sid2,)).fetchone()[0]
                if used:
                    conn.close(); self.jsn({'ok': False, 'error': f'لا يمكن الحذف: المورد مرتبط بـ {used} إدخال'}); return
                with _lock:
                    conn.execute("DELETE FROM suppliers WHERE id=?", (sid2,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/suppliers/add_payment':
                if self._role() != 'admin':
                    self.redir('/?err=غير مصرح'); return
                sid2 = data.get('supplier_id', '').strip()
                try: amount = float(data.get('amount', '').strip())
                except: amount = 0
                if not sid2 or amount <= 0:
                    self.redir(f'/suppliers/{sid2}?err=بيانات غير صالحة'); return
                desc = data.get('description', '').strip() or 'دفعة للمورد'
                with _lock:
                    conn.execute("""INSERT INTO inventory_entries
                        (item_name, quantity, total_price, paid, entry_date, notes, supplier_id, created_by, created_at)
                        VALUES (?,?,?,?,date('now'),?,?,?,datetime('now'))""",
                        (f'دفعة — {desc}', None, amount, amount, desc, sid2, current_user))
                    conn.commit()
                    new_eid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                    audit(conn, 'CREATE', 'inventory_entries', new_eid, current_user, f'payment supplier={sid2}')
                self.redir(f'/suppliers/{sid2}?msg=تم تسجيل الدفعة')

            elif path == '/inventory/needed/add':
                txt = data.get('item_text', '').strip()
                if not txt:
                    conn.close(); self.jsn({'ok': False, 'error': 'النص فارغ'}); return
                with _lock:
                    conn.execute("INSERT INTO inventory_needed_items (item_text,created_by,created_at) VALUES (?,?,datetime('now'))",
                        (txt, current_user))
                    conn.commit()
                    nid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                conn.close(); self.jsn({'ok': True, 'id': nid}); return

            elif path == '/api/delete_needed_item':
                with _lock:
                    conn.execute("DELETE FROM inventory_needed_items WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/inventory/contacts/save':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                name = data.get('name', '').strip(); phone = data.get('phone', '').strip()
                if not name or not phone:
                    conn.close(); self.jsn({'ok': False, 'error': 'الاسم والرقم مطلوبان'}); return
                with _lock:
                    conn.execute("INSERT INTO inventory_contacts (name,phone,created_at) VALUES (?,?,datetime('now'))",
                        (name, phone))
                    conn.commit()
                conn.close(); self.redir('/inventory/contacts?msg=saved'); return

            elif path == '/suppliers/save':
                if self._role() != 'admin':
                    self.redir('/suppliers?err=غير مصرح'); return
                sid2 = data.get('id', '').strip()
                sname = data.get('name', '').strip()
                if not sname:
                    self.redir(f'/suppliers/{"new" if not sid2 else sid2+"/edit"}?err=الاسم مطلوب'); return
                def sf(k):
                    try: return float(data.get(k,'').strip()) if data.get(k,'').strip() else None
                    except: return None
                with _lock:
                    if sid2:
                        conn.execute("""UPDATE suppliers SET name=?,phone=?,address=?,notes=?,credit_limit=? WHERE id=?""",
                            (sname, data.get('phone') or None, data.get('address') or None,
                             data.get('notes') or None, sf('credit_limit'), sid2))
                        audit(conn, 'EDIT', 'suppliers', sid2, current_user, sname)
                    else:
                        conn.execute("""INSERT INTO suppliers (name,phone,address,notes,credit_limit,created_at)
                            VALUES (?,?,?,?,?,datetime('now'))""",
                            (sname, data.get('phone') or None, data.get('address') or None,
                             data.get('notes') or None, sf('credit_limit')))
                        audit(conn, 'CREATE', 'suppliers', '', current_user, sname)
                    conn.commit()
                self.redir('/suppliers?msg=saved')

            elif path == '/suppliers/pay':
                if self._role() != 'admin':
                    self.redir('/suppliers?err=غير مصرح'); return
                sid2 = data.get('supplier_id', '').strip()
                try: amount = float(data.get('amount', '').strip())
                except: amount = 0
                note = data.get('notes', '').strip()
                if not sid2 or amount <= 0:
                    self.redir(f'/suppliers/{sid2}?err=المبلغ غير صالح'); return
                with _lock:
                    # Record payment by reducing the paid balance on the most recent unpaid entries for this supplier
                    remaining = amount
                    unpaid = conn.execute("""SELECT id, total_price, COALESCE(paid,0) as paid FROM inventory_entries
                        WHERE supplier_id=? AND (total_price > COALESCE(paid,0)) ORDER BY id ASC""", (sid2,)).fetchall()
                    for row in unpaid:
                        if remaining <= 0: break
                        debt = _n(row['total_price']) - _n(row['paid'])
                        pay_now = min(debt, remaining)
                        conn.execute("UPDATE inventory_entries SET paid=COALESCE(paid,0)+? WHERE id=?", (pay_now, row['id']))
                        remaining -= pay_now
                    # If amount exceeds all open invoices, record remainder as a supplier credit (advance payment)
                    if remaining > 0:
                        conn.execute("""INSERT INTO inventory_entries (item_name,quantity,total_price,paid,
                            entry_date,notes,supplier_id,created_by,created_at)
                            VALUES (?,?,?,?,date('now'),?,?,?,datetime('now'))""",
                            ('دفعة مسبقة / رصيد دائن', None, 0, remaining, note or 'دفعة مسبقة', sid2, current_user))
                    conn.commit()
                    audit(conn, 'PAYMENT', 'suppliers', sid2, current_user, f'paid={amount}:{note}')
                self.redir(f'/suppliers/{sid2}?msg=تم تسجيل الدفعة')

            elif path == '/api/delete_supplier':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                sid2 = data.get('id')
                has_entries = conn.execute("SELECT COUNT(*) FROM inventory_entries WHERE supplier_id=?", (sid2,)).fetchone()[0]
                if has_entries:
                    conn.close(); self.jsn({'ok': False, 'error': 'لا يمكن حذف مورد له إدخالات — أزل الإدخالات أولاً'}); return
                with _lock:
                    conn.execute("DELETE FROM suppliers WHERE id=?", (sid2,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return



            elif path == '/api/delete_contact':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    conn.execute("DELETE FROM inventory_contacts WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/statistics/generate':
                if self._role() != 'admin':
                    self.redir('/?err=غير مصرح'); return
                ptype = data.get('period_type', '').strip()
                pkey = data.get('period_key', '').strip()
                if ptype not in ('monthly', 'yearly') or not pkey:
                    self.redir('/statistics?err=بيانات غير صالحة'); return
                try:
                    if ptype == 'monthly':
                        y, mo = [int(x) for x in pkey.split('-')]
                        start = date(y, mo, 1).isoformat()
                        end = (date(y+1,1,1) if mo==12 else date(y,mo+1,1)).isoformat()
                    else:
                        y = int(pkey)
                        start = date(y,1,1).isoformat(); end = date(y+1,1,1).isoformat()
                except Exception:
                    self.redir('/statistics?err=فترة غير صالحة'); return
                stats = self._compute_period_stats(conn, start, end)
                with _lock:
                    conn.execute("""INSERT OR REPLACE INTO statistics_snapshots
                        (period_type,period_key,data_json,created_by,created_at) VALUES (?,?,?,?,datetime('now'))""",
                        (ptype, pkey, json.dumps(stats, ensure_ascii=False), current_user))
                    conn.commit()
                    audit(conn, 'CREATE', 'statistics_snapshots', pkey, current_user, ptype)
                self.redir('/statistics?msg=تم تنفيذ الإحصائية')

            elif path == '/api/delete_statistics':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                with _lock:
                    conn.execute("DELETE FROM statistics_snapshots WHERE id=?", (data.get('id'),))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/resolve_conflict':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                cid = data.get('id'); action = data.get('action', '')
                row = conn.execute("SELECT * FROM import_conflicts WHERE id=?", (cid,)).fetchone()
                if not row:
                    conn.close(); self.jsn({'ok': False, 'error': 'غير موجود'}); return
                try:
                    if action == 'import':
                        clean = json.loads(row['row_data_json'])
                        tbl = row['table_name']
                        db_cols_info = conn.execute(f"PRAGMA table_info({tbl})").fetchall()
                        valid_cols = {c[1] for c in db_cols_info}
                        clean = {k: v for k, v in clean.items() if k in valid_cols}
                        if clean:
                            cols = ', '.join(clean.keys()); vals = ', '.join(['?' for _ in clean])
                            with _lock:
                                conn.execute(f"INSERT INTO {tbl} ({cols}) VALUES ({vals})", list(clean.values()))
                                conn.commit()
                            audit(conn, 'IMPORT_FORCE', tbl, '', current_user, f'force-imported conflict #{cid}')
                    with _lock:
                        conn.execute("""UPDATE import_conflicts SET status='resolved',resolved_by=?,
                            resolved_at=datetime('now'),resolved_action=? WHERE id=?""",
                            (current_user, action, cid))
                        conn.commit()
                except Exception as ex:
                    conn.close(); self.jsn({'ok': False, 'error': str(ex)}); return
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/fix_session_anomaly':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                sid = data.get('id'); field = data.get('field'); value = data.get('value')
                if field not in ('session_duration', 'total_cost', 'total_paid', 'remaining'):
                    conn.close(); self.jsn({'ok': False, 'error': 'حقل غير مسموح'}); return
                with _lock:
                    conn.execute(f"UPDATE sessions SET {field}=? WHERE id=?", (value, sid))
                    conn.commit()
                    audit(conn, 'EDIT', 'sessions', sid, current_user, f'data-quality fix {field}={value}')
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/treasury/add_expense':
                if not self._can('access_treasury'):
                    self.redir('/?err=غير مصرح'); return
                etype = data.get('entry_type', '').strip()
                if etype not in ('salary', 'maintenance', 'other_expense'):
                    self.redir('/treasury?err=نوع غير صالح'); return
                try: amount = float(data.get('amount', '').strip())
                except: amount = 0
                if amount <= 0:
                    self.redir('/treasury?err=المبلغ غير صالح'); return
                desc = data.get('description', '').strip()
                with _lock:
                    conn.execute("""INSERT INTO treasury_entries (entry_type,amount,description,entry_date,created_by,created_at)
                        VALUES (?,?,?,date('now'),?,datetime('now'))""", (etype, amount, desc, current_user))
                    conn.commit()
                    new_tid = conn.execute('SELECT last_insert_rowid()').fetchone()[0]
                    audit(conn, 'CREATE', 'treasury_entries', new_tid, current_user, f'{etype}={amount}')
                self.redir('/treasury?msg=saved')

            elif path == '/treasury/accounting_phone/save':
                if self._role() != 'admin':
                    self.redir('/treasury?err=غير مصرح'); return
                with _lock:
                    self._set_setting(conn, 'accounting_phone', data.get('accounting_phone','').strip())
                    conn.commit()
                self.redir('/treasury?msg=تم حفظ رقم مسؤول الحسابات')

            elif path == '/treasury/withdraw_main':
                if not self._can('access_treasury'):
                    self.redir('/?err=غير مصرح'); return
                with _lock:
                    bal = self._treasury_balance(conn)['main_balance']
                    if bal <= 0:
                        self.redir('/treasury?err=لا يوجد رصيد متاح للسحب'); return
                    dev_amt = round(bal * 0.20, 2)
                    withdraw_amt = round(bal - dev_amt, 2)
                    conn.execute("""INSERT INTO treasury_entries (entry_type,amount,description,entry_date,created_by,created_at)
                        VALUES ('dev_contribution',?,?,date('now'),?,datetime('now'))""",
                        (dev_amt, 'تحويل 20% من الربح إلى صندوق التطوير', current_user))
                    conn.execute("""INSERT INTO treasury_entries (entry_type,amount,description,entry_date,created_by,created_at)
                        VALUES ('withdrawal',?,?,date('now'),?,datetime('now'))""",
                        (withdraw_amt, 'سحب كامل الرصيد (ما عدا نسبة التطوير)', current_user))
                    conn.commit()
                    audit(conn, 'CREATE', 'treasury_entries', '', current_user, f'withdraw_main={withdraw_amt},dev={dev_amt}')
                self.redir('/treasury?msg=تم سحب الرصيد')

            elif path == '/treasury/withdraw_dev':
                if not self._can('access_treasury'):
                    self.redir('/?err=غير مصرح'); return
                try: amount = float(data.get('amount', '').strip())
                except: amount = 0
                reason = data.get('reason', '').strip()
                is_dev = 1 if data.get('is_dev_purpose') else 0
                if amount <= 0 or not reason:
                    self.redir('/treasury?err=المبلغ والسبب مطلوبان'); return
                with _lock:
                    dev_bal = self._treasury_balance(conn)['dev_balance']
                    if amount > dev_bal + 0.01:
                        self.redir('/treasury?err=المبلغ أكبر من رصيد صندوق التطوير'); return
                    conn.execute("""INSERT INTO treasury_entries (entry_type,amount,description,is_dev_purpose,entry_date,created_by,created_at)
                        VALUES ('dev_withdrawal',?,?,?,date('now'),?,datetime('now'))""",
                        (amount, reason, is_dev, current_user))
                    conn.commit()
                    audit(conn, 'CREATE', 'treasury_entries', '', current_user, f'dev_withdrawal={amount}:{reason}')
                self.redir('/treasury?msg=تم السحب من صندوق التطوير')

            elif path == '/users/save':
                if self._role() != 'admin':
                    self.redir('/users?err=غير مصرح'); return
                uid = data.get('id', '').strip()
                uname = data.get('username', '').strip()
                dname = data.get('display_name', '').strip()
                pw    = data.get('password', '').strip()
                urole = data.get('role', 'assistant').strip()
                if urole not in ('admin','doctor','assistant','receptionist'): urole = 'assistant'
                active = 1 if data.get('active') else 0
                if not uname:
                    self.redir('/users?err=اسم المستخدم مطلوب'); return
                with _lock:
                    if uid:
                        if pw:
                            conn.execute(
                                "UPDATE users SET username=?,display_name=?,password_hash=?,role=?,active=? WHERE id=?",
                                (uname, dname, hashlib.md5(pw.encode()).hexdigest(), urole, active, uid))
                        else:
                            conn.execute(
                                "UPDATE users SET username=?,display_name=?,role=?,active=? WHERE id=?",
                                (uname, dname, urole, active, uid))
                    else:
                        if not pw:
                            self.redir('/users?err=كلمة المرور مطلوبة للمستخدم الجديد'); return
                        conn.execute(
                            "INSERT INTO users (username,password_hash,display_name,role,active,created_at) VALUES (?,?,?,?,?,datetime('now'))",
                            (uname, hashlib.md5(pw.encode()).hexdigest(), dname, urole, active))
                    conn.commit()
                self.redir('/users?msg=تم الحفظ')

            elif path == '/api/delete_user':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                uid = data.get('id')
                # Prevent deleting last active admin
                count = conn.execute("SELECT COUNT(*) FROM users WHERE active=1").fetchone()[0]
                if count <= 1:
                    conn.close(); self.jsn({'ok': False, 'error': 'لا يمكن حذف المستخدم الوحيد'}); return
                with _lock:
                    conn.execute("DELETE FROM users WHERE id=?", (uid,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/add_clinic':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                cnum = data.get('clinic_number')
                clbl = data.get('label', '') or f'عيادة {cnum}'
                try:
                    with _lock:
                        conn.execute("INSERT INTO clinic_numbers (clinic_number,label,created_at) VALUES (?,?,datetime('now'))", (cnum, clbl))
                        conn.commit()
                    conn.close(); self.jsn({'ok': True}); return
                except Exception as ex:
                    conn.close(); self.jsn({'ok': False, 'error': str(ex)}); return

            elif path == '/api/delete_clinic':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                cid = data.get('id')
                with _lock:
                    conn.execute("DELETE FROM clinic_numbers WHERE id=?", (cid,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            # ── مزامنة المواعيد عبر SMS ─────────────────────
            elif path == '/api/sms_sync_toggle':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                enabled = '1' if data.get('enabled') in ('1', 1, True, 'true') else '0'
                with _lock:
                    conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES ('sms_sync_enabled',?)", (enabled,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/sms_sync_add_device':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                num = (data.get('phone_number') or '').strip()
                lbl = (data.get('label') or '').strip()
                if not num:
                    conn.close(); self.jsn({'ok': False, 'error': 'رقم الهاتف مطلوب'}); return
                with _lock:
                    conn.execute(
                        "INSERT INTO sms_sync_devices (phone_number,label,selected,created_at) VALUES (?,?,1,datetime('now'))",
                        (num, lbl))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/sms_sync_toggle_device':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                did = data.get('id')
                selected = '1' if data.get('selected') in ('1', 1, True, 'true') else '0'
                with _lock:
                    conn.execute("UPDATE sms_sync_devices SET selected=? WHERE id=?", (selected, did))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/sms_sync_delete_device':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                did = data.get('id')
                with _lock:
                    conn.execute("DELETE FROM sms_sync_devices WHERE id=?", (did,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/sms_outbox_toggle':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                feature = data.get('feature')
                if feature not in ('general', 'sync'):
                    conn.close(); self.jsn({'ok': False, 'error': 'ميزة غير معروفة'}); return
                key = 'sms_outbox_enabled_sync' if feature == 'sync' else 'sms_outbox_enabled_general'
                enabled = '1' if data.get('enabled') in ('1', 1, True, 'true') else '0'
                with _lock:
                    conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES (?,?)", (key, enabled))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/save_local_phone':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                num = (data.get('phone_number') or '').strip()
                with _lock:
                    conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES ('local_phone_number',?)", (num,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/email_sync_toggle':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                enabled = '1' if data.get('enabled') in ('1', 1, True, 'true') else '0'
                with _lock:
                    conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES ('email_sync_enabled',?)", (enabled,))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/api/email_sync_save':
                if self._role() != 'admin':
                    conn.close(); self.jsn({'ok': False, 'error': 'غير مصرح'}); return
                fields = {
                    'email_sync_address': (data.get('address') or '').strip(),
                    'email_sync_password': data.get('password') or '',
                    'email_sync_imap_host': (data.get('imap_host') or 'imap.gmail.com').strip(),
                    'email_sync_smtp_host': (data.get('smtp_host') or 'smtp.gmail.com').strip(),
                }
                with _lock:
                    for k, v in fields.items():
                        conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES (?,?)", (k, v))
                    conn.commit()
                conn.close(); self.jsn({'ok': True}); return

            elif path == '/import/upload':
                self.do_import(conn, data)
                conn.close(); return

            elif path == '/api/sync_queue':
                # Offline browser actions are validated and applied by the unified sync engine.
                import sync_engine
                with _lock:
                    result = sync_engine.apply_offline_queue(
                        conn, data if isinstance(data, list) else [data],
                        device_id=(self.headers.get('X-Clinic-Device') or 'browser'))
                conn.close(); self.jsn(result, 200 if result.get('ok') else 207); return

            else:
                self.jsn({'error': 'not found'}, 404)
            conn.close()
        except Exception as ex:
            try: self.redir(f'/?err={str(ex)[:60]}')
            except: pass

    # ── PAGES ─────────────────────────────────────────────


    def api_now_sessions(self, conn):
        """Return current and next session based on current time."""
        import json as _j
        from datetime import datetime as _dt, timedelta
        now = _dt.now()
        today = now.strftime('%Y-%m-%d')
        rows = conn.execute(
            "SELECT s.id, s.start_datetime, s.session_period, s.treatment_type, "
            "s.tooth_number, s.patient_label, s.patient_number, "
            "p.first_name, p.family_name "
            "FROM sessions s LEFT JOIN patients p ON p.patient_number=s.patient_number "
            "WHERE s.start_datetime LIKE ? ORDER BY s.start_datetime",
            (f'%{today}%',)).fetchall()
        def _build(r):
            dt_str = str(r['start_datetime'] or '')
            try:
                dt_obj = _dt.fromisoformat(dt_str[:16])
                period = int(r['session_period'] or 30)
                end_dt = dt_obj + timedelta(minutes=period)
                time_str = dt_obj.strftime('%H:%M') + ' — ' + end_dt.strftime('%H:%M')
            except:
                time_str = dt_str[11:16]
                dt_obj = None; end_dt = None
            fn = str(r['first_name'] or '')
            ln = str(r['family_name'] or '')
            full = (fn + ' ' + ln).strip()
            if not full:
                lbl = str(r['patient_label'] or '')
                parts = lbl.split(' ', 1)
                full = parts[1].strip() if len(parts) > 1 else lbl
            return {
                'id': r['id'],
                'start_datetime': dt_str[:16],
                'time_str': time_str,
                'treatment_type': str(r['treatment_type'] or ''),
                'tooth_number': str(r['tooth_number'] or ''),
                'patient_name': full,
                '_dt': dt_obj,
                '_end': end_dt
            }
        current = None; nxt = None
        for r in rows:
            info = _build(r)
            if info['_dt'] is None: continue
            if info['_dt'] <= now < info['_end']:
                current = info
            elif info['_dt'] > now and nxt is None:
                nxt = info
        def clean(d):
            if d is None: return None
            return {k: v for k, v in d.items() if not k.startswith('_')}
        conn.close()
        self.jsn({'current': clean(current), 'next': clean(nxt)})

    def pg_home(self, conn, m, e):
        try:
            pc = conn.execute("SELECT COUNT(*) FROM patients").fetchone()[0]
            sc = conn.execute("SELECT COUNT(*) FROM sessions").fetchone()[0]
            lc = conn.execute("SELECT COUNT(*) FROM lab_orders").fetchone()[0]
            td = date.today().isoformat()
            tc = conn.execute("SELECT COUNT(*) FROM sessions WHERE start_datetime LIKE ?", (f'%{td}%',)).fetchone()[0]
            rec = conn.execute("SELECT start_datetime,patient_label,treatment_type,tooth_number,total_cost,total_paid,remaining FROM sessions ORDER BY rowid DESC LIMIT 10").fetchall()
        except: pc=sc=lc=tc=0; rec=[]
        rows = ''.join([f"<tr><td>{r['start_datetime'] or ''}</td><td>{r['patient_label'] or ''}</td><td>{r['treatment_type'] or ''}</td><td>{r['tooth_number'] or ''}</td><td>{_i(r['total_cost']):,}</td><td>{_i(r['total_paid']):,}</td><td><span class='badge {'badge-red' if _n(r['remaining'])>0 else 'badge-green'}'>{_i(r['remaining']):,}</span></td></tr>" for r in rec])
        stats_banner = ''
        payroll_banner = ''
        if self._role() == 'admin':
            pending = self._pending_periods(conn)
            if pending:
                items = ''.join(f'<li>{lbl}</li>' for _, _, lbl in pending)
                stats_banner = f"""<div class="card" style="border:2px solid #e67e22">
                  <h2>⏰ إحصائيات بانتظار التنفيذ</h2>
                  <ul style="margin:0 18px 10px">{items}</ul>
                  <a href="/statistics" class="btn btn-orange">الانتقال للإحصائيات</a>
                </div>"""
            import calendar as _cal
            _today = date.today()
            _dim = _cal.monthrange(_today.year, _today.month)[1]
            if (_dim - _today.day) < 2:
                payroll_banner = """<div class="card" style="border:2px solid #c0392b">
                  <h2>💵 اقترب نهاية الشهر — راجع مستحقات الرواتب وحصص الأطباء</h2>
                  <a href="/payroll" class="btn btn-red">الانتقال لمستحقات نهاية الشهر</a>
                </div>"""
        self.html(self._hp("الرئيسية", f"""{al(m)}{al(e,'error')}
        {stats_banner}
        {payroll_banner}
        <div class="stat-grid">
          <div class="stat"><div class="num">{pc}</div><div class="lbl">مريض</div></div>
          <div class="stat"><div class="num">{sc}</div><div class="lbl">جلسة</div></div>
          <div class="stat"><div class="num">{lc}</div><div class="lbl">طلب مخبر</div></div>
          <div class="stat"><div class="num">{tc}</div><div class="lbl">جلسة اليوم</div></div>
        </div>
        <div style="display:flex;gap:10px;margin:8px 0 12px;flex-wrap:wrap">
        <a href="http://127.0.0.1:5001" target="_blank" class="btn btn-blue" style="flex:1;text-align:center">🖨 تقارير PDF</a>
        <a href="/gallery" class="btn btn-gray" style="flex:1;text-align:center">🖼 معرض الصور</a>
        </div>
        <div class="card"><h2>آخر الجلسات</h2>
        <table><tr><th>التاريخ</th><th>المريض</th><th>المعالجة</th><th>السن</th><th>إجمالي التكلفة</th><th>المدفوع</th><th>الباقي</th></tr>
        {rows or "<tr><td colspan='7' style='text-align:center;color:#999;padding:20px'>لا توجد جلسات بعد</td></tr>"}
        </table></div>"""))

    def pg_patients(self, conn, search, m, e):
        from urllib.parse import parse_qs, urlparse as _up
        qs2 = parse_qs(_up(self.path).query)
        f_features = unquote(qs2.get('features', [''])[0])
        conditions, values = [], []
        if search:
            conditions.append("(first_name LIKE ? OR family_name LIKE ? OR CAST(patient_number AS TEXT) LIKE ? OR phone LIKE ? OR features LIKE ?)")
            values += [f'%{search}%']*5
        if f_features:
            conditions.append("features LIKE ?"); values.append(f'%{f_features}%')
        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''
        rows = conn.execute(f"SELECT * FROM patients {where} ORDER BY patient_number DESC" + ('' if (search or f_features) else ' LIMIT 100'), values).fetchall()
        feat_rows = conn.execute("SELECT DISTINCT features FROM patients WHERE features IS NOT NULL AND features!='' ORDER BY features").fetchall()
        feat_dl = ''.join(f'<option value="{r["features"]}">' for r in feat_rows)
        filter_html = (
            f'<div style="display:flex;gap:8px;margin-bottom:10px;flex-wrap:wrap">'
            f'<input type="text" id="feat_p" list="pt_feat_dl" value="{f_features}" placeholder="فلتر بالسمة..." style="padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px;width:180px">'
            f'<datalist id="pt_feat_dl">{feat_dl}</datalist>'
            f'<button onclick="location=\'/patients?features=\'+encodeURIComponent(document.getElementById(\'feat_p\').value)+(document.getElementById(\'s\').value?\'&search=\'+encodeURIComponent(document.getElementById(\'s\').value):\'\')" class="btn btn-gray btn-sm">فلتر</button>'
            f'<a href="/patients" class="btn btn-gray btn-sm">إعادة</a>'
            f'</div>'
        )
        tr = ''.join(["<tr style='cursor:pointer'><td onclick=\"location='/patients/"+str(r['id'])+"'\">"+str(r['patient_number'])+"</td><td onclick=\"location='/patients/"+str(r['id'])+"'\">"+str(r['first_name'])+" "+str(r['family_name'] or '')+"</td><td>"+str(r['phone'] or '')+"</td><td>"+str(r['dob'] or '')+"</td><td>"+str(r['features'] or '')+"</td><td><a href='/patients/"+str(r['id'])+"' class='btn btn-blue btn-sm'>عرض</a> <a href='/sessions/new?patient="+str(r['id'])+"' class='btn btn-green btn-sm'>+جلسة</a> <button onclick=\"showSMS('"+str(r['phone'] or '')+"','')\" class='btn btn-orange btn-sm'>SMS</button></td></tr>" for r in rows])
        self.html(self._hp("المرضى", f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>المرضى ({len(rows)}) <a href='/patients/new' class='btn btn-green btn-sm'>+ مريض جديد</a></h2>
        <div class="search-bar"><input type="text" id="s" placeholder="بحث..." value="{search}" oninput="debounceSearch(this,'/patients')" onkeydown="if(event.key=='Enter')location='/patients?search='+encodeURIComponent(this.value)">
        <button class="btn btn-green" onclick="location='/patients?search='+encodeURIComponent(document.getElementById('s').value)">بحث</button></div>
        {filter_html}
        <table><tr><th>الرقم</th><th>الاسم</th><th>الهاتف</th><th>DOB</th><th>السمات</th><th></th></tr>{tr}</table></div>"""))

    def serve_photo(self, kind, eid, idx=0):
        """Serve photo file. kind=patient|session, eid=entry id, idx=photo index."""
        import os
        os.makedirs(PHOTO_DIR, exist_ok=True)
        # Support multiple photos: patient_42_0.jpg, patient_42_1.jpg ...
        path = os.path.join(PHOTO_DIR, f'{kind}_{eid}_{idx}.jpg')
        if not os.path.exists(path) and idx == 0:
            # Fallback to old single-photo naming
            path = os.path.join(PHOTO_DIR, f'{kind}_{eid}.jpg')
        if os.path.exists(path):
            with open(path, 'rb') as f: data = f.read()
            self.send_response(200)
            self.send_header('Content-Type', 'image/jpeg')
            self.send_header('Content-Length', str(len(data)))
            self.send_header('Cache-Control', 'max-age=3600')
            self.end_headers()
            self.wfile.write(data)
        else:
            self.send_response(404); self.end_headers()

    def list_photos(self, kind, eid):
        """Return list of (idx, filename, mtime) for an entry."""
        import os, re as _re
        os.makedirs(PHOTO_DIR, exist_ok=True)
        photos = []
        for fname in sorted(os.listdir(PHOTO_DIR)):
            m = _re.match(rf'^{kind}_{eid}_(\d+)\.jpg$', fname)
            if m:
                idx = int(m.group(1))
                full = os.path.join(PHOTO_DIR, fname)
                mtime = os.path.getmtime(full)
                photos.append({'idx': idx, 'fname': fname, 'mtime': mtime})
        # Also handle legacy single-photo files
        legacy = os.path.join(PHOTO_DIR, f'{kind}_{eid}.jpg')
        if os.path.exists(legacy) and not photos:
            photos.append({'idx': 0, 'fname': f'{kind}_{eid}.jpg', 'mtime': os.path.getmtime(legacy)})
        return sorted(photos, key=lambda x: x['idx'])

    def parse_multipart_files(self, content_type, body, field_name):
        """Extract all (filename, bytes) pairs for a given field name from a
        multipart body — e.g. multiple <input type="file" name="photo" multiple>
        parts. Unlike save_photo_from_request (which only handles the fixed
        kind/eid flat-file gallery), this returns the raw files so the caller
        can store them however it needs (e.g. the patient_photos DB table)."""
        import re as _re
        bm = _re.search(r'boundary=([^;\s]+)', content_type or '')
        if not bm: return []
        boundary = ('--' + bm.group(1)).encode()
        files = []
        for part in (body or b'').split(boundary):
            if b'Content-Disposition' not in part: continue
            hdr_end = part.find(b'\r\n\r\n')
            if hdr_end == -1: continue
            hdr = part[:hdr_end].decode('utf-8', 'replace')
            nm = _re.search(r'name="([^"]+)"', hdr)
            fn = _re.search(r'filename="([^"]*)"', hdr)
            if not nm or nm.group(1) != field_name: continue
            if not fn or not fn.group(1): continue  # skip empty file inputs
            fdata = part[hdr_end+4:].rstrip(b'\r\n--')
            if not fdata: continue
            files.append((fn.group(1), fdata))
        return files

    def save_photo_from_request(self, kind, eid, content_type, body):
        """Extract ALL image fields from multipart body and save numbered files."""
        import os, re as _re
        os.makedirs(PHOTO_DIR, exist_ok=True)
        bm = _re.search(r'boundary=([^;\s]+)', content_type)
        if not bm: return
        boundary = ('--' + bm.group(1)).encode()
        # Find existing max index
        existing = self.list_photos(kind, eid)
        next_idx = (max(p['idx'] for p in existing) + 1) if existing else 0
        for part in body.split(boundary):
            if b'name="photo"' not in part: continue
            if b'Content-Type: image' not in part: continue
            idx2 = part.find(b'\r\n\r\n')
            if idx2 == -1: continue
            img_data = part[idx2+4:].rstrip(b'\r\n--')
            if len(img_data) < 100: continue
            fname = f'{kind}_{eid}_{next_idx}.jpg'
            with open(os.path.join(PHOTO_DIR, fname), 'wb') as f:
                f.write(img_data)
            next_idx += 1

    def delete_photo(self, kind, eid, idx):
        """Delete a specific photo."""
        import os
        path = os.path.join(PHOTO_DIR, f'{kind}_{eid}_{idx}.jpg')
        if os.path.exists(path): os.remove(path); return True
        return False

    def _thumb(self, kind, eid, idx, tag=''):
        """Generate a thumbnail div string safely."""
        eid_s = str(eid); idx_s = str(idx)
        kind_js = kind.replace("'", "")
        tag_html = f'<div style="font-size:10px;color:#555;text-align:center;max-width:100px;word-break:break-word;margin-top:2px">{tag}</div>' if tag else ''
        return (
            '<div style="position:relative;display:inline-block;vertical-align:top;text-align:center">'
            '<img src="/photo/' + kind + '/' + eid_s + '/' + idx_s + '"'
            ' loading="lazy"'
            ' onclick="openViewer(this.src)"'
            ' style="width:100px;height:100px;object-fit:cover;border-radius:8px;cursor:pointer;margin:2px">'
            '<button onclick="delPhoto(\''+kind_js+'\','+eid_s+','+idx_s+',this.parentNode)"'
            ' style="position:absolute;top:2px;left:2px;background:rgba(200,0,0,.8);'
            'color:white;border:none;border-radius:50%;width:20px;height:20px;font-size:12px;'
            'cursor:pointer;line-height:18px;text-align:center">x</button>'
            + tag_html +
            '</div>'
        )

    def pg_gallery_patient(self, conn, pid):
        pt = conn.execute("SELECT * FROM patients WHERE id=?", (pid,)).fetchone()
        if not pt: self.html(self._hp("خطأ", "<p>مريض غير موجود</p>")); return
        sessions = conn.execute(
            "SELECT id, start_datetime, treatment_type, tooth_number, photo_tag FROM sessions "
            "WHERE patient_number=? ORDER BY start_datetime DESC", (pt['patient_number'],)).fetchall()
        h = []
        h.append('<div class="card">')
        h.append('<h2>معرض صور المريض: ' + str(pt["first_name"]) + ' ' + str(pt["family_name"] or "") + '</h2>')
        h.append('<a href="/patients/' + str(pid) + '" class="btn btn-gray btn-sm">← بطاقة المريض</a><br><br>')
        pt_photos = self.list_photos('patient', pid)
        pt_tag = str(pt['photo_tag'] or '') if 'photo_tag' in pt.keys() else ''
        if pt_photos:
            h.append('<h3 style="color:#1a6b3c;margin:8px 0">صور المريض</h3>')
            h.append('<div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:12px">')
            for p in pt_photos:
                h.append(self._thumb('patient', pid, p['idx'], pt_tag))
            h.append('</div>')
        any_sess_photo = False
        for s in sessions:
            s_photos = self.list_photos('session', s['id'])
            if not s_photos: continue
            any_sess_photo = True
            dt = str(s['start_datetime'] or '')[:10]
            tt = str(s['treatment_type'] or '')
            tn = str(s['tooth_number'] or '')
            stag = str(s['photo_tag'] or '') if 'photo_tag' in s.keys() else ''
            h.append('<h3 style="color:#2980b9;margin:8px 0;font-size:13px">' + dt + ' — ' + tt + ' سن' + tn + '</h3>')
            h.append('<div style="display:flex;flex-wrap:wrap;gap:6px;margin-bottom:10px">')
            for p in s_photos:
                h.append(self._thumb('session', s['id'], p['idx'], stag))
            h.append('</div>')
        if not pt_photos and not any_sess_photo:
            h.append('<p style="color:#999;text-align:center;padding:20px">لا توجد صور لهذا المريض بعد.</p>')
        h.append('</div>')
        h.append(self._gallery_viewer_js())
        self.html(self._hp("معرض المريض", ''.join(h)))

    def pg_gallery_all(self, conn):
        patients = conn.execute(
            "SELECT id, patient_number, first_name, family_name, photo_tag FROM patients "
            "ORDER BY patient_number+0").fetchall()
        h = []
        h.append('<div class="card"><h2>معرض الصور الكامل</h2>')
        any_photo = False
        for pt in patients:
            pt_photos = self.list_photos('patient', pt['id'])
            pt_cols = pt.keys() if hasattr(pt, 'keys') else []
            pt_tag = str(pt['photo_tag'] or '') if 'photo_tag' in pt_cols else ''
            sessions = conn.execute(
                "SELECT id, start_datetime, treatment_type, photo_tag FROM sessions "
                "WHERE patient_number=?", (pt['patient_number'],)).fetchall()
            sess_photos = [(s, self.list_photos('session', s['id'])) for s in sessions]
            sess_photos = [(s, ps) for s, ps in sess_photos if ps]
            if not pt_photos and not sess_photos: continue
            any_photo = True
            name = str(pt['patient_number']) + ' — ' + str(pt['first_name']) + ' ' + str(pt['family_name'] or '')
            h.append('<div style="border-bottom:1px solid #eee;padding:8px 0">')
            h.append('<a href="/gallery/patient/' + str(pt['id']) + '" style="color:#1a6b3c;font-weight:bold;font-size:14px">' + name + '</a>')
            h.append('<div style="display:flex;flex-wrap:wrap;gap:5px;margin-top:6px">')
            for p in pt_photos[:3]:
                h.append(self._thumb('patient', pt['id'], p['idx'], pt_tag))
            for s, ps in sess_photos:
                s_cols = s.keys() if hasattr(s, 'keys') else []
                stag = str(s['photo_tag'] or '') if 'photo_tag' in s_cols else ''
                for p in ps[:2]:
                    h.append(self._thumb('session', s['id'], p['idx'], stag))
            h.append('</div></div>')
        if not any_photo:
            h.append('<p style="color:#999;text-align:center;padding:20px">لا توجد صور في قاعدة البيانات بعد.</p>')
        h.append('</div>')
        h.append(self._gallery_viewer_js())
        self.html(self._hp("معرض الصور", ''.join(h)))

    def _gallery_viewer_js(self):
        return (
            '<div id="iv_overlay" style="display:none;position:fixed;top:0;left:0;width:100%%;height:100%;'
            'background:rgba(0,0,0,.93);z-index:9999;flex-direction:column;align-items:center;justify-content:center">'
            '<div style="display:flex;gap:10px;margin-bottom:10px;flex-wrap:wrap;justify-content:center;padding:8px">'
            '<button onclick="_adj(&quot;b&quot;,20)" style="background:#444;color:white;border:none;border-radius:6px;padding:8px 14px;font-size:14px">☀ +</button>'
            '<button onclick="_adj(&quot;b&quot;,-20)" style="background:#444;color:white;border:none;border-radius:6px;padding:8px 14px;font-size:14px">☀ -</button>'
            '<button onclick="_adj(&quot;c&quot;,20)" style="background:#555;color:white;border:none;border-radius:6px;padding:8px 14px;font-size:14px">◑ +</button>'
            '<button onclick="_adj(&quot;c&quot;,-20)" style="background:#555;color:white;border:none;border-radius:6px;padding:8px 14px;font-size:14px">◑ -</button>'
            '<button onclick="_rst()" style="background:#666;color:white;border:none;border-radius:6px;padding:8px 14px;font-size:14px">↺</button>'
            '<button onclick="closeIV()" style="background:#c0392b;color:white;border:none;border-radius:6px;padding:8px 16px;font-size:14px">✕</button>'
            '</div>'
            '<img id="iv_img" style="max-width:96vw;max-height:80vh;object-fit:contain;border-radius:8px">'
            '</div>'
            '<script>'
            'var _b=100,_c=100;'
            'function openViewer(src){document.getElementById("iv_img").src=src;_b=100;_c=100;_af();document.getElementById("iv_overlay").style.display="flex";}'
            'function closeIV(){document.getElementById("iv_overlay").style.display="none";}'
            'function _adj(t,d){if(t==="b")_b=Math.max(10,Math.min(300,_b+d));else _c=Math.max(10,Math.min(300,_c+d));_af();}'
            'function _rst(){_b=100;_c=100;_af();}'
            'function _af(){document.getElementById("iv_img").style.filter="brightness("+_b+"%) contrast("+_c+"%)";}'
            'document.getElementById("iv_overlay").addEventListener("click",function(e){if(e.target===this)closeIV();});'
            'function delPhoto(kind,eid,idx,el){'
            'if(!confirm("حذف هذه الصورة نهائياً؟"))return;'
            'fetch("/api/delete_photo",{method:"POST",headers:{"Content-Type":"application/json"},'
            'body:JSON.stringify({kind:kind,eid:eid,idx:idx})})'
            '.then(r=>r.json()).then(d=>{if(d.ok&&el)el.remove();else alert("خطأ");});}'
            '</script>'
        )

    # ══════════════════════════════════════════════════════════════
    # المخطط السني التفاعلي — منطق مشترك (بطاقة المريض / الجلسة / تعديل الجلسة)
    # ══════════════════════════════════════════════════════════════
    _DENTAL_PULP_KEYS = ('pulp_vital', 'pulp_necrotic', 'pulp_inflamed')
    _DENTAL_ANTERIOR = {11,12,13,21,22,23,31,32,33,41,42,43, 51,52,53,61,62,63,71,72,73,81,82,83}
    _DENTAL_ARCH_ORDER = [18,17,16,15,14,13,12,11,21,22,23,24,25,26,27,28,
                           48,47,46,45,44,43,42,41,31,32,33,34,35,36,37,38]

    # مطابقة نصية لأسماء أعمال المخبر — مطابقة احتواء (substring) وليس تطابقاً حرفياً
    # تاماً، لأن حقول العمل الحر قد تحمل مسافات زائدة أو إضافات نصية بسيطة.
    _DENTAL_LAB_MATERIAL_RULES = [
        ('قلب ووتد معدني مصبوب', 'post_metal_cast', 'post'),
        ('زيركون مع ايماكس', 'crown_zircon_emax', 'crown'),
        ('زيركون مع إيماكس', 'crown_zircon_emax', 'crown'),
        ('تاج زيركون كامل', 'crown_zircon', 'crown'),
        ('زيركون', 'crown_zircon', 'crown'),
        ('خزف', 'crown_ceramic', 'crown'),
        ('ريشموند', 'crown_metal', 'crown'),
        ('معدن', 'crown_metal', 'crown'),
    ]

    def _dental_match_lab_work(self, work_type):
        wt = (work_type or '').strip()
        for needle, mat_key, kind in self._DENTAL_LAB_MATERIAL_RULES:
            if needle in wt:
                return (mat_key, kind)
        return None

    def _dental_lab_lookup(self, conn, patient_number):
        """يبني فهرساً {tooth: [(send_date, material_key, kind, pieces_count, teeth_list), ...]}
        من lab_orders. المطابقة بالتاريخ الأقرب تقريبية لأن session_ref غير مُعبَّأ فعلياً
        في نموذج الإدخال الحالي — أفضل رابط متاح هو (المريض + السن + التاريخ)."""
        rows = conn.execute(
            "SELECT * FROM lab_orders WHERE patient_number=?", (patient_number,)).fetchall()
        by_tooth = {}
        for r in rows:
            wt = (r['work_type'] or '').strip()
            mat = self._dental_match_lab_work(wt)
            if not mat: continue
            mat_key, kind = mat
            teeth_list = [t.strip() for t in str(r['tooth_number'] or '').split(',') if t.strip()]
            try: teeth_nums = [int(t) for t in teeth_list]
            except Exception: continue
            pieces = r['pieces_count'] or len(teeth_nums)
            is_bridge = kind == 'crown' and pieces > len(teeth_nums) and len(teeth_nums) >= 2
            full_teeth = list(teeth_nums)
            if is_bridge:
                lo, hi = min(teeth_nums), max(teeth_nums)
                try:
                    i1, i2 = self._DENTAL_ARCH_ORDER.index(lo), self._DENTAL_ARCH_ORDER.index(hi)
                    if i1 > i2: i1, i2 = i2, i1
                    full_teeth = self._DENTAL_ARCH_ORDER[i1:i2+1]
                except ValueError:
                    pass
            for tn in full_teeth:
                by_tooth.setdefault(tn, []).append({
                    'date': r['send_date'] or '', 'material': mat_key, 'kind': kind,
                    'is_bridge': is_bridge, 'abutments': teeth_nums})
        return by_tooth

    _DENTAL_COMPLETION_DEFAULT = [
        {'tt': 'تيجان', 'field': 'prosthetic_stage', 'complete': ['تسليم'], 'interim': ['تثبيت مؤقت']},
        {'tt': 'لبية', 'field': 'endo_stage', 'complete': ['إغلاق', 'متابعة'], 'interim': []},
    ]

    def _dental_completion_markers(self, conn):
        """مؤشرات انتهاء المعالجة القابلة للتعديل من الأدمن (لكل نوع معالجة: أي
        قيمة/قيم للمرحلة تعني أنها انتهت، وأيّها مرحلة وسيطة) — تُقرأ من
        choice_lists (list_key='completion_markers')، وتعود للقيم الافتراضية
        (التيجان/اللبية الحاليتين) إن لم تُخصَّص بعد."""
        import json as _jj
        try:
            r = conn.execute("SELECT items_json FROM choice_lists WHERE list_key='completion_markers'").fetchone()
            if r:
                items = _jj.loads(r['items_json'])
                if items: return items
        except Exception:
            pass
        return self._DENTAL_COMPLETION_DEFAULT

    def _dental_stage_dot(self, treatment_type, stage_text, markers=None):
        """أحمر=غير منتهٍ، أصفر=مرحلة وسيطة، None=منتهٍ فعلياً — وفق مؤشر
        الانتهاء الذي حدده الأدمن لهذا النوع من المعالجة. إن لم يوجد مؤشر
        معرَّف لهذا النوع، لا تُعرض أي نقطة حالة."""
        if markers is None:
            markers = self._DENTAL_COMPLETION_DEFAULT
        st = (stage_text or '').strip()
        rule = next((m for m in markers if m.get('tt') == treatment_type), None)
        if not rule:
            return None
        if st in (rule.get('complete') or []): return None
        if st in (rule.get('interim') or []): return 'yellow'
        return 'red'

    def _dental_resto_surfaces(self, tooth_n, cavity_size, features):
        """يحدد الأسطح المشمولة اعتماداً على صنف الترميم (CI..CVI) وموقع السن
        (أمامي/خلفي)، وفق القواعد التي حددتها. للجلسات القديمة بلا صنف واضح،
        يُستفاد من نص حقل السمات (M/D/MOD/MD) كما ورد."""
        import re as _re
        cs = (cavity_size or '').upper()
        anterior = tooth_n in self._DENTAL_ANTERIOR

        # استخراج الرقم الروماني الدقيق للصنف (I..VI) بدل مطابقة نص جزئية
        # (كي لا يُخلط "class II" مع "class I")
        mnum = _re.search(r'C(?:LASS)?\s*([IV]+)\b', cs)
        roman = mnum.group(1) if mnum else None
        if not roman:
            dnum = _re.search(r'C(?:LASS)?\s*([1-6])\b', cs)
            if dnum:
                roman = {'1':'I','2':'II','3':'III','4':'IV','5':'V','6':'VI'}[dnum.group(1)]

        def feat_surfaces():
            feat = (features or '').upper()
            if 'MOD' in feat: return ['M','D','O']
            if 'MD' in feat: return ['M','D']
            if 'M' in feat and 'D' not in feat: return ['M']
            if 'D' in feat and 'M' not in feat: return ['D']
            return ['M','D','O','B','L']  # الجهة غير معروفة — يُعلَّم السن كاملاً بلون الترميم بدل التخمين

        if roman:
            occlusal_romans = ('I','VI') if anterior else ('I',)
            proximal_romans = ('III','IV') if anterior else ('II',)
            buccal_romans = ('V',)
            if roman in occlusal_romans: return ['O']
            if roman in buccal_romans: return ['B']
            if roman in proximal_romans: return feat_surfaces()
        # لا صنف معروف — حاول القراءة من السمات مباشرة كحل أخير
        feat = (features or '').upper()
        if 'MOD' in feat: return ['M','D','O']
        if 'MD' in feat: return ['M','D']
        if 'M' in feat and 'D' not in feat: return ['M']
        if 'D' in feat and 'M' not in feat: return ['D']
        return ['O']

    def _dental_resto_material(self, resto_category, resto_material):
        txt = ((resto_category or '') + ' ' + (resto_material or '')).strip()
        if 'ألياف' in txt or 'الياف' in txt or 'fiber' in txt.lower():
            return 'post_fiber'
        if 'أملغم' in txt: return 'filling_amalgam'
        if 'زجاجي' in txt or 'GIC' in txt.upper(): return 'filling_gic'
        if 'كومبوزيت' in txt or 'مركب' in txt: return 'filling_composite'
        return 'filling_composite'

    def _dental_latest_map(self, conn, patient_number, only_source=None):
        """يبني لكل سن الحالة الأحدث تاريخياً (تشخيص من tooth_diagnoses أو معالجة
        من sessions) — تشخيص ومعالجة يتنافسان بالتاريخ، الأحدث فقط هو الظاهر.
        only_source: None (الكل، الأحدث يفوز) | 'diag' | 'session' لتقييد المصدر."""
        diag_rows = [] if only_source == 'session' else conn.execute(
            "SELECT * FROM tooth_diagnoses WHERE patient_number=?", (patient_number,)).fetchall()
        sess_rows = [] if only_source == 'diag' else conn.execute(
            "SELECT * FROM sessions WHERE patient_number=? ORDER BY start_datetime", (patient_number,)).fetchall()
        lab_by_tooth = {} if only_source == 'diag' else self._dental_lab_lookup(conn, patient_number)

        events = []  # {tooth,date,dim,key,surface,source,ref_id,session_id}
        for r in diag_rows:
            dim = 'surface' if r['surface'] else ('pulp' if r['status'] in self._DENTAL_PULP_KEYS else 'crown')
            events.append({'tooth': r['tooth_number'], 'date': r['event_date'] or '', 'dim': dim,
                            'key': r['status'], 'surface': r['surface'], 'source': 'diag', 'ref_id': r['id']})

        crown_sessions = {}  # tooth -> latest جلسة معالجة (لحساب نقطة الإنجاز) لأي نوع له مؤشر انتهاء معرَّف
        completion_markers = self._dental_completion_markers(conn)
        field_by_tt = {m['tt']: m['field'] for m in completion_markers if m.get('tt') and m.get('field')}
        for r in sess_rows:
            date = (r['start_datetime'] or '')[:10]
            teeth_list = [t.strip() for t in str(r['tooth_number'] or '').split(',') if t.strip()]
            tt = r['treatment_type'] or ''
            for tnum in teeth_list:
                try: tn = int(tnum)
                except Exception: continue
                base = {'tooth': tn, 'date': date, 'source': 'session', 'ref_id': r['id'], 'session_id': r['id']}
                if tt == 'لبية':
                    events.append({**base, 'dim': 'pulp', 'key': 'rct', 'surface': None})
                elif tt == 'قلع':
                    events.append({**base, 'dim': 'crown', 'key': 'missing', 'surface': None})
                elif tt == 'تيجان':
                    events.append({**base, 'dim': 'crown', 'key': 'crown_final', 'surface': None})
                elif tt == 'ترميمي':
                    mat_key = self._dental_resto_material(r['resto_category'], r['resto_material'])
                    if mat_key == 'post_fiber':
                        events.append({**base, 'dim': 'pulp', 'key': 'post_fiber', 'surface': None})
                    else:
                        surfs = self._dental_resto_surfaces(tn, r['cavity_size'], r['features'])
                        for s in surfs:
                            events.append({**base, 'dim': 'surface', 'key': mat_key, 'surface': s})
                if tt in field_by_tt:
                    try: stage_val = r[field_by_tt[tt]]
                    except Exception: stage_val = None
                    prev = crown_sessions.get(tn)
                    if not prev or date >= prev['date']:
                        crown_sessions[tn] = {'date': date, 'tt': tt, 'stage': stage_val}

        def latest(cands):
            if not cands: return None
            return sorted(cands, key=lambda x: x['date'] or '')[-1]

        result = {}
        all_teeth = {e['tooth'] for e in events} | set(crown_sessions.keys()) | set(lab_by_tooth.keys())
        for tn in all_teeth:
            tev = [e for e in events if e['tooth'] == tn]
            crown_ev = latest([e for e in tev if e['dim'] == 'crown'])
            pulp_ev = latest([e for e in tev if e['dim'] == 'pulp'])
            surf_map = {}
            for s in ('O', 'B', 'L', 'M', 'D'):
                sev = latest([e for e in tev if e['dim'] == 'surface' and e['surface'] == s])
                if sev: surf_map[s] = {'key': sev['key'], 'source': sev['source']}
            pulp_key = pulp_ev['key'] if pulp_ev else None
            post_key = None
            if pulp_key == 'post_fiber':
                post_key = 'post_fiber'; pulp_key = 'rct'

            # مطابقة عمل المخبر (تاج/قلب ووتد) لهذا السن — أحدث طلب مخبر مرتبط به
            lab_entries = sorted(lab_by_tooth.get(tn, []), key=lambda x: x['date'] or '')
            crown_material = None
            is_bridge = False
            for le in lab_entries:
                if le['kind'] == 'crown':
                    crown_material = le['material']; is_bridge = le['is_bridge']
                elif le['kind'] == 'post':
                    post_key = 'post_metal_cast'
                    if pulp_key is None: pulp_key = 'rct'

            stage_dot = None
            cs = crown_sessions.get(tn)
            if cs: stage_dot = self._dental_stage_dot(cs['tt'], cs['stage'], completion_markers)

            status = crown_ev['key'] if crown_ev else 'healthy'
            if status == 'missing' and is_bridge:
                status = 'bridge_pontic'  # جزء من جسر — لا يُعرض كفراغ فارغ

            result[tn] = {
                'status': status,
                'surfaces': surf_map,
                'pulp': pulp_key,
                'post': post_key,
                'crown_material': crown_material,
                'stage_dot': stage_dot,
                'source': (crown_ev['source'] if crown_ev else None),
                'date': (crown_ev['date'] if crown_ev else None),
            }
        return result

    _DENTAL_DIAG_OPTS_DEFAULT = [
        ['healthy', 'سليم', '#fdfcf8', '#c9d9d8'],
        ['caries', 'نخر', '#c14b3f', '#8f342a'],
        ['fractured', 'كسر', '#d68a3a', '#a4631c'],
        ['impacted', 'مطمور', '#8a8fa8', '#5c6180'],
        ['missing', 'مفقود', '#9aa8a7', '#7c8988'],
        ['pulp_vital', 'لب حي (قناة)', '#d6362b', '#d6362b'],
        ['pulp_necrotic', 'لب متموت (قناة)', '#1a1a1a', '#1a1a1a'],
        ['pulp_inflamed', 'التهاب لبي (قناة)', '#7a4fb0', '#7a4fb0'],
    ]

    _CANAL_INITIAL_PROCEDURES = {'بتر اللب الجزئي', 'بتر اللب التاجي', 'فتح الحجرة', 'التغطية المباشرة', ''}

    def _dental_canal_status(self, conn, patient_number, tooth_number):
        """يحدد حالة تلوين قناة السن على المخطط البصري لبطاقة الجلسة:
        'untouched' (أحمر) لم يُشخَّص ولم تبدأ معالجة لبية حقيقية بعد،
        'filled' (وردي) تبعتها جلسة ترميم/حشو نهائي،
        'apical_plug' (أبيض منقط) آخر مرحلة لبية هي سدادة ذروية،
        'progress' (أبيض) خلاف ذلك — معالجة لبية جارية فعلياً."""
        tooth = str(tooth_number)
        diag = conn.execute(
            "SELECT 1 FROM tooth_diagnoses WHERE patient_number=? AND tooth_number=? LIMIT 1",
            (patient_number, tooth)).fetchone()
        resto_after = conn.execute(
            "SELECT 1 FROM sessions WHERE patient_number=? AND treatment_type='ترميمي' "
            "AND (','||tooth_number||',') LIKE ('%,'||?||',%') LIMIT 1",
            (patient_number, tooth)).fetchone()
        if resto_after:
            return 'filled'
        endo_rows = conn.execute(
            "SELECT endo_stage, start_datetime FROM sessions WHERE patient_number=? AND treatment_type='لبية' "
            "AND (','||tooth_number||',') LIKE ('%,'||?||',%') ORDER BY start_datetime DESC",
            (patient_number, tooth)).fetchall()
        if not endo_rows:
            return 'untouched' if not diag else 'progress'
        latest = (endo_rows[0]['endo_stage'] or '').strip()
        if latest == 'سدادة ذروية':
            return 'apical_plug'
        if latest in self._CANAL_INITIAL_PROCEDURES:
            return 'untouched'
        return 'progress'

    def _dental_diag_options(self, conn):
        """اقتراحات التشخيص القابلة للتعديل من قبل الأدمن — تُقرأ من choice_lists
        (list_key='diag_options')، وتعود للقيم الافتراضية إن لم تُخصَّص بعد."""
        import json as _jj
        try:
            r = conn.execute("SELECT items_json FROM choice_lists WHERE list_key='diag_options'").fetchone()
            if r:
                items = _jj.loads(r['items_json'])
                if items: return items
        except Exception:
            pass
        return self._DENTAL_DIAG_OPTS_DEFAULT

    def _dental_chart_section(self, conn, patient_number, editable=True, container_id='dchart'):
        """يبني قسم HTML+JS كاملاً للمخطط السني — يُستخدم في بطاقة المريض حالياً،
        ومُصمَّم ليُعاد استخدامه لاحقاً في بطاقة/تعديل الجلسة."""
        is_admin = self._role() == 'admin'
        diag_opts_json = json.dumps(self._dental_diag_options(conn), ensure_ascii=False)
        _pid_row = conn.execute("SELECT id FROM patients WHERE patient_number=?", (patient_number,)).fetchone()
        pid_val = _pid_row['id'] if _pid_row else ''
        tt_list = ['لبية', 'ترميمي', 'تيجان', 'قلع', 'جراحة', 'حول سنية', 'فحص', 'أطفال', 'متحركة']
        try:
            _tt_row = conn.execute("SELECT items_json FROM choice_lists WHERE list_key='treatment_types'").fetchone()
            if _tt_row:
                _tt_items = json.loads(_tt_row['items_json'])
                if _tt_items: tt_list = _tt_items
        except Exception:
            pass
        tt_json = json.dumps(tt_list, ensure_ascii=False)
        maps_by_mode = {
            'current': self._dental_latest_map(conn, patient_number, None),
            'diagnosis': self._dental_latest_map(conn, patient_number, 'diag'),
            'treatments': self._dental_latest_map(conn, patient_number, 'session'),
        }
        diag_log = conn.execute(
            "SELECT * FROM tooth_diagnoses WHERE patient_number=? ORDER BY event_date DESC", (patient_number,)).fetchall()
        diag_json = json.dumps([{'id': r['id'], 'tooth': r['tooth_number'], 'surface': r['surface'],
                                  'status': r['status'], 'date': r['event_date']} for r in diag_log])
        maps_json = json.dumps(maps_by_mode)

        html = []
        html.append('<div class="card" id="' + container_id + '_card">')
        html.append('<h2>🦷 المخطط السني '
                     '<select id="' + container_id + '_mode" style="font-size:13px;margin-right:8px">'
                     '<option value="current">الحالة الحالية (الأحدث تاريخياً)</option>'
                     '<option value="diagnosis">التشخيص فقط</option>'
                     '<option value="treatments">المعالجات فقط</option>'
                     '</select>'
                     '<span style="display:inline-flex;align-items:center;gap:4px;margin-right:10px;vertical-align:middle">'
                     '<button type="button" onclick="' + container_id + '_zoom(-1)" title="تصغير" '
                     'style="border:1px solid #c9d9d8;background:#fff;border-radius:5px;width:24px;height:24px;'
                     'cursor:pointer;font-size:15px;line-height:1;color:#1a6b3c">−</button>'
                     '<button type="button" onclick="' + container_id + '_zoom(1)" title="تكبير" '
                     'style="border:1px solid #c9d9d8;background:#fff;border-radius:5px;width:24px;height:24px;'
                     'cursor:pointer;font-size:15px;line-height:1;color:#1a6b3c">+</button>'
                     '</span>'
                     '<label style="font-size:12px;color:#555;margin-right:10px;cursor:pointer">'
                     '<input type="checkbox" id="' + container_id + '_primtoggle"> إظهار الأسنان المؤقتة</label>'
                     + ('<a href="/choicelists#diagopts" target="_blank" '
                        'style="font-size:11px;margin-right:10px;color:#1a6b3c">✎ تعديل اقتراحات التشخيص</a>'
                        if is_admin else '')
                     + '</h2>')
        html.append('<div id="' + container_id + '_gridwrap" dir="ltr" '
                     'style="overflow:hidden;padding:6px 0;position:relative;min-height:110px;text-align:left">'
                     '<div id="' + container_id + '_grid" dir="ltr" '
                     'style="transform-origin:0 0;width:max-content;position:relative"></div>'
                     '</div>')
        html.append('<div id="' + container_id + '_legend" style="display:flex;flex-wrap:wrap;gap:10px;'
                     'font-size:11px;color:#666;margin-top:8px"></div>')
        if editable:
            html.append('<div id="' + container_id + '_selbar" style="display:none;margin-top:10px;'
                         'background:#1a6b3c;color:#fff;padding:8px 12px;border-radius:20px;font-size:13px;'
                         'align-items:center;gap:8px;flex-wrap:wrap"></div>')
            html.append('<div id="' + container_id + '_panel" style="display:none;margin-top:10px;'
                         'background:#f8fcfa;border:1px solid #c3e6cb;border-radius:8px;padding:10px"></div>')
            diag_rows_html = ''.join([
                '<tr><td>' + (r['event_date'] or '') + '</td><td>سن ' + str(r['tooth_number']) + '</td>'
                '<td>' + (r['surface'] or '—') + '</td><td>' + (r['status'] or '') + '</td>'
                '<td><button class="btn btn-red btn-sm" onclick="' + container_id + '_delDiag(' + str(r['id']) + ')">حذف</button></td></tr>'
                for r in diag_log
            ]) or "<tr><td colspan='5' style='text-align:center;color:#999;padding:10px'>لا يوجد سجل تشخيص بعد</td></tr>"
            html.append('<details style="margin-top:10px"><summary style="cursor:pointer;color:#1a6b3c;font-weight:bold">سجل التشخيص الكامل (' + str(len(diag_log)) + ')</summary>'
                         '<table style="width:100%;margin-top:6px"><tr><th>التاريخ</th><th>السن</th><th>السطح</th><th>التشخيص</th><th></th></tr>'
                         + diag_rows_html + '</table></details>')
        html.append('</div>')

        # المتغيرات الديناميكية تُستبدل نصياً (بدون f-string) لتفادي تعارض الأقواس مع JS
        js = _DENTAL_CHART_JS
        js = js.replace('__CID__', container_id)
        js = js.replace('__PNUM__', str(int(patient_number)))
        js = js.replace('__PID__', str(pid_val))
        js = js.replace('__TTLIST_JSON__', tt_json)
        js = js.replace('__MAPS_JSON__', maps_json)
        js = js.replace('__DIAG_JSON__', diag_json)
        js = js.replace('__DIAGOPTS_JSON__', diag_opts_json)
        js = js.replace('__EDITABLE__', 'true' if editable else 'false')
        html.append('<script>' + js + '</script>')
        return ''.join(html)

    def pg_patient(self, conn, pid, m, e, embed=False):
        p = conn.execute("SELECT * FROM patients WHERE id=?", (pid,)).fetchone()
        if not p: self.html(self._hp("خطأ", "<div class='card'>المريض غير موجود</div>")); return
        p = dict(p)
        ss = conn.execute("SELECT * FROM sessions WHERE patient_number=? ORDER BY rowid DESC", (p['patient_number'],)).fetchall()
        ls = conn.execute("SELECT * FROM lab_orders WHERE patient_number=? ORDER BY rowid DESC", (p['patient_number'],)).fetchall()
        def _n2(v):
            try: return float(v) if v is not None and str(v).strip() not in ('','None') else 0.0
            except: return 0.0
        tc = sum(_n2(r['total_cost']) for r in ss)
        tp = sum(_n2(r['total_paid']) for r in ss)
        tl = sum(_n2(r['total_price']) for r in ls)
        pl = sum(_n2(r['paid']) for r in ls)
        if embed:
            # Read-only compact view for the side-panel popup — no edit/delete actions.
            sr = ''.join([f"<tr><td>{s['start_datetime'] or ''}</td><td>{s['treatment_type'] or ''}</td><td>{s['tooth_number'] or ''}</td><td>{_i(s['total_cost']):,}</td><td>{_i(s['total_paid']):,}</td></tr>" for s in ss]) or "<tr><td colspan='5' style='text-align:center;color:#999;padding:10px'>لا توجد جلسات</td></tr>"
            html = f"""<!DOCTYPE html><html dir="rtl" lang="ar"><head><meta charset="utf-8">
            <meta name="viewport" content="width=device-width, initial-scale=1">
            <style>body{{font-family:'Segoe UI',Arial,sans-serif;padding:10px;font-size:13px;color:#222}}
            h3{{color:#1a6b3c;margin-bottom:8px}} table{{width:100%;border-collapse:collapse;font-size:12px;margin-top:8px}}
            th{{background:#1a6b3c;color:white;padding:5px 7px;text-align:right}} td{{padding:5px 7px;border-bottom:1px solid #eee}}
            .row{{display:flex;gap:14px;margin-bottom:6px;flex-wrap:wrap}} .lbl{{color:#888;font-size:11px}}</style></head>
            <body>
            <h3>{p['first_name']} {p['family_name'] or ''} — رقم {p['patient_number']}</h3>
            <div class="row"><div><div class="lbl">الهاتف</div>{p['phone'] or '—'}</div>
            <div><div class="lbl">تاريخ الميلاد</div>{p['dob'] or '—'}</div></div>
            <div class="row"><div><div class="lbl">إجمالي التكاليف</div>{int(tc):,} ل.س</div>
            <div><div class="lbl">المدفوع</div>{int(tp):,} ل.س</div>
            <div><div class="lbl">الباقي</div>{int(tc-tp):,} ل.س</div></div>
            <h3 style="margin-top:12px">الجلسات ({len(ss)})</h3>
            <table><tr><th>التاريخ</th><th>المعالجة</th><th>السن</th><th>التكلفة</th><th>المدفوع</th></tr>{sr}</table>
            </body></html>"""
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            data = html.encode('utf-8')
            self.send_header('Content-Length', len(data))
            self.end_headers(); self.wfile.write(data); return
        _now_iso = datetime.now().strftime('%Y-%m-%d %H:%M')
        # Phone validation warning
        _phone = p.get('phone') or ''
        _phone_digits = ''.join(c for c in _phone if c.isdigit())
        _phone_warn = ''
        if _phone and len(_phone_digits) < 7:
            _phone_warn = f"<div class='alert alert-error' style='margin-bottom:8px'>⚠️ رقم الهاتف يحتوي على أقل من 7 أرقام — يرجى التحقق منه</div>"

        def _session_row_style(s):
            st = s['session_status'] if 'session_status' in s.keys() else None
            sdt = s['start_datetime'] or ''
            is_upcoming = (st == 'upcoming') or (not st and sdt > _now_iso)
            if is_upcoming: return 'background:#fff9c4;'  # yellow tint
            return ''  # white/transparent for past sessions

        sr = ''.join([
            f"<tr style='{_session_row_style(s)}'>"
            f"<td>{s['start_datetime'] or ''}</td>"
            f"<td>{s['treatment_type'] or ''}</td>"
            f"<td>{s['tooth_number'] or ''}</td>"
            f"<td>{s['endo_stage'] or s['prosthetic_stage'] or ''}</td>"
            f"<td style='font-size:11px;color:#555'>{s['referring_doctor'] or ''}</td>"
            f"<td>{_i(s['total_cost']):,}</td>"
            f"<td>{_i(s['total_paid']):,}</td>"
            f"<td><span class='badge {'badge-red' if _n(s['remaining'])>0 else 'badge-green'}'>{_i(s['remaining']):,}</span></td>"
            f"<td><a href='/sessions/{s['id']}' class='btn btn-blue btn-sm'>عرض</a> "
            f"<a href='/sessions/{s['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a> "
            f"<button onclick=\"document.getElementById('delConfirm').dataset.id='{s['id']}';confirmDel('حذف هذه الجلسة؟','/api/delete_session',true)\" class='btn btn-red btn-sm'>حذف</button></td></tr>"
            for s in ss
        ]) or "<tr><td colspan='9' style='text-align:center;color:#999;padding:16px'>لا توجد جلسات</td></tr>"
        lr = ''.join([f"<tr><td>{l['send_date'] or ''}</td><td>{l['lab_name'] or ''}</td><td>{l['work_type'] or ''}</td><td>{l['tooth_number'] or ''}</td><td>{l['total_price'] or 0}$</td><td>{l['paid'] or 0}$</td><td><span class='badge {'badge-red' if _n(l['total_price'])>_n(l['paid']) else 'badge-green'}'>{round(_n(l['total_price'])-_n(l['paid']),2)}$</span></td><td><button onclick=\"document.getElementById('delConfirm').dataset.id='{l['id']}';confirmDel('حذف طلب المخبر؟','/api/delete_lab',true)\" class='btn btn-red btn-sm'>حذف</button> <a href='/lab/{l["id"]}' class='btn btn-blue btn-sm'>عرض</a></td></tr>" for l in ls]) or "<tr><td colspan='8' style='text-align:center;color:#999;padding:16px'>لا توجد أعمال مخبر</td></tr>"
        # Patient photos (inline gallery + upload)
        p_photos = conn.execute("SELECT * FROM patient_photos WHERE patient_id=? ORDER BY id DESC", (pid,)).fetchall()
        photo_gallery_html = ''
        if p_photos:
            photo_gallery_html = '<div style="display:flex;flex-wrap:wrap;gap:10px;margin-bottom:12px">' + ''.join(
                f'<div style="position:relative;width:100px">'
                f'<a href="/photo/patient_extra/{ph["id"]}" target="_blank">'
                f'<img src="/photo/patient_extra/{ph["id"]}" style="width:100px;height:100px;object-fit:cover;border-radius:8px;border:1px solid #ddd"></a>'
                f'<div style="font-size:10px;color:#555;margin-top:2px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap">{ph["caption"] or ""}</div>'
                f'<div style="font-size:10px;color:#888">{ph["features"] or ""}</div>'
                + (f'<button onclick="delPatientPhoto({ph["id"]},{pid})" style="position:absolute;top:2px;left:2px;background:rgba(0,0,0,.5);color:white;border:none;border-radius:3px;font-size:10px;cursor:pointer;padding:1px 4px">✕</button>'
                   if self._can('delete') else '')
                + '</div>'
                for ph in p_photos) + '</div>'

        sms_btn = f"<button onclick=\"showSMS('{p['phone'] or ''}','موعدك في عيادة د. ماهر...')\" class='btn btn-orange btn-sm'>📱 SMS</button>" if p.get('phone') else ''
        _chart_editable = self._role() != 'receptionist'
        dental_chart_html = self._dental_chart_section(conn, p['patient_number'], editable=_chart_editable, container_id='dchart_p'+str(pid))
        self.html(self._hp(p['first_name'], f"""{al(m)}{al(e,'error')}
        {_phone_warn}
        <div class="card"><h2>{p['first_name']} {p['family_name'] or ''} — رقم {p['patient_number']}
          <span><a href='/patients/{pid}/edit' class='btn btn-gray btn-sm'>تعديل</a> <a href='/gallery/patient/{pid}' class='btn btn-blue btn-sm'>معرض الصور</a> <a href='/patients/{pid}/duplicate' class='btn btn-blue btn-sm'>نسخ المريض</a> <button class='btn btn-red btn-sm' onclick="if(confirm('حذف هذا المريض نهائياً؟')){{fetch('/api/delete_patient',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:{pid}}})}}).then(r=>r.json()).then(d=>{{if(d.ok)location.href='/patients';else alert(d.error||'خطأ');}})}}">حذف المريض</button>
          {sms_btn}
          <a href='/sessions/new?patient={pid}' class='btn btn-green btn-sm'>+ جلسة</a></span></h2>
          <div class="form-row three">
            <div><label>الهاتف</label>{p['phone'] or '—'}</div>
            <div><label>تاريخ الميلاد</label>{p['dob'] or '—'}</div>
            <div><label>الكنية</label>{p['family_name'] or '—'}</div>
          </div>
          <img src='/photo/patient/{pid}' style='max-width:120px;max-height:120px;border-radius:8px;object-fit:cover;margin-top:8px' onerror='this.style.display="none"'>
          </div>
        {dental_chart_html}
        <div class="card"><h2>📷 صور المريض ({len(p_photos)}) <a href='/patients/{pid}/photos' class='btn btn-blue btn-sm'>إدارة الصور</a></h2>
          {photo_gallery_html or '<p style="color:#999;font-size:13px">لا توجد صور مضافة</p>'}
          <form method="POST" action="/patients/photo_upload" enctype="multipart/form-data" style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap;align-items:flex-end">
            <input type="hidden" name="patient_id" value="{pid}">
            <div><label style="font-size:12px;color:#555">تعليق</label><input name="caption" placeholder="وصف الصورة..." style="width:150px"></div>
            <div><label style="font-size:12px;color:#555">سمات</label><input name="features" placeholder="وسوم..." style="width:120px"></div>
            <div><label style="font-size:12px;color:#555">من المعرض</label><input type="file" name="photo" accept="image/*" multiple></div>
            <div><label style="font-size:12px;color:#555">📷 التقاط مباشر</label><input type="file" name="photo" accept="image/*" capture="environment"></div>
            <button type="submit" class="btn btn-green btn-sm">رفع</button>
          </form>
        </div>
        <div class="card"><h2>الملخص المالي</h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{int(tc):,}</div><div class="lbl">إجمالي التكاليف (ل.س)</div></div>
            <div class="fin-item"><div class="val" style="color:green">{int(tp):,}</div><div class="lbl">المدفوع (ل.س)</div></div>
            <div class="fin-item"><div class="val" style="color:{'red' if tc>tp else 'green'}">{int(tc-tp):,}</div><div class="lbl">الباقي (ل.س)</div></div>
          </div><br>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{tl:.1f}</div><div class="lbl">المخبر ($)</div></div>
            <div class="fin-item"><div class="val" style="color:green">{pl:.1f}</div><div class="lbl">مدفوع للمخبر ($)</div></div>
            <div class="fin-item"><div class="val" style="color:{'red' if tl>pl else 'green'}">{tl-pl:.1f}</div><div class="lbl">متبقي للمخبر ($)</div></div>
          </div></div>
        <div class="card"><h2>الجلسات ({len(ss)})</h2>
          <table><tr><th>التاريخ</th><th>المعالجة</th><th>السن</th><th>المرحلة</th><th>الطبيب</th><th>التكلفة</th><th>المدفوع</th><th>الباقي</th><th></th></tr>{sr}</table></div>
        <div class="card"><h2>أعمال المخبر ({len(ls)})</h2>
          <table><tr><th>الإرسال</th><th>المخبر</th><th>العمل</th><th>السن</th><th>السعر</th><th>المدفوع</th><th>الباقي</th><th></th></tr>{lr}</table></div>
        <div class="card" id="pdf_reports_card">
          <h2>📄 تقارير PDF
            <span>
              <a href="http://127.0.0.1:5001/report/" target="_blank" class="btn btn-green btn-sm">+ إنشاء تقرير جديد</a>
              <button onclick="loadPdfReports({pid})" class="btn btn-blue btn-sm" id="btn_load_pdfs">عرض التقارير المحفوظة</button>
            </span>
          </h2>
          <div id="pdf_reports_list" style="display:none">
            <p style="color:#999;text-align:center;padding:12px">⏳ جاري التحميل...</p>
          </div>
        </div>
        <script>
        function loadPdfReports(pid) {{
          var box = document.getElementById('pdf_reports_list');
          box.style.display = 'block';
          document.getElementById('btn_load_pdfs').style.display = 'none';
          fetch('http://127.0.0.1:5001/reports/list/' + pid)
            .then(function(r){{ return r.json(); }})
            .then(function(data) {{
              if (!data.reports || !data.reports.length) {{
                box.innerHTML = '<p style="color:#999;text-align:center;padding:12px">لا توجد تقارير محفوظة لهذا المريض</p>';
                return;
              }}
              var html = '<table style="width:100%%;border-collapse:collapse;font-size:13px">' +
                '<tr><th style="text-align:right;padding:7px 10px;background:#1a6b3c;color:white">اسم الملف</th>' +
                '<th style="text-align:right;padding:7px 10px;background:#1a6b3c;color:white">التاريخ</th>' +
                '<th style="text-align:right;padding:7px 10px;background:#1a6b3c;color:white">الحجم</th>' +
                '<th style="padding:7px 10px;background:#1a6b3c"></th></tr>';
              data.reports.forEach(function(r, i) {{
                var bg = i % 2 === 0 ? '#fff' : '#f8f9fa';
                html += '<tr style="background:' + bg + '">' +
                  '<td style="padding:6px 10px;font-size:12px">' + r.filename + '</td>' +
                  '<td style="padding:6px 10px">' + r.date + '</td>' +
                  '<td style="padding:6px 10px">' + r.size_kb + ' KB</td>' +
                  '<td style="padding:6px 10px;white-space:nowrap">' +
                    '<a href="http://127.0.0.1:5001/reports/get/' + pid + '/' + encodeURIComponent(r.filename) + '" target="_blank" class="btn btn-blue btn-sm">فتح</a> ' +
                    '<a href="http://127.0.0.1:5001/reports/get/' + pid + '/' + encodeURIComponent(r.filename) + '" download="' + r.filename + '" class="btn btn-green btn-sm">تحميل</a> ' +
                    '<button onclick="delPdfReport(' + pid + ',this.dataset.fn)" data-fn="' + r.filename.replace(/"/g, '&quot;') + '" class="btn btn-red btn-sm">حذف</button>' +
                  '</td></tr>';
              }});
              html += '</table>';
              box.innerHTML = html;
            }})
            .catch(function(e) {{
              box.innerHTML = '<p style="color:#999;padding:12px">خادم التقارير غير متاح. تأكد من تشغيل clinic_report.py على المنفذ 5001.</p>';
            }});
        }}
        function delPdfReport(pid, filename) {{
          if (!confirm('حذف هذا التقرير نهائياً؟')) return;
          fetch('http://127.0.0.1:5001/reports/delete/' + pid + '/' + encodeURIComponent(filename), {{method:'POST'}})
            .then(function(r){{ return r.json(); }})
            .then(function(d) {{
              if (d.ok) loadPdfReports(pid);
              else alert('خطأ في الحذف');
            }});
        }}
        function delPatientPhoto(photoid,patid){{
          if(!confirm('حذف هذه الصورة نهائياً؟')) return;
          fetch('/api/delete_patient_photo',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:photoid,patient_id:patid}})}})
            .then(r=>r.json()).then(d=>{{if(d.ok)location.reload();else alert(d.error||'خطأ')}});
        }}
        document.getElementById('delConfirm').addEventListener('click',function(){{
          var id=this.dataset.id;
          var url=this.dataset.url||'/api/delete_session';
          fetch(url,{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id}})}}).then(()=>{{document.getElementById('delModal').style.display='none';location.reload();}});
        }});
        function confirmDel(msg,url,reload){{
          document.getElementById('delMsg').textContent=msg;
          document.getElementById('delModal').style.display='flex';
          document.getElementById('delConfirm').dataset.id='';
          document.getElementById('delConfirm').dataset.url=url;
        }}
        </script>"""))

    def serve_patient_photo(self, conn, photo_id):
        import os as _os
        row = conn.execute("SELECT patient_id, filename FROM patient_photos WHERE id=?", (photo_id,)).fetchone()
        if not row:
            self.send_response(404); self.end_headers(); return
        fpath = _os.path.join(_DATA_ROOT, 'patient_photos', str(row["patient_id"]), row["filename"]) 
        if not _os.path.isfile(fpath):
            self.send_response(404); self.end_headers(); return
        ext = row['filename'].rsplit('.',1)[-1].lower()
        mt = {'jpg':'image/jpeg','jpeg':'image/jpeg','png':'image/png','gif':'image/gif','webp':'image/webp'}.get(ext,'image/jpeg')
        with open(fpath,'rb') as f: data2 = f.read()
        self.send_response(200)
        self.send_header('Content-Type', mt)
        self.send_header('Content-Length', len(data2))
        self.send_header('Cache-Control', 'max-age=86400')
        self.end_headers(); self.wfile.write(data2)

    def pg_patient_photos(self, conn, pid, m, e):
        p = conn.execute("SELECT * FROM patients WHERE id=?", (pid,)).fetchone()
        if not p: self.html(self._hp("خطأ","<div class='card'>المريض غير موجود</div>")); return
        photos = conn.execute("SELECT * FROM patient_photos WHERE patient_id=? ORDER BY id DESC", (pid,)).fetchall()
        can_del = self._can('delete')
        grid = '<div style="display:flex;flex-wrap:wrap;gap:12px">' + ''.join(
            f'<div style="width:140px">'
            f'<a href="/photo/patient_extra/{ph["id"]}" target="_blank">'
            f'<img src="/photo/patient_extra/{ph["id"]}" style="width:140px;height:140px;object-fit:cover;border-radius:8px;border:1px solid #ddd"></a>'
            f'<div style="font-size:12px;color:#555;margin-top:4px">{ph["caption"] or "—"}</div>'
            f'<div style="font-size:11px;color:#888">{ph["features"] or ""}</div>'
            f'<div style="font-size:10px;color:#aaa">{ph["created_at"] or ""}</div>'
            + (f'<button onclick="delPatientPhoto({ph["id"]},{pid})" class="btn btn-red btn-sm" style="margin-top:4px;width:100%%">حذف</button>' if can_del else '')
            + '</div>' for ph in photos) + '</div>' if photos else '<p style="color:#999">لا توجد صور</p>'
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>📷 صور المريض: {p['first_name']} {p['family_name'] or ''} ({len(photos)} صورة)
          <a href="/patients/{pid}" class="btn btn-gray btn-sm">← بطاقة المريض</a></h2>
          {grid}
        </div>
        <div class="card"><h2>رفع صور جديدة</h2>
          <form id="mainForm" method="POST" action="/patients/photo_upload" enctype="multipart/form-data" class="form-row three">
            <input type="hidden" name="patient_id" value="{pid}">
            <div><label>التعليق</label><input name="caption" placeholder="وصف الصورة..."></div>
            <div><label>السمات</label><input name="features" placeholder="وسوم للبحث..."></div>
            <div><label>من المعرض</label><input type="file" name="photo" accept="image/*" multiple></div>
            <div><label>📷 التقاط مباشر</label><input type="file" name="photo" accept="image/*" capture="environment"></div>
          </form>
          <button type="submit" form="mainForm" class="btn btn-green" style="margin-top:10px">رفع الصور</button>
        </div>
        <script>
        function delPatientPhoto(photoid,pid){{
          if(!confirm('حذف هذه الصورة نهائياً؟')) return;
          fetch('/api/delete_patient_photo',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:photoid,patient_id:pid}})}})
            .then(r=>r.json()).then(d=>{{if(d.ok)location.reload();else alert(d.error||'خطأ')}});
        }}
        </script>"""
        self.html(self._hp("صور المريض", body))

    def pg_patient_form(self, conn, pid=None, duplicate=False):
        if pid:
            row = conn.execute('SELECT * FROM patients WHERE id=?', (pid,)).fetchone()
            p = dict(row) if row else {}
            if duplicate:
                p.pop('id', None)
                p['patient_number'] = ''  # force user to set new patient number
                pid = None  # save as new
        else:
            p = {}
        fv = lambda k: str(p.get(k, '') or '')
        feat_sug2 = conn.execute("SELECT DISTINCT features FROM patients WHERE features IS NOT NULL AND features!='' ORDER BY features").fetchall()
        feat_dl2 = ''.join(f'<option value="{r["features"]}">' for r in feat_sug2)
        self.html(self._hp("بيانات المريض", f"""<div class="card">
          <h2>{'تعديل' if pid else 'إضافة مريض جديد'}</h2>
          <form id="mainForm" method="POST" action="/patients/save" enctype="multipart/form-data">
          {'<input type="hidden" name="id" value="'+str(pid)+'">' if pid else ''}
          <input type="hidden" name="return_to" value="{self._referer_path()}">
          <div class="form-row"><div><label>الاسم الأول *</label><input name="first_name" value="{fv('first_name')}" required></div>
          <div><label>الكنية</label><input name="family_name" value="{fv('family_name')}"></div></div>
          <div class="form-row"><div><label>اسم الأب</label><input name="father_name" value="{fv('father_name')}"></div>
          <div><label>اسم الأم</label><input name="mother_name" value="{fv('mother_name')}"></div></div>
          <div class="form-row"><div><label>الهاتف</label><input name="phone" value="{fv('phone')}"></div>
          <div><label>تاريخ الميلاد</label><input name="dob" type="date" value="{fv('dob')}"></div></div>
          <div class="form-row one"><div><label>معلومات إضافية</label><input name="contact_info" value="{fv('contact_info')}"></div></div>
          <div class="form-row one"><div><label>سمات <small style="color:#888;font-weight:normal">(اكتب ثم Enter)</small></label>
          <div id="pat_feat_tags" style="display:flex;flex-wrap:wrap;gap:4px;padding:4px 6px;border:1px solid #ccc;border-radius:6px;align-items:center;min-height:38px">
          <input type="text" id="pat_feat_input" list="dl_pat_feat" placeholder="سمة ثم Enter..." style="border:none;outline:none;flex:1;min-width:90px;font-size:13px;padding:4px">
          </div>
          <input type="hidden" name="features" id="pat_f_features" value="{fv('features')}">
          <datalist id="dl_pat_feat">{feat_dl2}</datalist></div></div>
          <div class="form-row"><div><label>صورة من المعرض (اختياري)</label>
          <input type="file" name="photo" accept="image/*" multiple
          style="border:1px solid #ccc;border-radius:6px;padding:6px;width:100%"></div>
          <div><label>📷 التقاط بالكاميرا مباشرة</label>
          <input type="file" name="photo" accept="image/*" capture="environment"
          style="border:1px solid #ccc;border-radius:6px;padding:6px;width:100%"></div></div>
          {'<div style="text-align:center;margin:8px 0"><img src="/photo/patient/'+str(pid)+'" style="max-width:200px;max-height:200px;border-radius:8px;object-fit:cover" onerror="this.style.display=none"></div>' if pid else ''}
          <br><button type="submit" class="btn btn-green">💾 حفظ</button>
          <a href="javascript:history.back()" class="btn btn-gray" style="margin-right:8px">إلغاء</a>
          </form></div>
          <script>document.addEventListener('DOMContentLoaded',function(){{if(typeof initTagChips==='function')initTagChips('pat_feat_tags','pat_feat_input','pat_f_features');}});</script>"""))

    def pg_session(self, conn, sid, m, e):
        s = conn.execute("SELECT * FROM sessions WHERE id=?", (sid,)).fetchone()
        if not s: self.html(self._hp("خطأ", "<div class='card'>الجلسة غير موجودة</div>")); return
        s = dict(s)
        def sv(k, lbl, unit=''):
            v = s.get(k)
            if not v and v != 0: return ''
            return f"<div><label>{lbl}</label><div class='val-display'>{v}{unit}</div></div>"
        # Related patient
        pt = conn.execute("SELECT * FROM patients WHERE patient_number=?", (s.get('patient_number'),)).fetchone()
        pt_link = ''
        if pt:
            pt_link = f"<a href='/patients/{pt['id']}' class='btn btn-blue btn-sm'>بطاقة المريض</a>"
        # Related lab orders for same patient + tooth
        labs = conn.execute(
            "SELECT * FROM lab_orders WHERE patient_number=? ORDER BY rowid DESC",
            (s.get('patient_number'),)).fetchall()
        lab_rows = ''.join([
            f"<tr><td>{l['send_date'] or ''}</td><td>{l['lab_name'] or ''}</td>"
            f"<td>{l['work_type'] or ''}</td><td>{l['tooth_number'] or ''}</td>"
            f"<td>{l['total_price'] or 0}$</td><td>{l['paid'] or 0}$</td>"
            f"<td><a href='/lab/{l['id']}' class='btn btn-blue btn-sm'>عرض</a> "
            f"<a href='/lab/{l['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a></td></tr>"
            for l in labs
        ]) or "<tr><td colspan='7' style='text-align:center;color:#999;padding:12px'>لا توجد أعمال مخبر</td></tr>"

        # Build field display - group by section
        h = []
        h.append(f'''<div class="card">
        <h2>جلسة — {s.get("patient_label") or ""} <span>
          <a href="/sessions/{sid}/edit" class="btn btn-gray btn-sm">تعديل</a> <a href="/sessions/{sid}/duplicate" class="btn btn-blue btn-sm">نسخ</a>
          <button class="btn btn-red btn-sm"
           onclick="if(confirm('حذف هذه الجلسة نهائياً؟')){{fetch('/api/delete_session',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:{sid}}})}}).then(()=>location.href='/sessions')}}">حذف</button>
          {pt_link}
        </span></h2>
        <div class="form-row three">''')
        for k, lbl in [("start_datetime","التاريخ والوقت"),("tooth_number","رقم السن"),("teeth_count","عدد الأسنان")]:
            v = s.get(k) or "—"
            h.append(f"<div><label>{lbl}</label><div class='val-display'>{v}</div></div>")
        h.append("</div>")
        _patient_rem_count = int(s.get('reminder_sms_count') or 0)
        _doctor_rem_count = int(s.get('doctor_reminder_sms_count') or 0)
        if _patient_rem_count or _doctor_rem_count:
            _rem_badges = []
            if _patient_rem_count: _rem_badges.append(f"<span style='font-size:11px;color:#155724;background:#d4edda;border-radius:8px;padding:3px 7px'>👤✅×{_patient_rem_count} للمريض</span>")
            if _doctor_rem_count: _rem_badges.append(f"<span style='font-size:11px;color:#24527a;background:#dcecff;border-radius:8px;padding:3px 7px'>👨‍⚕️✅×{_doctor_rem_count} للطبيب</span>")
            h.append("<div class='form-row one'><div><label>إشعارات المواعيد</label><div class='val-display' style='display:flex;gap:8px;flex-wrap:wrap'>" + ' '.join(_rem_badges) + "</div></div></div>")

        if s.get("treatment_type"):
            h.append(f"<div class='form-row'><div><label>نوع المعالجة</label>"
                     f"<div class='val-display' style='font-weight:bold;color:#1a6b3c'>{s['treatment_type']}</div></div></div>")

        # Endo fields + canal details
        endo_fields = [("endo_type","نوع المعالجة اللبية"),("endo_stage","مرحلة المعالجة اللبية"),("canal_count","عدد الأقنية"),("canals_present","الأقنية")]
        endo_vals = [(lbl, s[k]) for k,lbl in endo_fields if s.get(k)]
        if endo_vals:
            h.append("<div class='form-row three'>")
            for lbl, v in endo_vals:
                h.append(f"<div><label>{lbl}</label><div class='val-display'>{v}</div></div>")
            h.append("</div>")
        # Canal detail table
        if s.get('canal_details'):
            try:
                cd = json.loads(s['canal_details'])
                chosen = [c.strip() for c in (s.get('canals_present') or '').split(',') if c.strip()]
                if cd and chosen:
                    h.append('<div style="overflow-x:auto;margin-bottom:12px"><table style="width:100%%;border-collapse:collapse;font-size:12px">')
                    h.append('<tr style="background:#1a6b3c;color:white">'
                             '<th style="padding:6px 8px">القناة</th>'
                             '<th style="padding:6px 8px">الطول (mm)</th>'
                             '<th style="padding:6px 8px">النقطة المرجعية</th>'
                             '<th style="padding:6px 8px">الحالة</th>'
                             '<th style="padding:6px 8px">قياس التحضير</th>'
                             '<th style="padding:6px 8px">قمعية القناة</th>'
                             '<th style="padding:6px 8px">ملاحظات</th></tr>')
                    for c in chosen:
                        d = cd.get(c, {})
                        if any(d.values()):
                            h.append(f'<tr><td style="padding:5px 8px;font-weight:bold;color:#1a6b3c">{c}</td>'
                                     f'<td style="padding:5px 8px">{d.get("len","")}</td>'
                                     f'<td style="padding:5px 8px">{d.get("ref","")}</td>'
                                     f'<td style="padding:5px 8px">{d.get("state","")}</td>'
                                     f'<td style="padding:5px 8px">{d.get("prep","")}</td>'
                                     f'<td style="padding:5px 8px">{d.get("taper","")}</td>'
                                     f'<td style="padding:5px 8px">{d.get("note","")}</td></tr>')
                    h.append('</table></div>')
            except Exception:
                pass

        # Resto fields
        resto_fields = [("resto_type","نوع الترميم"),("resto_category","صنف الترميم"),("resto_material","مادة الترميم")]
        resto_vals = [(lbl, s[k]) for k,lbl in resto_fields if s.get(k)]
        if resto_vals:
            h.append("<div class='form-row three'>")
            for lbl, v in resto_vals:
                h.append(f"<div><label>{lbl}</label><div class='val-display'>{v}</div></div>")
            h.append("</div>")

        # Crown fields
        crown_fields = [("prosthetic_stage","مرحلة التعويض"),("prosthetic_work","التعويض")]
        crown_vals = [(lbl, s[k]) for k,lbl in crown_fields if s.get(k)]
        if crown_vals:
            h.append("<div class='form-row'>")
            for lbl, v in crown_vals:
                h.append(f"<div><label>{lbl}</label><div class='val-display'>{v}</div></div>")
            h.append("</div>")

        # Common fields
        other_fields = [("clinic_number","رقم العيادة"),("session_period","فترة الجلسة (دقيقة)"),("color","اللون"),("session_duration","مدة الجلسة (دقيقة)"),("referring_doctor","الطبيب المعالج")]
        other_vals = [(lbl, s[k]) for k,lbl in other_fields if s.get(k)]
        if other_vals:
            h.append("<div class='form-row three'>")
            for lbl, v in other_vals:
                h.append(f"<div><label>{lbl}</label><div class='val-display'>{v}</div></div>")
            h.append("</div>")

        # Financials — gated by role
        _show_fin = self._can('view_financials')
        _show_paid_only = self._role() in ('receptionist', 'assistant')
        if _show_fin:
            h.append(f"""<div class="form-row three" style="margin-top:12px">
          <div><label>التكلفة اليدوية</label><div class='val-display'>{_i(s.get('manual_cost')):,} ل.س</div></div>
          <div><label>تكاليف إضافية</label><div class='val-display'>{_i(s.get('extra_costs')):,} ل.س</div></div>
          <div><label>حسم</label><div class='val-display'>{_i(s.get('discount')):,} ل.س</div></div>
        </div>
        <div class="form-row three">
          <div><label>إجمالي التكاليف</label><div class='val-display' style='font-weight:bold'>{_i(s.get('total_cost')):,} ل.س</div></div>
          <div><label>المدفوع
            {('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;padding:2px 6px;margin-right:6px" title="عدد إشعارات الدفع المرسلة: ' + str(int(s.get('payment_sms_sent') or 0)) + '">💳✅×' + str(int(s.get('payment_sms_sent') or 0)) + '</span>') if int(s.get('payment_sms_sent') or 0) > 0 else ''}
          </label><div class='val-display' style='color:green;font-weight:bold'>{_i(s.get('total_paid')):,} ل.س</div></div>
          <div><label>الباقي</label><div class='val-display' style='color:{"red" if (s.get("remaining") or 0)>0 else "green"};font-weight:bold'>{_i(s.get('remaining')):,} ل.س</div></div>
        </div>""")
        elif _show_paid_only:
            h.append(f"""<div class="form-row" style="margin-top:12px">
          <div><label>المدفوع
            {('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;padding:2px 6px;margin-right:6px" title="عدد إشعارات الدفع المرسلة: ' + str(int(s.get('payment_sms_sent') or 0)) + '">💳✅×' + str(int(s.get('payment_sms_sent') or 0)) + '</span>') if int(s.get('payment_sms_sent') or 0) > 0 else ''}
          </label><div class='val-display' style='color:green;font-weight:bold'>{_i(s.get('total_paid')):,} ل.س</div></div>
        </div>""")

        if s.get("description"):
            h.append(f"<div class='form-row one'><div><label>ملاحظات</label><div class='val-display'>{s['description']}</div></div></div>")
        if s.get("features"):
            h.append(f"<div class='form-row one'><div><label>سمات</label><div class='val-display' style='color:#1a6b3c'>{s['features']}</div></div></div>")
        if s.get("photo_tag"):
            h.append(f"<div class='form-row one'><div><label>وسم الصورة</label><div class='val-display'>{s['photo_tag']}</div></div></div>")
        h.append(f'<img src="/photo/session/{sid}" style="max-width:200px;max-height:200px;border-radius:8px;object-fit:cover;margin:8px 0" onerror="this.style.display=none">')
        h.append("</div>")  # end main card

        # Lab orders card
        h.append(f"""<div class="card"><h2>أعمال المخبر المرتبطة ({len(labs)})
          <a href="/lab/new?pnum={s.get('patient_number','')}&tooth={s.get('tooth_number','')}" class="btn btn-green btn-sm">+ طلب جديد</a></h2>
          <table><tr><th>الإرسال</th><th>المخبر</th><th>العمل</th><th>السن</th><th>السعر</th><th>المدفوع</th><th></th></tr>
          {lab_rows}</table></div>""")

        self.html(self._hp("جلسة", '\n'.join(h)))

    def pg_sessions(self, conn, search, m, e):
        from urllib.parse import parse_qs, urlparse
        pars2 = urlparse(self.path)
        qs2 = parse_qs(pars2.query)
        qg = lambda k: unquote(qs2.get(k, [''])[0])

        date_from   = qg('date_from')
        date_to     = qg('date_to')
        f_doctor    = qg('doctor')
        f_treatment = qg('treatment')
        f_features  = qg('features')
        order_by    = qg('order_by') or 'date'
        order_dir   = qg('order_dir') or 'desc'

        conditions = []
        values = []

        # Show only completed or cancelled sessions in the sessions list.
        # Sessions with NULL status are treated by datetime: past = completed, future = upcoming (hidden).
        now_iso = datetime.now().strftime('%Y-%m-%d %H:%M:%S')
        conditions.append(
            "(session_status IN ('completed','cancelled') OR "
            "(session_status IS NULL AND (start_datetime IS NULL OR start_datetime <= ?)))")
        values.append(now_iso)

        if search:
            conditions.append("(patient_label LIKE ? OR treatment_type LIKE ? OR CAST(tooth_number AS TEXT)=? OR features LIKE ?)")
            values += [f'%{search}%', f'%{search}%', search, f'%{search}%']
        if date_from:
            conditions.append("start_datetime >= ?")
            values.append(date_from + ' 00:00:00')
        if date_to:
            conditions.append("start_datetime <= ?")
            values.append(date_to + ' 23:59:59')
        if f_doctor:
            conditions.append("referring_doctor LIKE ?")
            values.append(f'%{f_doctor}%')
        if f_treatment:
            conditions.append("treatment_type = ?")
            values.append(f_treatment)
        if f_features:
            conditions.append("features LIKE ?")
            values.append(f'%{f_features}%')

        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''

        order_col = 'start_datetime' if order_by == 'date' else 'created_at'
        order_sql = f"ORDER BY {order_col} {'ASC' if order_dir == 'asc' else 'DESC'}"

        # Always fetch all matching rows — no LIMIT
        sql = f"SELECT * FROM sessions {where} {order_sql}"
        rows = conn.execute(sql, values).fetchall()

        # Financial totals of filtered results
        def _ns(v):
            try: return float(v) if v is not None and str(v).strip() not in ('','None') else 0.0
            except: return 0.0
        def _eff_paid(r):
            # Use total_paid if set, else sum individual paid fields
            tp = _ns(r['total_paid'])
            if tp: return tp
            return sum(_ns(r[k]) for k in ('paid_endo','paid_resto','paid_prosthetic','paid_extraction','paid_child','paid_surgery','paid_perio','paid_exam') if k in r.keys())
        sum_cost = sum(_ns(r['total_cost']) for r in rows)
        sum_paid = sum(_eff_paid(r) for r in rows)
        sum_rem  = sum(_ns(r['remaining'])  for r in rows)

        # Treatment type options for filter dropdown
        tt_rows = conn.execute("SELECT DISTINCT treatment_type FROM sessions WHERE treatment_type IS NOT NULL AND treatment_type != '' ORDER BY treatment_type").fetchall()
        tt_opts = '<option value="">— كل المعالجات —</option>' + ''.join(
            f'<option value="{r["treatment_type"]}" {"selected" if f_treatment==r["treatment_type"] else ""}>{r["treatment_type"]}</option>'
            for r in tt_rows)

        order_date_sel   = 'selected' if order_by == 'date' else ''
        order_create_sel = 'selected' if order_by == 'created_at' else ''
        order_asc_sel    = 'selected' if order_dir == 'asc' else ''
        order_desc_sel   = 'selected' if order_dir == 'desc' else ''

        # Determine if any filter is active to auto-expand panel
        filter_active = any([date_from, date_to, f_doctor, f_treatment, f_features])
        filter_display = 'block' if filter_active else 'none'

        # Features suggestions
        feat_rows = conn.execute("SELECT DISTINCT features FROM sessions WHERE features IS NOT NULL AND features != '' ORDER BY features").fetchall()
        feat_opts = '<option value="">— كل السمات —</option>' + ''.join(
            f'<option value="{r["features"]}" {"selected" if f_features==r["features"] else ""}>{r["features"]}</option>'
            for r in feat_rows)

        filter_bar = (
            '<div style="margin-bottom:10px">'
            '<button type="button" onclick="toggleFilter()" class="btn btn-gray btn-sm" id="filterToggleBtn">'
            + ('▲ إخفاء الفلتر' if filter_active else '▼ إظهار الفلتر') +
            '</button></div>'
            '<div id="filterPanel" style="display:' + filter_display + '">'
            '<form method="GET" action="/sessions" style="background:#f0f9f4;border:1px solid #c3e6cb;'
            'border-radius:8px;padding:12px;margin-bottom:14px;direction:rtl">'
            '<div style="display:grid;grid-template-columns:1fr 1fr 1fr;gap:10px;margin-bottom:10px">'
            '<div><label style="font-size:11px;color:#555;display:block;margin-bottom:3px">من تاريخ</label>'
            f'<input type="date" name="date_from" value="{date_from}" style="width:100%%;padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px"></div>'
            '<div><label style="font-size:11px;color:#555;display:block;margin-bottom:3px">إلى تاريخ</label>'
            f'<input type="date" name="date_to" value="{date_to}" style="width:100%%;padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px"></div>'
            '<div><label style="font-size:11px;color:#555;display:block;margin-bottom:3px">الطبيب</label>'
            f'<select name="doctor" style="width:100%%;padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px">'
            f'<option value="">كل الأطباء</option>'
            + ''.join(f'<option value="{d}" {"selected" if f_doctor==d else ""}>{d}</option>'
                      for d in self._get_doctors_list(conn))
            + '</select></div>'
            '</div>'
            '<div style="display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:10px">'
            '<div><label style="font-size:11px;color:#555;display:block;margin-bottom:3px">نوع المعالجة</label>'
            f'<select name="treatment" style="width:100%%;padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px">{tt_opts}</select></div>'
            '<div><label style="font-size:11px;color:#555;display:block;margin-bottom:3px">السمات</label>'
            f'<input type="text" name="features" value="{f_features}" list="feat_dl" placeholder="سمة..." style="width:100%%;padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px">'
            f'<datalist id="feat_dl">{feat_opts}</datalist></div>'
            '</div>'
            '<div style="display:flex;gap:10px;align-items:center;flex-wrap:wrap">'
            '<div style="display:flex;gap:6px;align-items:center"><label style="font-size:12px">ترتيب حسب:</label>'
            f'<select name="order_by" style="padding:5px;border:1px solid #ccc;border-radius:4px;font-size:13px">'
            f'<option value="date" {order_date_sel}>تاريخ الجلسة</option>'
            f'<option value="created_at" {order_create_sel}>تاريخ الإضافة</option>'
            '</select>'
            f'<select name="order_dir" style="padding:5px;border:1px solid #ccc;border-radius:4px;font-size:13px">'
            f'<option value="desc" {order_desc_sel}>تنازلي</option>'
            f'<option value="asc" {order_asc_sel}>تصاعدي</option>'
            '</select></div>'
            '<button type="submit" class="btn btn-green" style="padding:6px 16px">تصفية</button>'
            '<a href="/sessions" class="btn btn-gray" style="padding:6px 12px">إعادة تعيين</a>'
            f'<input type="hidden" name="search" value="{search}">'
            '</div></form>'
            '</div>'
            '<script>'
            'function toggleFilter(){'
            '  var p=document.getElementById("filterPanel");'
            '  var b=document.getElementById("filterToggleBtn");'
            '  if(p.style.display==="none"){p.style.display="block";b.textContent="▲ إخفاء الفلتر";}'
            '  else{p.style.display="none";b.textContent="▼ إظهار الفلتر";}'
            '}'
            '</script>'
        )

        tr = ''.join([
            '<tr style="cursor:pointer" onclick="location=\'/sessions/' + str(s['id']) + '\'">'
            '<td>' + (s['start_datetime'] or '')[:16] + '</td>'
            '<td>' + (s['patient_label'] or '') + '</td>'
            '<td>' + (s['treatment_type'] or '') + '</td>'
            '<td>' + str(s['tooth_number'] or '') + '</td>'
            '<td>' + (s['referring_doctor'] or '') + '</td>'
            '<td>' + '{:,}'.format(_i(s['total_cost'])) + '</td>'
            '<td><span class="badge ' + ('badge-red' if _n(s['remaining']) > 0 else 'badge-green') + '">' + '{:,}'.format(_i(s['remaining'])) + '</span></td>'
            '<td><a href="/sessions/' + str(s['id']) + '" class="btn btn-blue btn-sm" onclick="event.stopPropagation()">عرض</a></td>'
            '</tr>'
            for s in rows
        ])

        totals_label = 'إجماليات النتائج المصفاة' if any([search, date_from, date_to, f_doctor, f_treatment, f_features]) else 'إجماليات كل الجلسات'
        show_fin = self._can('view_financials')
        fin_card = f"""<div class="card"><h2>إجماليات الجلسات <small style="font-size:12px;color:#888;font-weight:normal">({totals_label})</small></h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{int(sum_cost):,}</div><div class="lbl">إجمالي التكاليف (ل.س)</div></div>
            <div class="fin-item"><div class="val" style="color:green">{int(sum_paid):,}</div><div class="lbl">إجمالي المدفوع (ل.س)</div></div>
            <div class="fin-item"><div class="val" style="color:{'red' if sum_rem>0 else 'green'}">{int(sum_rem):,}</div><div class="lbl">إجمالي المتبقي (ل.س)</div></div>
          </div></div>""" if show_fin else ''
        fin_cols = '<th>التكلفة</th><th>الباقي</th>' if show_fin else ''
        fin_tds = lambda s: f'<td>{int(_n(s["total_cost"])):,}</td><td><span class="badge {"badge-red" if _n(s["remaining"])>0 else "badge-green"}">{int(_n(s["remaining"])):,}</span></td>' if show_fin else ''

        tr = ''.join([
            '<tr style="cursor:pointer" onclick="location=\'/sessions/' + str(s['id']) + '\'">'
            '<td>' + (s['start_datetime'] or '')[:16] + '</td>'
            '<td>' + (s['patient_label'] or '') + '</td>'
            '<td>' + (s['treatment_type'] or '') + '</td>'
            '<td>' + str(s['tooth_number'] or '') + '</td>'
            '<td>' + (s['referring_doctor'] or '') + '</td>'
            + fin_tds(s) +
            '<td><a href="/sessions/' + str(s['id']) + '" class="btn btn-blue btn-sm" onclick="event.stopPropagation()">عرض</a></td>'
            '</tr>'
            for s in rows
        ])

        self.html(self._hp("الجلسات", f"""{al(m)}{al(e,'error')}
        {fin_card}
        <div class="card"><h2>الجلسات ({len(rows)}) <a href='/sessions/new' class='btn btn-green btn-sm'>+ جلسة جديدة</a></h2>
        <div class="search-bar"><input type="text" id="s" placeholder="بحث باسم المريض..." value="{search}" oninput="debounceSearch(this,'/sessions')" onkeydown="if(event.key=='Enter')location='/sessions?search='+encodeURIComponent(this.value)">
        <button class="btn btn-green" onclick="location='/sessions?search='+encodeURIComponent(document.getElementById('s').value)">بحث</button></div>
        {filter_bar}
        <table><tr><th>التاريخ</th><th>المريض</th><th>المعالجة</th><th>السن</th><th>الطبيب</th>{fin_cols}<th></th></tr>
        {tr or "<tr><td colspan='8' style='text-align:center;color:#999;padding:20px'>لا توجد جلسات</td></tr>"}
        </table></div>"""))

    def pg_session_picker(self, conn, patient_num, exclude_sid):
        """Compact read-only popup: pick a previous session of this patient to clone from."""
        rows = []
        if patient_num:
            rows = conn.execute(
                "SELECT * FROM sessions WHERE patient_number=? AND id != ? ORDER BY start_datetime DESC LIMIT 50",
                (patient_num, int(exclude_sid) if exclude_sid else -1)).fetchall()
        def _esc(v):
            return json.dumps(v if v is not None else '')
        items = ''
        for s in rows:
            sd = dict(s)
            label = f"{s['start_datetime'] or ''} — {s['treatment_type'] or ''} (سن {s['tooth_number'] or '—'})"
            payload = json.dumps(sd, ensure_ascii=False, default=str)
            items += f"""<div class="pk-item" onclick='parent.postMessage({{gsCloneSession:{payload}}},"*")'>
                <div>{label}</div>
                <div style="font-size:11px;color:#888">التكلفة: {_i(s['total_cost']):,} | المدفوع: {_i(s['total_paid']):,}</div>
                </div>"""
        html = f"""<!DOCTYPE html><html dir="rtl" lang="ar"><head><meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <style>body{{font-family:'Segoe UI',Arial,sans-serif;padding:8px;font-size:13px}}
        h3{{color:#1a6b3c;margin-bottom:8px}}
        .pk-item{{padding:9px 10px;border:1px solid #e0e0e0;border-radius:6px;margin-bottom:6px;cursor:pointer}}
        .pk-item:hover{{background:#e8f5ee}}</style></head><body>
        <h3>اختر جلسة لاستنساخ بياناتها</h3>
        {items or "<p style='color:#999'>لا توجد جلسات سابقة لهذا المريض</p>"}
        </body></html>"""
        self.send_response(200)
        self.send_header('Content-Type', 'text/html; charset=utf-8')
        data = html.encode('utf-8')
        self.send_header('Content-Length', len(data))
        self.end_headers(); self.wfile.write(data)

    def pg_slot_picker(self, conn, clinic_n, date_s, sid):
        """Compact read-only popup: pick a free 15-min slot for a given day/clinic."""
        from datetime import timedelta
        if not date_s:
            date_s = date.today().isoformat()
        clinic_n = int(clinic_n or 1)
        day_start = datetime.fromisoformat(date_s + ' 08:00')
        day_end = datetime.fromisoformat(date_s + ' 22:00')
        existing = conn.execute(
            "SELECT id, patient_label, start_datetime, session_period FROM sessions "
            "WHERE clinic_number=? AND start_datetime IS NOT NULL AND start_datetime LIKE ? AND id != ?",
            (clinic_n, date_s + '%', int(sid) if sid else -1)).fetchall()
        busy = []
        for ex in existing:
            try:
                ex_dt = datetime.fromisoformat((ex['start_datetime'] or '').replace('T', ' ')[:16])
                ex_p = int(ex['session_period'] or 30)
                busy.append((ex_dt, ex_dt + timedelta(minutes=ex_p), ex['patient_label'] or ''))
            except Exception: continue
        slots = []
        t = day_start
        while t < day_end:
            occ = next((b for b in busy if t >= b[0] and t < b[1]), None)
            slots.append((t, occ))
            t += timedelta(minutes=15)
        rows_html = ''
        for t, occ in slots:
            tstr = t.strftime('%H:%M')
            iso = t.strftime('%Y-%m-%dT%H:%M')
            if occ:
                rows_html += f'<div class="slot busy" title="{occ[2]}">{tstr} — مشغول ({occ[2]})</div>'
            else:
                rows_html += f'<div class="slot free" onclick=\'parent.postMessage({{gsSlotPicked:"{iso}"}},"*")\'>{tstr} — متاح</div>'
        prev_day = (datetime.fromisoformat(date_s) - timedelta(days=1)).date().isoformat()
        next_day = (datetime.fromisoformat(date_s) + timedelta(days=1)).date().isoformat()

        # ── Week strip: 7 day-tabs (Sat→Fri) for quick navigation, plus week prev/next ──
        cur_date = datetime.fromisoformat(date_s).date()
        week_start = cur_date - timedelta(days=(cur_date.weekday() + 2) % 7)  # week starts Saturday
        ar_wd = ['سبت','أحد','إثنين','ثلاثاء','أربعاء','خميس','جمعة']
        day_tabs = ''
        for i in range(7):
            d = week_start + timedelta(days=i)
            d_iso = d.isoformat()
            is_active = (d_iso == date_s)
            day_tabs += (f'<div class="day-tab{" active" if is_active else ""}" '
                         f'onclick="location.href=\'/calendar/slotpicker?clinic={clinic_n}&date={d_iso}&sid={sid or ""}\'">'
                         f'<div class="dt-wd">{ar_wd[i]}</div><div class="dt-num">{d.day}</div></div>')
        prev_week = (week_start - timedelta(days=7)).isoformat()
        next_week = (week_start + timedelta(days=7)).isoformat()

        html = f"""<!DOCTYPE html><html dir="rtl" lang="ar"><head><meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <style>body{{font-family:'Segoe UI',Arial,sans-serif;padding:8px;font-size:13px}}
        h3{{color:#1a6b3c;margin-bottom:8px;display:flex;justify-content:space-between;align-items:center}}
        .nav-btn{{background:#1a6b3c;color:white;border:none;border-radius:4px;padding:4px 10px;cursor:pointer;font-size:13px}}
        .week-strip{{display:flex;justify-content:space-between;align-items:center;gap:4px;margin-bottom:10px}}
        .week-nav{{background:none;border:none;color:#1a6b3c;font-size:16px;cursor:pointer;padding:2px 4px;flex-shrink:0}}
        .day-tabs{{display:flex;gap:3px;flex:1;overflow-x:auto}}
        .day-tab{{flex:1;min-width:38px;text-align:center;padding:5px 2px;border-radius:6px;cursor:pointer;background:#f2f2f2}}
        .day-tab.active{{background:#1a6b3c;color:white;font-weight:bold}}
        .day-tab:hover{{background:#c8ecd9}}
        .day-tab.active:hover{{background:#1a6b3c}}
        .dt-wd{{font-size:10px;opacity:.8}}
        .dt-num{{font-size:14px}}
        .slot{{padding:7px 10px;border-radius:5px;margin-bottom:4px;font-size:13px}}
        .slot.free{{background:#e8f5ee;cursor:pointer;color:#1a6b3c;font-weight:bold}}
        .slot.free:hover{{background:#c8ecd9}}
        .slot.busy{{background:#fdecea;color:#c0392b}}</style></head><body>
        <div class="week-strip">
          <button class="week-nav" onclick="location.href='/calendar/slotpicker?clinic={clinic_n}&date={prev_week}&sid={sid or ''}'">▸</button>
          <div class="day-tabs">{day_tabs}</div>
          <button class="week-nav" onclick="location.href='/calendar/slotpicker?clinic={clinic_n}&date={next_week}&sid={sid or ''}'">◂</button>
        </div>
        <h3><button class="nav-btn" onclick="location.href='/calendar/slotpicker?clinic={clinic_n}&date={prev_day}&sid={sid or ''}'">▸ اليوم السابق</button>
        {date_s} (عيادة {clinic_n})
        <button class="nav-btn" onclick="location.href='/calendar/slotpicker?clinic={clinic_n}&date={next_day}&sid={sid or ''}'">اليوم التالي ◂</button></h3>
        {rows_html}
        </body></html>"""
        self.send_response(200)
        self.send_header('Content-Type', 'text/html; charset=utf-8')
        data = html.encode('utf-8')
        self.send_header('Content-Length', len(data))
        self.end_headers(); self.wfile.write(data)

    _SESSION_IMPORT_FIELDS = [
        'endo_type', 'endo_stage', 'canal_count', 'canals_present',
        'len_b', 'ref_b', 'len_l', 'ref_l', 'len_p', 'ref_p', 'len_m', 'ref_m', 'len_d', 'ref_d',
        'len_mb', 'ref_mb', 'len_ml', 'ref_ml', 'len_db', 'ref_db', 'len_dl', 'ref_dl',
        'len_mb2', 'ref_mb2', 'len_mm', 'ref_mm', 'len_md', 'len_db2', 'len_p2',
        'resto_type', 'resto_material', 'cavity_size',
        'prosthetic_stage', 'prosthetic_work', 'color',
        'extraction_type', 'surgery_type', 'child_treatment_type', 'child_treatment_stage',
        'features', 'referring_doctor',
    ]

    def pg_session_form(self, conn, pid=None, sid=None, duplicate=False, tooth=None, tt=None):
        import json as _j
        s = {}
        pdbid = str(pid) if pid else ''
        inherited_pid = bool(pid and not sid)

        if sid:
            row = conn.execute("SELECT * FROM sessions WHERE id=?", (sid,)).fetchone()
            if row:
                s = dict(row)
                if duplicate:
                    s.pop('id', None)  # clear ID so it saves as new
                    s['start_datetime'] = datetime.now().strftime('%Y-%m-%dT%H:%M')
                    sid = None  # treat as new entry
                pr = conn.execute("SELECT id FROM patients WHERE patient_number=?",
                                  (s.get('patient_number'),)).fetchone()
                if pr:
                    pdbid = str(pr['id'])
                    inherited_pid = True

        elif pid:
            pr = conn.execute("SELECT * FROM patients WHERE id=?", (pid,)).fetchone()
            if pr:
                s['patient_label'] = "{} {} {}".format(
                    pr['patient_number'], pr['first_name'], pr['family_name'] or '').strip()
                s['patient_number'] = pr['patient_number']
                if tooth and tt:
                    # قادم من القائمة الحلقية لنوع المعالجة على المخطط البصري لبطاقة
                    # المريض — نفتح جلسة جديدة بهذا السن ونوع المعالجة، ونستورد بيانات
                    # آخر جلسة سابقة لنفس السن ونفس نوع المعالجة عند هذا المريض إن وُجدت
                    s['tooth_number'] = str(tooth)
                    s['treatment_type'] = tt
                    last = conn.execute(
                        "SELECT * FROM sessions WHERE patient_number=? AND treatment_type=? "
                        "AND (',' || tooth_number || ',') LIKE ('%,' || ? || ',%') "
                        "ORDER BY start_datetime DESC LIMIT 1",
                        (pr['patient_number'], tt, str(tooth))).fetchone()
                    if last:
                        last_d = dict(last)
                        for k in self._SESSION_IMPORT_FIELDS:
                            v = last_d.get(k)
                            if v not in (None, ''):
                                s[k] = v

        def fv(k): return str(s.get(k, '') or '')

        # Resolve current patient's phone directly from DB (reliable fallback,
        # independent of the JS-side PTS array / pnum matching)
        cur_phone = ''
        _phone_warn_html = ''
        try:
            _cp_pnum = s.get('patient_number')
            if _cp_pnum:
                _cp_row = conn.execute(
                    "SELECT phone FROM patients WHERE patient_number=?",
                    (_cp_pnum,)).fetchone()
                if _cp_row:
                    cur_phone = str(_cp_row['phone'] or '')
                    _ph_digits = ''.join(c for c in cur_phone if c.isdigit())
                    if cur_phone and len(_ph_digits) < 7:
                        _phone_warn_html = (f"<div class='alert alert-error' style='margin-bottom:8px'>"
                                            f"⚠️ رقم هاتف المريض ({cur_phone}) يحتوي على أقل من 7 أرقام — يرجى التحقق منه وتصحيحه في بطاقة المريض</div>")
        except Exception:
            cur_phone = ''

        # ── Data for dropdowns ── (no LIMIT: every patient must be searchable/selectable)
        pts = conn.execute(
            "SELECT id, patient_number, first_name, family_name, phone FROM patients "
            "ORDER BY patient_number+0 DESC").fetchall()
        pts_json = _j.dumps([{
            "id": p['id'],
            "pnum": p['patient_number'],
            "phone": str(p['phone'] or ''),
            "v": "{} {} {}".format(p['patient_number'], p['first_name'], p['family_name'] or '').strip(),
            "n": "{} {}".format(p['first_name'], p['family_name'] or '').strip()
        } for p in pts], ensure_ascii=False)

        lab_pricelist_rows = conn.execute(
            "SELECT work_name, cost_usd FROM lab_pricelist ORDER BY work_name").fetchall()
        lab_worknames_dl = ''.join('<option value="{}">'.format(r['work_name']) for r in lab_pricelist_rows)
        lab_prices_json = _j.dumps(
            {str(a['id']): {r['work_name']: float(r['cost_usd'] or 0) for r in conn.execute("SELECT work_name,cost_usd FROM lab_pricelist WHERE lab_id=?", (a['id'],)).fetchall()} for a in conn.execute("SELECT id FROM lab_accounts").fetchall()}, ensure_ascii=False)
        lab_names = [r['lab_name'] for r in conn.execute(
            "SELECT DISTINCT lab_name FROM lab_orders WHERE lab_name IS NOT NULL AND lab_name!='' "
            "ORDER BY lab_name").fetchall()]
        lab_names_dl = ''.join('<option value="{}">'.format(n) for n in lab_names)

        labs = conn.execute(
            "SELECT id, patient_number, patient_label, work_type, tooth_number, send_date "
            "FROM lab_orders ORDER BY rowid DESC LIMIT 300").fetchall()
        labs_json = _j.dumps([{
            "id": l['id'], "pnum": l['patient_number'] or 0,
            "work": l['work_type'] or '',
            "tooth": str(l['tooth_number'] or ''),
            "date": str(l['send_date'] or ''),
            "plabel": str(l['patient_label'] or '')
        } for l in labs], ensure_ascii=False)

        # Doctor list: pull from admin-managed 'doctors' table, fallback to session history
        doc_rows = conn.execute("SELECT name,commission_percent FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()
        db_doctors = [r['name'] for r in doc_rows]
        sess_doctors = [d['referring_doctor'] for d in conn.execute(
            "SELECT DISTINCT referring_doctor FROM sessions "
            "WHERE referring_doctor IS NOT NULL AND referring_doctor != '' "
            "ORDER BY referring_doctor").fetchall()]
        # Merge: db_doctors first (authoritative), then any from sessions not yet in table
        doc_list = list(dict.fromkeys(db_doctors + sess_doctors))
        if not doc_list:
            doc_list = ['د ماهر السحلي']
        cur_doc = fv('referring_doctor') or (doc_list[0] if doc_list else '')
        doc_opts = ''.join(
            '<option value="{d}" {sel}>{d}</option>'.format(
                d=d, sel='selected' if d == cur_doc else '')
            for d in doc_list)

        # Pre-fill from ?dt=YYYY-MM-DDTHH:MM (sent by calendar time-click)
        _url_dt = ''
        try:
            from urllib.parse import parse_qs as _pqs, urlparse as _upl
            _url_dt = _pqs(_upl(self.path).query).get('dt', [''])[0][:16]
        except: pass
        dt = (fv('start_datetime')[:16].replace(' ', 'T')
              if fv('start_datetime')
              else (_url_dt if _url_dt else datetime.now().strftime('%Y-%m-%dT%H:%M')))
        mc = fv('manual_cost')
        ec = fv('extra_costs')
        tp_v = fv('total_paid')
        # Payment SMS sent count — 0 for new sessions, read from record for existing
        _psms_count = int(s.get('payment_sms_sent') or 0)
        # Patient number from record or derived from label
        pnum = s.get('patient_number') or None
        if not pnum:
            try: pnum = int(fv('patient_label').split()[0])
            except: pnum = None
        teeth_c = fv('teeth_count') or '1'
        dur = fv('session_duration') or '30'
        period_v = fv('session_period') or '30'
        _url_clinic = ''
        try:
            _url_clinic = _pqs(_upl(self.path).query).get('clinic', [''])[0]
        except Exception: pass
        clinic_v = fv('clinic_number') or _url_clinic or '1'
        # Get available clinic numbers
        clinic_rows = conn.execute("SELECT clinic_number, label FROM clinic_numbers ORDER BY clinic_number").fetchall()
        if not clinic_rows:
            clinic_rows_opts = '<option value="1">عيادة 1</option>'
        else:
            clinic_rows_opts = ''.join(
                f'<option value="{r["clinic_number"]}" {"selected" if str(r["clinic_number"])==clinic_v else ""}>{r["label"] or ("عيادة " + str(r["clinic_number"]))}</option>'
                for r in clinic_rows)
        tt = fv('treatment_type')
        plabel_safe = fv('patient_label').replace('"', '&quot;')
        pros_safe = fv('prosthetic_work').replace('"', '&quot;')
        pnum_val = str(s.get('patient_number') or 0)

        # ── Autocomplete lists ──
        import json as _jj
        def _cl(key, default):
            try:
                r = conn.execute("SELECT items_json FROM choice_lists WHERE list_key=?", (key,)).fetchone()
                return _jj.loads(r['items_json']) if r else default
            except: return default
        endo_types  = _cl('endo_types',  ['معالجة أولية','معالجة جذرية','إعادة معالجة','حيوية مباشرة','حيوية غير مباشرة'])
        endo_stages = _cl('endo_stages', ['جلسة أولى','جلسة ثانية','جلسة ثالثة','إغلاق','متابعة'])
        resto_types = _cl('resto_types', ['ترميم أمامي','ترميم خلفي','ترميم class I','ترميم class II','ترميم class III','ترميم class IV','ترميم class V'])
        resto_cats  = _cl('resto_cats',  ['مركب','أملغم','زجاجي','كومبوزيت','سيراميك','ذهبي'])
        pros_stages = _cl('prosthetic_stages', ['بصمة أولى','بصمة نهائية','تجربة هيكل','تجربة خزفي','تثبيت مؤقت','تسليم','متابعة'])
        canal_refs_ve   = _cl('canal_refs',  ['النقطة الموافقة','حافة القاطع','حافة الضاحك'])
        canal_states_ve = _cl('canal_states', ['سليم','مفتوح','علاج أولي','معاد علاجه','كسر آلة','تكلس','انحناء'])
        canal_preps_ve  = _cl('canal_preps', ['15','20','25','30','35','40','45','50','55','60','70','80'])
        canal_lengths_ve = _cl('canal_lengths', [str(x) for x in range(10,36)])
        canal_tapers_ve  = _cl('canal_tapers', ['.02','.03','.04','.05','.06','.07','.08'])
        all_canals_ve   = ['B','P/L','D','MB','ML','DB','DL','MB2','DB2','MM','P/L2']
        shade_list_ve   = _cl('tooth_shades', ['A1','A2','A3','A3.5','A4','B1','B2','B3','B4','C1','C2','C3','D2','D3','D4'])

        def dl(lid, vals):
            opts = ''.join('<option value="{}">'.format(v) for v in vals)
            return '<datalist id="{}">{}</datalist>'.format(lid, opts)

        def sel_tt(t):
            return '<option value="{t}" {s}>{t}</option>'.format(
                t=t, s='selected' if tt == t else '')

        tt_list = _cl('treatment_types', ['لبية','ترميمي','تيجان','قلع','جراحة','حول سنية','فحص','أطفال','متحركة'])
        tt_opts = ''.join(sel_tt(t) for t in tt_list)

        # ── Patient field ──
        # Always editable (even when pre-filled from a patient page link) so the user can
        # change the patient before saving. Includes a 👁 view button (opens read-only popup)
        # and a 📋 clone-session button (opens a popup to copy a previous session's data).
        pt_field = (
            '<div style="position:relative;display:flex;gap:4px">'
            '<input type="text" id="pt_s" autocomplete="off" '
            'placeholder="ابحث باسم أو رقم..." value="{}" '
            'style="flex:1" oninput="filterPts(this.value)" '
            'onfocus="filterPts(this.value)" '
            'onblur="setTimeout(function(){{resolveTypedPatient(document.getElementById(\'pt_s\').value);}},200)">'.format(plabel_safe) +
            '<button type="button" class="btn-plus" title="عرض بطاقة المريض" '
            'onclick="viewCurrentPatient()">👁</button>'
            '<button type="button" class="btn-plus" title="استنساخ جلسة سابقة" '
            'onclick="openClonePicker()">📋</button>'
            '<button type="button" class="btn-plus" '
            'onclick="openNewPatient()">+</button>'
            '<div id="pt_dd" style="position:absolute;top:100%;right:0;left:0;'
            'background:white;border:1px solid #ccc;border-radius:6px;z-index:999;'
            'max-height:200px;overflow-y:auto;display:none;'
            'box-shadow:0 4px 12px rgba(0,0,0,.15)"></div>'
            '</div>'
        )

        # ── HTML ──
        h = []
        if _phone_warn_html:
            h.append(_phone_warn_html)
        h.append('<style>')
        h.append('.btn-plus{background:#2980b9;color:white;border:none;border-radius:6px;padding:4px 10px;cursor:pointer;font-size:16px;font-weight:bold;min-height:34px}')
        h.append('#lab_dd div,.pt-dd-item{padding:8px 10px;cursor:pointer;font-size:13px;border-bottom:1px solid #f0f4f0}')
        h.append('#lab_dd div:hover,.pt-dd-item:hover{background:#e8f5ee}')
        h.append('</style>')

        h.append('<div class="card">')
        h.append('<h2>{}</h2>'.format('تعديل جلسة' if sid else 'تسجيل جلسة جديدة'))
        h.append('<form id="mainForm" method="POST" action="/sessions/save" enctype="multipart/form-data">')
        h.append('<input type="hidden" name="return_to" value="{}">'.format(self._referer_path()))
        if sid:
            h.append('<input type="hidden" name="id" value="{}">'.format(sid))
        h.append('<input type="hidden" name="patient_db_id" id="f_pdbid" value="{}">'.format(pdbid))
        h.append('<input type="hidden" name="patient_label" id="f_plabel" value="{}">'.format(plabel_safe))

        # Patient + clinic_number + session_period + datetime
        h.append('<div class="sec-box sec-1"><div class="sec-box-title">📅 بيانات الموعد</div>')
        h.append('<div class="form-row">')
        h.append('<div><label>المريض *</label>{}</div>'.format(pt_field))
        h.append('<div><label>رقم العيادة</label><select name="clinic_number" id="f_cn">{}</select></div>'.format(clinic_rows_opts))
        h.append('</div>')
        h.append('<div class="form-row">')
        try:
            _per_n = int(round(float(period_v) / 15.0) * 15)
        except Exception:
            _per_n = 30
        _per_n = max(15, min(120, _per_n))
        h.append(
          '<div><label>فترة الجلسة (دقيقة)</label>'
          '<div style="padding:4px 2px 0">'
          '<div id="per_label" style="text-align:center;font-weight:bold;color:#1a6b3c;margin-bottom:2px;font-size:14px">{pv} دقيقة</div>'
          '<input type="range" dir="rtl" name="session_period" id="f_sp" min="15" max="120" step="15" value="{pv}" list="per_ticks"'
          ' oninput="document.getElementById(\'per_label\').textContent=this.value+\' دقيقة\'"'
          ' style="width:100%;accent-color:#1a6b3c">'
          '<datalist id="per_ticks">'
          '<option value="15"><option value="30"><option value="45"><option value="60">'
          '<option value="75"><option value="90"><option value="105"><option value="120">'
          '</datalist>'
          '<div dir="ltr" style="display:flex;justify-content:space-between;font-size:10px;color:#888;padding:0 2px">'
          '<span>120</span><span>105</span><span>90</span><span>75</span><span>60</span><span>45</span><span>30</span><span>15</span>'
          '</div></div></div>'.format(pv=_per_n)
        )
        h.append('<div><label>التاريخ والوقت</label><div style="display:flex;gap:4px">'
                  '<input type="datetime-local" name="start_datetime" id="f_dt" value="{}" style="flex:1">'
                  '<button type="button" class="btn-plus" title="اختيار من التقويم" onclick="openSlotPicker()">📅</button>'
                  '</div></div>'.format(dt))
        h.append('</div>')
        h.append('<div id="booking_conflict_msg" style="display:none;background:#fff3cd;color:#856404;border:1px solid #ffc107;border-radius:6px;padding:8px 12px;margin-bottom:10px;font-size:13px"></div>')
        h.append('<script>')
        h.append('(function(){')
        h.append('  var params=new URLSearchParams(window.location.search);')
        h.append('  var nowOpen=params.get("now_open");')
        h.append('  var nowStart=params.get("now_start");')
        h.append('  if(nowOpen==="1"){')
        h.append('    var nowDt=new Date();')
        h.append('    var pad=function(n){return n<10?"0"+n:n;};')
        h.append('    var nowStr=nowDt.getFullYear()+"-"+pad(nowDt.getMonth()+1)+"-"+pad(nowDt.getDate())+"T"+pad(nowDt.getHours())+":"+pad(nowDt.getMinutes());')
        h.append('    var dtEl=document.getElementById("f_dt");')
        h.append('    if(dtEl && !dtEl.value) dtEl.value=nowStr;')
        h.append('    var _openTs=Date.now();')
        h.append('    var origForm=document.querySelector("form");')
        h.append('    if(origForm){')
        h.append('      origForm.addEventListener("submit",function(){')
        h.append('        var saveTs=Date.now();')
        h.append('        var diffMin=Math.round((saveTs-_openTs)/60000);')
        h.append('        var spEl=document.getElementById("f_sp");')
        h.append('        if(spEl && diffMin>0) spEl.value=diffMin;')
        h.append('      });')
        h.append('    }')
        h.append('  }')
        h.append('})();')
        h.append('</script>')
        h.append('</div>')

        # Clinical fields: receptionist only sees المدفوع and سمات
        _is_receptionist = self._role() == 'receptionist'
        if not _is_receptionist:
          h.append(
            '<div class="sec-box" id="visualEntryBox" style="border:1.5px solid #1a6b3c">'
            '<div class="sec-box-title">🦷 إدخال بصري (بدل الكتابة) '
            '<button type="button" onclick="VE_toggleNumbering()" id="ve_numtoggle" '
            'style="font-size:11px;border:1px solid #1a6b3c;background:#fff;color:#1a6b3c;'
            'border-radius:12px;padding:2px 10px;cursor:pointer;margin-right:10px">أرقام مؤقتة</button>'
            '</div>'
            '<div style="font-size:12px;color:#666;margin-bottom:8px">'
            'انقر سناً من المخطط لتحديده، ثم انقر نوع المعالجة وتفاصيلها — تُملأ الحقول أدناه تلقائياً '
            '(الحقول الرقمية والنصية الحرة كالتكلفة والملاحظات وطول القناة تبقى بالكتابة).</div>'
            '<div id="ve_minichart" style="overflow-x:auto;padding:4px 0"></div>'
            '<div id="ve_bigtooth" style="text-align:center;padding:6px 0;position:relative"></div>'
            '<div id="ve_toothpanel" style="margin-top:8px"></div>'
            '<div id="ve_labsection" style="margin-top:12px;border-top:1px dashed #c9d9d8;padding-top:10px;display:none">'
            '<div style="font-weight:bold;color:#1a6b3c;font-size:13px;margin-bottom:6px">🧪 سجل المخبر الخاص بالمريض</div>'
            '<div id="ve_lablist" style="display:flex;flex-direction:column;gap:4px;max-height:160px;overflow-y:auto"></div>'
            '<div style="display:flex;gap:6px;flex-wrap:wrap;align-items:flex-end;margin-top:8px;'
            'background:#f8fcfa;border:1px solid #c3e6cb;border-radius:8px;padding:8px">'
            '<div><label style="font-size:11px;color:#555">المخبر</label>'
            '<select id="ve_lab_account" style="width:140px" onchange="VE_labLoadAccount();VE_labAutoPrice()">' + ''.join('<option value="%s" %s>%s</option>' % (r['id'], 'selected' if i==0 else '', _html.escape(r['name'])) for i,r in enumerate(conn.execute("SELECT id,name FROM lab_accounts ORDER BY COALESCE(sort_order,0), name").fetchall())) + '</select></div>'
            '<div><label style="font-size:11px;color:#555">مرحلة المعالجة</label>'
            '<select id="ve_lab_stage" style="width:110px" onchange="VE_setField(\'[name=\\\'prosthetic_stage\\\']\',this.value)"></select></div>'
            '<div><label style="font-size:11px;color:#555">نوع التعويض</label>'
            '<input id="ve_lab_worktype" list="dl_wt_ve" placeholder="مثلاً: تاج زيركون" style="width:150px" oninput="VE_labAutoPrice()" onchange="VE_labAutoPrice()"></div>'
            '<div><label style="font-size:11px;color:#555">عدد القطع</label>'
            '<input id="ve_lab_pieces" type="number" min="1" value="1" style="width:70px" oninput="VE_labAutoPrice()"></div>'
            '<div><label style="font-size:11px;color:#555">السعر ($)</label>'
            '<input id="ve_lab_price" type="number" step="0.01" style="width:90px"></div>'
            '<label style="font-size:11px;display:flex;align-items:center;gap:3px"><input id="ve_lab_sms" type="checkbox" style="width:auto"> SMS للمخبر</label>'
            '<button type="button" onclick="VE_addLabQuick()" class="btn btn-green btn-sm">➕ إضافة لسجل المخبر</button>'
            '</div>'
            '</div>'
            '<datalist id="dl_wt_ve">' + lab_worknames_dl + '</datalist>'
            '<datalist id="dl_labname_ve">' + lab_names_dl + '</datalist>'
            '</div>'
          )
          h.append(
            '<div style="text-align:center;margin:10px 0">'
            '<button type="button" onclick="toggleLegacyDetails()" id="legacyDetailsToggle" '
            'style="font-size:12px;border:1px solid #ccc;background:#fafafa;color:#555;'
            'border-radius:14px;padding:5px 14px;cursor:pointer">{}</button>'
            '</div>'.format('⚙ إخفاء الحقول التفصيلية' if tt else '⚙ إظهار الحقول التفصيلية (اختياري)')
          )
          h.append('<div id="legacyDetailsBox" style="display:{}">'.format('' if tt else 'none'))
          h.append('<div class="sec-box sec-2"><div class="sec-box-title">🦷 تفاصيل المعالجة</div>')
          # Tooth + count + treatment
          h.append('<div class="form-row three">')
          h.append(
            '<div><label>رقم السن</label>'
            '<div id="tooth_tags" style="display:flex;flex-wrap:wrap;gap:4px;padding:4px 6px;'
            'border:1px solid #ccc;border-radius:6px;min-height:38px;align-items:center;background:white">'
            + ''.join(
                '<span class="ttag" data-n="{n}" style="background:#1a6b3c;color:white;'
                'border-radius:4px;padding:2px 8px;font-size:13px;cursor:pointer;margin:2px">{n} x</span>'.format(n=t.strip())
                for t in fv('tooth_number').split(',') if t.strip()
            ) +
            '<input type="number" id="tooth_input" min="1" max="85" placeholder="رقم (دائم 11-48 أو مؤقت 51-85)..."'
            ' style="border:none;outline:none;width:110px;font-size:14px">'
            '</div>'
            '<input type="hidden" name="tooth_number" id="f_tooth" value="' + fv('tooth_number') + '">'
            '</div>'
          )
          h.append('<div><label>عدد الأسنان</label><input id="f_tcn" name="teeth_count" type="number" value="{}" oninput="calcTotals()"></div>'.format(teeth_c))
          h.append('<div><label>نوع المعالجة</label><select name="treatment_type" id="f_tt" onchange="applyTT(this.value)"><option value="">—</option>{}</select></div>'.format(tt_opts))
          h.append('</div>')

        if not _is_receptionist:
          # Endo section
          h.append('<div id="sec_endo" style="display:none">')
          h.append(dl('dl_et', endo_types))
          h.append(dl('dl_es', endo_stages))
          h.append('<div class="form-row three">')
          h.append('<div><label>نوع المعالجة اللبية</label><input name="endo_type" list="dl_et" value="{}"></div>'.format(fv('endo_type')))
          h.append('<div><label>مرحلة المعالجة اللبية</label><input name="endo_stage" list="dl_es" value="{}"></div>'.format(fv('endo_stage')))
          h.append('<div><label>عدد الأقنية</label><input name="canal_count" type="number" value="{}"></div>'.format(fv('canal_count')))
          h.append('</div>')
  
          # Canal multi-choice + detail table
          all_canals = ['B','P/L','D','MB','ML','DB','DL','MB2','DB2','MM','P/L2']
          try:
              canal_details = json.loads(fv('canal_details') or '{}')
          except Exception:
              canal_details = {}
          # canals_present is comma-separated e.g. "B,MB,ML"
          chosen_canals = [c.strip() for c in (fv('canals_present') or '').split(',') if c.strip()]
  
          # Canal checkboxes
          h.append('<div style="margin:10px 0 6px 0"><label>الأقنية</label>')
          h.append('<div id="canal_checks" style="display:flex;flex-wrap:wrap;gap:8px;padding:8px;background:#f8fcfa;border-radius:6px;border:1px solid #c3e6cb">')
          for c in all_canals:
              chk = 'checked' if c in chosen_canals else ''
              h.append(f'<label style="display:flex;align-items:center;gap:4px;cursor:pointer;font-size:13px">'
                       f'<input type="checkbox" name="canals_present_cb" value="{c}" {chk} onchange="updateCanals()">'
                       f'<span>{c}</span></label>')
          h.append('</div>')
          h.append('<input type="hidden" name="canals_present" id="canals_present_hidden" value="{}">'.format(fv('canals_present') or ''))
          h.append('</div>')
  
          # Canal detail table — shown/hidden per checkbox
          # Get suggestions for fields from existing sessions
          ref_sug = list({r['canal_ref'] for r in (conn.execute("SELECT DISTINCT canal_details FROM sessions WHERE canal_details IS NOT NULL").fetchall() or []) if False}) or ['النقطة الموافقة']
          # Build per-canal field rows
          h.append('<div id="canal_table_wrap" style="overflow-x:auto;margin-bottom:8px">')
          h.append('<table id="canal_table" style="width:100%%;border-collapse:collapse;font-size:12px;display:none">')
          h.append('<tr style="background:#1a6b3c;color:white">'
                   '<th style="padding:6px 8px">القناة</th>'
                   '<th style="padding:6px 8px">طول القناة (mm)</th>'
                   '<th style="padding:6px 8px">النقطة المرجعية</th>'
                   '<th style="padding:6px 8px">حالة القناة</th>'
                   '<th style="padding:6px 8px">قياس التحضير</th>'
                   '<th style="padding:6px 8px">قمعية القناة</th>'
                   '<th style="padding:6px 8px">ملاحظات</th>'
                   '</tr>')
          canal_refs   = _cl('canal_refs',  ['النقطة الموافقة','حافة القاطع','حافة الضاحك'])
          canal_states = _cl('canal_states', ['سليم','مفتوح','علاج أولي','معاد علاجه','كسر آلة','تكلس','انحناء'])
          canal_preps  = _cl('canal_preps', ['15','20','25','30','35','40','45','50','55','60','70','80'])
          canal_tapers = _cl('canal_tapers', ['.02','.03','.04','.05','.06','.07','.08'])
          for c in all_canals:
              cd = canal_details.get(c, {})
              vis = '' if c in chosen_canals else 'display:none'
              state_opts = ''.join(f'<option {"selected" if cd.get("state")==s else ""}>{s}</option>' for s in canal_states)
              prep_opts  = ''.join(f'<option {"selected" if cd.get("prep")==p else ""}>{p}</option>' for p in canal_preps)
              cid = c.replace('/','_')
              h.append(f'<tr class="canal_row" data-canal="{c}" style="{vis}">'
                       f'<td style="padding:4px 8px;font-weight:bold;color:#1a6b3c;white-space:nowrap">{c}</td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_len" type="number" step="0.1" min="0" max="30" value="{cd.get("len","")}" style="width:70px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_ref" list="dl_canal_ref" value="{cd.get("ref","النقطة الموافقة")}" style="width:110px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_state" list="dl_canal_state" value="{cd.get("state","")}" style="width:100px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_prep" list="dl_canal_prep" value="{cd.get("prep","")}" style="width:70px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_taper" list="dl_canal_taper" value="{cd.get("taper","")}" style="width:60px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'<td style="padding:4px 6px"><input name="cd_{cid}_note" value="{cd.get("note","")}" style="width:120px;padding:4px;border:1px solid #ccc;border-radius:4px;font-size:12px"></td>'
                       f'</tr>')
          h.append('</table></div>')
          h.append('<datalist id="dl_canal_ref">' + ''.join(f'<option>{r}</option>' for r in canal_refs) + '</datalist>')
          h.append('<datalist id="dl_canal_state">' + ''.join(f'<option>{s}</option>' for s in canal_states) + '</datalist>')
          h.append('<datalist id="dl_canal_prep">' + ''.join(f'<option>{p}</option>' for p in canal_preps) + '</datalist>')
          h.append('<datalist id="dl_canal_taper">' + ''.join(f'<option>{t}</option>' for t in canal_tapers) + '</datalist>')
          h.append('<input type="hidden" name="canal_details" id="canal_details_hidden" value="">')
          h.append('</div>')  # end sec_endo
  
          # Resto section
          h.append('<div id="sec_resto" style="display:none">')
          h.append(dl('dl_rt', resto_types))
          h.append(dl('dl_rc', resto_cats))
          h.append('<div class="form-row">')
          h.append('<div style="flex:1"><label>نوع الترميم</label><input name="resto_type" list="dl_rt" value="{}"></div>'.format(fv('resto_type')))
          h.append('<div style="flex:1"><label>صنف الترميم</label><input name="resto_category" list="dl_rc" value="{}"></div>'.format(fv('resto_category')))
          h.append('</div>')
          h.append('</div>')  # end sec_resto
  
          # Crown section
          h.append('<div id="sec_crown" style="display:none">')
          h.append(dl('dl_ps', pros_stages))
          h.append('<div class="form-row">')
          h.append('<div style="flex:1"><label>مرحلة التعويض</label><input name="prosthetic_stage" list="dl_ps" value="{}"></div>'.format(fv('prosthetic_stage')))
          h.append('<div style="flex:2"><label>التعويض</label>')
          h.append('<div style="position:relative;display:flex;gap:4px">')
          h.append('<input type="text" id="lab_s" autocomplete="off" placeholder="ابحث في أعمال المخبر..." value="{}" style="flex:1" oninput="filterLab(this.value)" onfocus="filterLab(this.value)">'.format(pros_safe))
          h.append('<input type="hidden" name="prosthetic_work" id="f_pw" value="{}">'.format(pros_safe))
          h.append('<button type="button" class="btn-plus" onclick="openNewLab()">+</button>')
          h.append('<div id="lab_dd" style="position:absolute;top:100%;right:0;left:0;background:white;border:1px solid #ccc;border-radius:6px;z-index:999;max-height:200px;overflow-y:auto;display:none;box-shadow:0 4px 12px rgba(0,0,0,.15)"></div>')
          h.append('</div>')   # flex wrapper
          h.append('</div>')   # التعويض div
          h.append('</div>')   # form-row
          h.append('</div>')   # end sec_crown
  
          # Color
          h.append('<div id="sec_color" style="display:none">')
          h.append('<div class="form-row"><div><label>اللون</label><input name="color" value="{}"></div></div>'.format(fv('color')))
          h.append('</div>')
          h.append('</div>')  # close sec-box sec-2
          h.append('</div>')  # close legacyDetailsBox

        # Doctor + duration (non-receptionist only)
        if not _is_receptionist:
          current_status = fv('session_status') or None
          h.append('<div class="sec-box sec-3"><div class="sec-box-title">👨‍⚕️ الطبيب والدفع</div>')
          h.append('<div class="form-row three">')
          h.append('<div style="flex:2"><label>الطبيب المعالج '
                   + ('<a href="/doctors" class="btn btn-gray btn-sm" style="font-size:10px;padding:2px 6px" target="_blank">⚙ إدارة</a>' if self._role()=='admin' else '')
                   + '</label><div style="display:flex;gap:4px">')
          h.append('<select name="referring_doctor" id="f_doc" style="flex:1">{}</select>'.format(doc_opts))
          h.append('<input type="text" id="f_docnew" placeholder="طبيب جديد..." style="flex:1;display:none">')
          h.append('<button type="button" class="btn-plus" onclick="toggleNewDoc()">+</button>')
          h.append('</div></div>')
          _dr_count = int(s.get('doctor_reminder_sms_count') or 0)
          _pr_count = int(s.get('reminder_sms_count') or 0)
          h.append('<div style="grid-column:1/-1;display:flex;gap:14px;flex-wrap:wrap;margin:4px 0 8px">'
                   '<label style="display:flex;align-items:center;gap:5px;font-size:12px"><input type="checkbox" name="send_doctor_appointment_sms" value="1" style="width:auto"> 📱 إرسال الموعد للطبيب ' + (('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;padding:2px 6px">👨‍⚕️✅×'+str(_dr_count)+'</span>') if _dr_count else '') + '</label>'
                   '<label style="display:flex;align-items:center;gap:5px;font-size:12px"><input type="checkbox" name="send_patient_appointment_sms" value="1" style="width:auto"> 📱 إرسال الموعد للمريض ' + (('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;padding:2px 6px">👤✅×'+str(_pr_count)+'</span>') if _pr_count else '') + '</label>'
                   '</div>')
          h.append('<input type="hidden" name="session_duration" value="{}">'.format(fv('session_duration')))
          # Status is automatic — show read-only badge + hidden field.
          # For CANCELLED sessions, allow user to manually mark as completed.
          _auto_status_label = {'upcoming': '📅 قادم', 'completed': '✅ منجز', 'cancelled': '❌ ملغى'}.get(current_status, '📅 قادم')
          _status_color = {'upcoming': '#856404', 'completed': '#1a6b3c', 'cancelled': '#842029'}.get(current_status, '#856404')
          h.append(f'<div><label>حالة الموعد (تلقائي)</label>'
                   f'<div style="padding:8px 10px;border:1px solid #ddd;border-radius:6px;font-weight:bold;color:{_status_color}">'
                   f'{_auto_status_label}</div>'
                   f'<input type="hidden" name="session_status" id="f_status" value="{current_status or ""}">'
                   + (f'<button type="button" class="btn btn-green btn-sm" style="margin-top:4px" onclick="document.getElementById(\'f_status\').value=\'completed\';this.textContent=\'✅ تم التحديد\'">تأكيد الإنجاز</button>'
                      if current_status == 'cancelled' else '')
                   + (f'<button type="button" class="btn btn-red btn-sm" style="margin-top:4px" onclick="if(confirm(\'تسجيل هذا الموعد كملغى؟\')){{document.getElementById(\'f_status\').value=\'cancelled\';var f=document.getElementById(\'mainForm\');if(f.requestSubmit)f.requestSubmit();else f.submit();}}">إلغاء الموعد</button>'
                      if current_status == 'upcoming' else '')
                   + '</div>')
          h.append('</div>')

        # Costs row 1 — financials visible to doctor/admin only
        can_fin = self._can('view_financials')
        can_disc = self._can('edit_discount')
        if can_fin:
            h.append('<div class="form-row three">')
            h.append('<div><label>التكلفة اليدوية (ل.س)</label><input id="f_mc" name="manual_cost" type="number" value="{}" oninput="calcTotals()"></div>'.format(mc))
            h.append('<div><label>تكاليف إضافية (ل.س)</label><input id="f_ec" name="extra_costs" type="number" value="{}" oninput="calcTotals()"></div>'.format(ec))
            if can_disc:
                h.append('<div><label>حسم (ل.س)</label><input id="f_disc" name="discount" type="number" value="{}" oninput="calcTotals()"></div>'.format(fv('discount')))
            else:
                h.append('<div><label>حسم (ل.س)</label><div class="val-display">{:,}</div><input type="hidden" name="discount" value="{}"></div>'.format(_i(fv('discount')), fv('discount')))
            h.append('</div>')

        # Costs row 2 — paid always visible to receptionist/doctor/admin; total_cost and remaining only to doctor/admin
        if can_fin:
            h.append('<div class="form-row three">')
            h.append('<div><label>إجمالي التكاليف (تلقائي)</label><input id="f_tc" name="total_cost" type="number" value="{}" style="background:#f0f9f4;font-weight:bold" readonly></div>'.format(fv('total_cost')))
            _psms_badge = ('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;'
                           'padding:2px 6px;margin-left:6px" title="تم إرسال إشعار الدفع">💳✅</span>') if _psms_count else ''
            h.append(
                '<div><label>المدفوع (ل.س)</label>'
                '<input id="f_tp" name="total_paid" type="number" value="{}" oninput="calcTotals()">'
                '<label id="lbl_pay_sms" style="font-size:11px;color:#555;font-weight:normal;'
                'display:flex;align-items:center;gap:4px;margin-top:4px">'
                '<input type="checkbox" name="send_payment_sms" id="chk_pay_sms" value="1" style="width:auto">'
                '{} إرسال إشعار دفع</label>'
                '</div>'.format(tp_v, _psms_badge))
            h.append('<div><label>الباقي (تلقائي)</label><input id="f_rm" name="remaining" type="number" value="{}" style="background:#fff0f0;font-weight:bold" readonly></div>'.format(fv('remaining')))
            h.append('</div>')
        elif self._role() in ('receptionist', 'assistant'):
            _psms_badge2 = ('<span style="font-size:11px;color:#155724;background:#d4edda;border-radius:8px;'
                            'padding:2px 6px;margin-left:6px" title="تم إرسال إشعار الدفع">💳✅</span>') if _psms_count else ''
            h.append('<div class="form-row">')
            h.append(
                '<div><label>المدفوع (ل.س)</label>'
                '<input id="f_tp" name="total_paid" type="number" value="{}" oninput="calcTotals()">'
                '<label id="lbl_pay_sms" style="font-size:11px;color:#555;font-weight:normal;'
                'display:flex;align-items:center;gap:4px;margin-top:4px">'
                '<input type="checkbox" name="send_payment_sms" id="chk_pay_sms" value="1" style="width:auto">'
                '{} إرسال إشعار دفع</label>'
                '</div>'.format(tp_v, _psms_badge2))
            h.append('</div>')

        if not _is_receptionist:
            h.append('</div>')  # close sec-box sec-3

        # Notes + features
        h.append('<div class="sec-box sec-4"><div class="sec-box-title">📝 ملاحظات وسمات وصور</div>')
        h.append('<div class="form-row one"><div><label>ملاحظات</label><textarea name="description" rows="3">{}</textarea></div></div>'.format(fv('description')))
        # Fetch all existing features for suggestions
        feat_sug = conn.execute("SELECT DISTINCT features FROM sessions WHERE features IS NOT NULL AND features !='' ORDER BY features").fetchall()
        feat_dl  = ''.join(f'<option value="{r["features"]}">' for r in feat_sug)
        # Receptionist: سمات write-only (no delete/overwrite existing)
        role_now = self._role()
        if role_now == 'receptionist':
            existing_feat = fv('features')
            h.append('<div class="form-row"><div><label>سمات <small style="color:#888;font-weight:normal">(إضافة فقط)</small></label>'
                     f'<input name="features_append" list="dl_feat_sess" value="" placeholder="أضف سمة جديدة...">'
                     f'<input type="hidden" name="features" value="{existing_feat}">'
                     f'<datalist id="dl_feat_sess">{feat_dl}</datalist></div></div>')
        else:
            h.append('<div class="form-row one"><div><label>سمات <small style="color:#888;font-weight:normal">(اكتب ثم Enter لإضافة كل سمة)</small></label>'
                     '<div id="feat_tags" style="display:flex;flex-wrap:wrap;gap:4px;padding:4px 6px;'
                     'border:1px solid #ccc;border-radius:6px;align-items:center;min-height:38px">'
                     '<input type="text" id="feat_input" list="dl_feat_sess" placeholder="سمة ثم Enter..." '
                     'style="border:none;outline:none;flex:1;min-width:90px;font-size:13px;padding:4px">'
                     '</div>'
                     f'<input type="hidden" name="features" id="f_features" value="{fv("features")}">'
                     f'<datalist id="dl_feat_sess">{feat_dl}</datalist></div></div>')
        h.append('<div class="form-row"><div><label>صورة من المعرض</label>'
            '<input type="file" name="photo" accept="image/*" multiple '
            'style="border:1px solid #ccc;border-radius:6px;padding:6px;width:100%"></div>'
            '<div><label>📷 التقاط بالكاميرا مباشرة</label>'
            '<input type="file" name="photo" accept="image/*" capture="environment" '
            'style="border:1px solid #ccc;border-radius:6px;padding:6px;width:100%">'
            + (f'<br><img src="/photo/session/{sid}" style="max-width:200px;max-height:200px;border-radius:8px;object-fit:cover;margin-top:8px" onerror="this.style.display=none">' if sid else '') +
            '</div></div>')
        ph_tag_sug = conn.execute("SELECT DISTINCT photo_tag FROM sessions WHERE photo_tag IS NOT NULL AND photo_tag !='' ORDER BY photo_tag").fetchall()
        ph_tag_dl  = ''.join(f'<option value="{r["photo_tag"]}">' for r in ph_tag_sug)
        h.append('<div class="form-row"><div><label>وسم الصورة <small style="color:#888;font-weight:normal">(يظهر تحت الصورة في المعرض)</small></label>'
                 f'<input name="photo_tag" list="dl_ph_tag_sess" value="{fv("photo_tag")}" placeholder="مثال: قبل العلاج، بعد العلاج، أشعة...">'
                 f'<datalist id="dl_ph_tag_sess">{ph_tag_dl}</datalist></div></div>')
        h.append('<br>')
        h.append('</div>')  # close sec-box sec-4
        h.append('<button type="submit" class="btn btn-green">💾 حفظ الجلسة</button>')
        h.append('<a href="javascript:history.back()" class="btn btn-gray" style="margin-right:8px">إلغاء</a>')
        h.append('</form></div>')

        # ── JavaScript ──
        j = []
        j.append('<script>')
        j.append('var PTS={};'.format(pts_json))
        j.append('var LABS={};'.format(labs_json))
        j.append('var CUR_PNUM={};'.format(pnum_val))
        j.append('var CUR_PHONE={};'.format(_j.dumps(cur_phone, ensure_ascii=False)))
        j.append("document.addEventListener('DOMContentLoaded',function(){if(typeof initTagChips==='function')initTagChips('feat_tags','feat_input','f_features');});")

        # Patient picker
        j.append('''
function updatePaySmsChk(phone){
  var chk=document.getElementById('chk_pay_sms');
  var lbl=document.getElementById('lbl_pay_sms');
  if(!chk) return;
  if(phone && phone.trim()){
    chk.disabled=false;
    if(lbl) lbl.style.opacity='1';
  } else {
    chk.disabled=true;
    chk.checked=false;
    if(lbl) lbl.style.opacity='0.4';
  }
}
// Init on page load. Trust the server-resolved CUR_PHONE first (always
// correct, independent of the PTS list size/order); fall back to PTS lookup
// only if the server didn't resolve a phone (e.g. brand-new session).
(function(){
  if(CUR_PHONE){
    updatePaySmsChk(CUR_PHONE);
  } else {
    var curPnum=CUR_PNUM;
    if(curPnum){
      var pt=PTS.find(function(p){return p.pnum==curPnum;});
      if(pt) updatePaySmsChk(pt.phone||'');
      else updatePaySmsChk('');
    } else {
      updatePaySmsChk('');
    }
  }
})();

function filterPts(q){
  var dd=document.getElementById('pt_dd'); if(!dd) return;
  var ql=q.trim().toLowerCase();
  var res=PTS.filter(function(p){
    return !ql || p.n.toLowerCase().includes(ql) || String(p.pnum).startsWith(ql);
  }).slice(0,20);
  dd.innerHTML='';
  if(!res.length){dd.style.display='none';return;}
  res.forEach(function(p){
    var el=document.createElement('div');
    el.className='pt-dd-item';
    el.textContent=p.v;
    el.addEventListener('click',function(){
      document.getElementById('f_plabel').value=p.v;
      document.getElementById('f_pdbid').value=p.id;
      var s=document.getElementById('pt_s'); if(s) s.value=p.v;
      dd.style.display='none';
      CUR_PNUM=p.pnum; filterLab(''); VE_renderLabSection&&VE_renderLabSection();
      // Update payment SMS checkbox based on whether patient has a phone
      updatePaySmsChk(p.phone||'');
    });
    dd.appendChild(el);
  });
  dd.style.display='block';
}

// If the user typed/edited the patient field manually (without clicking a
// suggestion), try to resolve it against PTS on blur so the payment-SMS
// checkbox still reflects the correct phone number instead of staying
// disabled by default.
function resolveTypedPatient(q){
  var typed=(q||'').trim();
  if(!typed){
    // Field was cleared — drop any previously-selected patient reference so a
    // stale patient_db_id can't be silently submitted with the form.
    document.getElementById('f_pdbid').value='';
    document.getElementById('f_plabel').value='';
    CUR_PNUM='';
    updatePaySmsChk('');
    return;
  }
  // Try exact match on the full label first ("123 احمد علي")
  var match=PTS.find(function(p){ return p.v===typed; });
  if(!match){
    // Try matching by leading patient number ("123 ...")
    var numPart=typed.split(' ')[0];
    if(/^\\d+$/.test(numPart)){
      match=PTS.find(function(p){ return String(p.pnum)===numPart; });
    }
  }
  if(!match){
    // Try matching by name only (case-insensitive, ignoring number)
    var lower=typed.toLowerCase();
    match=PTS.find(function(p){ return p.n.toLowerCase()===lower; });
  }
  if(match){
    document.getElementById('f_pdbid').value=match.id;
    document.getElementById('f_plabel').value=match.v;
    CUR_PNUM=match.pnum;
    updatePaySmsChk(match.phone||'');
  } else {
    // Typed text doesn't match any known patient (genuinely new/unlisted, or
    // the user is mid-edit of a previous selection) — clear the stale
    // reference rather than silently keeping the old patient_db_id.
    document.getElementById('f_pdbid').value='';
    document.getElementById('f_plabel').value=typed;
    CUR_PNUM='';
    updatePaySmsChk('');
  }
  VE_renderLabSection&&VE_renderLabSection();
}
''')

        # Lab picker
        j.append('''
function filterLab(q){
  var dd=document.getElementById('lab_dd'); if(!dd) return;
  var ql=q.trim().toLowerCase();
  var fl=LABS.filter(function(l){return !CUR_PNUM||l.pnum==CUR_PNUM;});
  if(!fl.length) fl=LABS;
  var res=fl.filter(function(l){
    var txt=l.work+(l.tooth?' سن'+l.tooth:'')+(l.date?' ('+l.date+')':'')+(l.plabel?' — '+l.plabel:'');
    return !ql||txt.toLowerCase().includes(ql);
  }).slice(0,20);
  dd.innerHTML='';
  if(!res.length){dd.style.display='none';return;}
  res.forEach(function(l){
    var txt=l.work+(l.tooth?' سن'+l.tooth:'')+(l.date?' ('+l.date+')':'')+(l.plabel?' — '+l.plabel:'');
    var el=document.createElement('div');
    el.textContent=txt;
    el.style.cssText='padding:8px 10px;cursor:pointer;font-size:13px;border-bottom:1px solid #f0f4f0';
    el.addEventListener('mouseenter',function(){this.style.background='#e8f5ee';});
    el.addEventListener('mouseleave',function(){this.style.background='';});
    el.addEventListener('click',function(){
      var ls=document.getElementById('lab_s'); if(ls) ls.value=txt;
      document.getElementById('f_pw').value=txt;
      dd.style.display='none';
    });
    dd.appendChild(el);
  });
  dd.style.display='block';
}
''')

        # Close dropdowns on outside click
        j.append('''
document.addEventListener('click',function(e){
  var dd=document.getElementById('pt_dd');
  if(dd && e.target.id!=='pt_s' && !dd.contains(e.target)) dd.style.display='none';
  var ld=document.getElementById('lab_dd');
  if(ld && e.target.id!=='lab_s' && !ld.contains(e.target)) ld.style.display='none';
});
var pts=document.getElementById('pt_s');
if(pts) pts.addEventListener('change',function(){document.getElementById('f_plabel').value=this.value;});
var lbs=document.getElementById('lab_s');
if(lbs) lbs.addEventListener('input',function(){document.getElementById('f_pw').value=this.value;});
''')

        # Treatment type visibility
        j.append('''
function toggleLegacyDetails(){
  var box=document.getElementById('legacyDetailsBox');
  var btn=document.getElementById('legacyDetailsToggle');
  if(!box)return;
  var showing=box.style.display!=='none';
  box.style.display=showing?'none':'';
  if(btn) btn.textContent=showing?'⚙ إظهار الحقول التفصيلية (اختياري)':'⚙ إخفاء الحقول التفصيلية';
}
function applyTT(v){
  ['sec_endo','sec_resto','sec_crown','sec_color'].forEach(function(id){
    document.getElementById(id).style.display='none';
  });
  if(v==='لبية') document.getElementById('sec_endo').style.display='';
  else if(v==='ترميمي'){document.getElementById('sec_resto').style.display='';document.getElementById('sec_color').style.display='';}
  else if(v==='تيجان'){document.getElementById('sec_crown').style.display='';document.getElementById('sec_color').style.display='';filterLab('');}
  else if(v==='متحركة') document.getElementById('sec_color').style.display='';
}
''')

        # Totals
        j.append('''
function calcTotals(){
  var mc=parseFloat(document.getElementById('f_mc').value)||0;
  var ec=parseFloat(document.getElementById('f_ec').value)||0;
  var n=parseFloat(document.getElementById('f_tcn').value)||1;
  var disc=parseFloat(document.getElementById('f_disc').value)||0;
  var tp=parseFloat(document.getElementById('f_tp').value)||0;
  var tc=mc*n+ec;
  document.getElementById('f_tc').value=tc||'';
  document.getElementById('f_rm').value=tc-disc-tp;
}
''')

        # Doctor toggle
        j.append('''
function toggleNewDoc(){
  var i=document.getElementById('f_docnew'),s=document.getElementById('f_doc');
  if(i.style.display==='none'){
    i.style.display=''; i.focus();
    i.oninput=function(){s.innerHTML='<option value="'+this.value+'" selected>'+this.value+'</option>';};
  } else i.style.display='none';
}
''')

        # Popups
        j.append('''
function openNewPatient(){
  var w=window.open('/patients/new?popup=1','np','width=520,height=620');
  window.addEventListener('message',function h(e){
    if(e.data&&e.data.type==='patient_saved'){
      PTS.unshift(e.data.pt);
      document.getElementById('f_plabel').value=e.data.pt.v;
      document.getElementById('f_pdbid').value=e.data.pt.id;
      var s=document.getElementById('pt_s'); if(s) s.value=e.data.pt.v;
      CUR_PNUM=e.data.pt.pnum;
      VE_renderLabSection&&VE_renderLabSection();
      w.close(); window.removeEventListener('message',h);
    }
  });
}
function openNewLab(){
  var tooth=document.getElementById('f_tooth').value||'';
  var url='/lab/new?popup=1&pnum='+encodeURIComponent(CUR_PNUM||'')+'&tooth='+encodeURIComponent(tooth);
  var w=window.open(url,'nl','width=520,height=520');
  window.addEventListener('message',function h(e){
    if(e.data&&e.data.type==='lab_saved'){
      LABS.unshift(e.data.lab);
      var txt=e.data.lab.txt||e.data.lab.work+(e.data.lab.tooth?' سن'+e.data.lab.tooth:'');
      var ls=document.getElementById('lab_s'); if(ls) ls.value=txt;
      document.getElementById('f_pw').value=txt;
      filterLab('');
      VE_renderLabSection&&VE_renderLabSection();
      w.close(); window.removeEventListener('message',h);
    }
  });
}
''')

        j.append("applyTT('{}');calcTotals();filterLab('');".format(tt))
        j.append('''
// ── Canal checkboxes ──
function updateCanals(){
  var cbs=document.querySelectorAll('input[name="canals_present_cb"]');
  var chosen=[];
  cbs.forEach(function(cb){
    var canal=cb.value;
    var row=document.querySelector('.canal_row[data-canal="'+canal+'"]');
    if(cb.checked){chosen.push(canal);if(row)row.style.display='';}
    else{if(row)row.style.display='none';}
  });
  var hid=document.getElementById('canals_present_hidden');
  if(hid) hid.value=chosen.join(',');
  var tbl=document.getElementById('canal_table');
  if(tbl) tbl.style.display=chosen.length?'':'none';
}
// Serialize canal details to JSON before submit
(document.getElementById('mainForm')||document.querySelector('form[action]')).addEventListener('submit',function(){
  var CANALS=['B','P/L','D','MB','ML','DB','DL','MB2','DB2','MM','P/L2'];
  var out={};
  CANALS.forEach(function(c){
    var cid=c.replace('/','_');
    var len=document.querySelector('[name="cd_'+cid+'_len"]');
    var ref=document.querySelector('[name="cd_'+cid+'_ref"]');
    var st=document.querySelector('[name="cd_'+cid+'_state"]');
    var prep=document.querySelector('[name="cd_'+cid+'_prep"]');
    var taper=document.querySelector('[name="cd_'+cid+'_taper"]');
    var note=document.querySelector('[name="cd_'+cid+'_note"]');
    if(len||ref||st||prep||taper||note){
      out[c]={
        len:(len&&len.value)||'',ref:(ref&&ref.value)||'',
        state:(st&&st.value)||'',prep:(prep&&prep.value)||'',
        taper:(taper&&taper.value)||'',
        note:(note&&note.value)||''
      };
    }
  });
  var hid=document.getElementById('canal_details_hidden');
  if(hid) hid.value=JSON.stringify(out);
});
// Init canal table on load
updateCanals();
''')
        j.append('''
(function(){
  var wrap=document.getElementById("tooth_tags");
  var inp=document.getElementById("tooth_input");
  var hid=document.getElementById("f_tooth");
  var tcn=document.getElementById("f_tcn");
  if(!wrap||!inp)return;
  function teeth(){return Array.from(wrap.querySelectorAll(".ttag")).map(function(t){return t.dataset.n;});}
  function sync(){hid.value=teeth().join(",");if(tcn)tcn.value=teeth().length||1;if(typeof calcTotals==="function")calcTotals();if(typeof VE_refresh==="function")VE_refresh();}
  function isValidTooth(n){
    n=parseInt(n);
    if(!n)return false;
    if(n>=1&&n<=48)return true; // permanent teeth
    // primary (deciduous) teeth: 51-55, 61-65, 71-75, 81-85
    var quad=Math.floor(n/10), unit=n%10;
    if([5,6,7,8].indexOf(quad)!==-1 && unit>=1 && unit<=5)return true;
    return false;
  }
  function addTooth(n){
    n=parseInt(n);if(!isValidTooth(n))return;
    if(teeth().indexOf(String(n))!==-1)return;
    var tag=document.createElement("span");
    tag.className="ttag";tag.dataset.n=n;tag.textContent=n+" x";
    tag.style.cssText="background:#1a6b3c;color:white;border-radius:4px;padding:2px 8px;font-size:13px;cursor:pointer;margin:2px";
    tag.addEventListener("click",function(){this.remove();sync();});
    wrap.insertBefore(tag,inp);inp.value="";sync();
  }
  inp.addEventListener("keydown",function(e){if(e.key==="Enter"){e.preventDefault();addTooth(this.value);}});
  inp.addEventListener("blur",function(){if(this.value.trim())addTooth(this.value);});
  wrap.querySelectorAll(".ttag").forEach(function(tag){tag.addEventListener("click",function(){this.remove();sync();VE_refresh&&VE_refresh();});});
  window.addTooth = function(n){ addTooth(n); VE_refresh&&VE_refresh(); };
  window.veTeethList = teeth;
})();
// Clinic conflict checker — disables save button on conflict
(function(){
  var dtEl=document.getElementById('f_dt');
  var cnEl=document.getElementById('f_cn');
  var spEl=document.getElementById('f_sp');
  var msgEl=document.getElementById('booking_conflict_msg');
  if(!dtEl||!cnEl||!msgEl) return;
  var saveBtn=document.querySelector('#mainForm button[type=submit]');
  function setConflict(hasConflict, msg){
    if(hasConflict){
      msgEl.style.display='';
      msgEl.innerHTML='⚠️ '+msg+'<br><small>عدّل الوقت أو العيادة للمتابعة</small>';
      if(saveBtn){ saveBtn.disabled=true; saveBtn.style.opacity='0.4'; }
    } else {
      msgEl.style.display='none'; msgEl.textContent='';
      if(saveBtn){ saveBtn.disabled=false; saveBtn.style.opacity=''; }
    }
  }
  function checkConflict(){
    var dt=dtEl.value; var cn=cnEl.value; var sp=parseInt(spEl?spEl.value:30)||30;
    var sid=document.querySelector('input[name=id]')?document.querySelector('input[name=id]').value:'';
    if(!dt||!cn) return;
    fetch('/api/check_clinic_conflict?dt='+encodeURIComponent(dt)+'&clinic='+cn+'&period='+sp+'&sid='+sid)
      .then(r=>r.json()).then(d=>{
        setConflict(!!d.conflict, d.conflict ? 'تعارض في العيادة '+cn+': '+d.conflict : '');
      }).catch(()=>{});
  }
  dtEl.addEventListener('change',checkConflict);
  if(cnEl) cnEl.addEventListener('change',checkConflict);
  if(spEl) spEl.addEventListener('change',checkConflict);

  // Auto-fill next free slot for NEW sessions only (no id field or id is empty)
  document.addEventListener('DOMContentLoaded', function(){
    var sidEl=document.querySelector('input[name=id]');
    var isNew=(!sidEl||!sidEl.value);
    var dtEl2=document.getElementById('f_dt');
    if(isNew && dtEl2 && !dtEl2.value){
      var cnEl2=document.getElementById('f_cn');
      var spEl2=document.getElementById('f_sp');
      var cn2=cnEl2?cnEl2.value:1; var sp2=spEl2?spEl2.value:30;
      fetch('/api/next_free_slot?clinic='+cn2+'&period='+sp2)
        .then(function(r){return r.json();})
        .then(function(d){
          if(d.slot && !document.getElementById('f_dt').value){
            document.getElementById('f_dt').value=d.slot;
            checkConflict();
          }
        }).catch(function(){});
    }
  });
})();

// Same-patient time conflict checker — lets the user keep either session
(function(){
  var dtEl=document.getElementById('f_dt');
  var spEl=document.getElementById('f_sp');
  var msgEl=document.getElementById('booking_conflict_msg');
  if(!dtEl||!msgEl) return;
  var lastConflict=null;
  function checkPatientConflict(){
    var dt=dtEl.value; var sp=parseInt(spEl?spEl.value:30)||30;
    var sid=document.querySelector('input[name=id]')?document.querySelector('input[name=id]').value:'';
    var pnum=(typeof CUR_PNUM!=='undefined'&&CUR_PNUM)?CUR_PNUM:'';
    if(!dt||!pnum) return;
    fetch('/api/check_patient_conflict?dt='+encodeURIComponent(dt)+'&pnum='+pnum+'&period='+sp+'&sid='+sid)
      .then(r=>r.json()).then(d=>{
        lastConflict=d.conflict;
        var box=document.getElementById('patient_conflict_box');
        if(d.conflict){
          if(!box){
            box=document.createElement('div');
            box.id='patient_conflict_box';
            box.style.cssText='background:#fdecea;color:#c0392b;border:1px solid #e74c3c;border-radius:6px;padding:10px 12px;margin-bottom:10px;font-size:13px';
            msgEl.parentNode.insertBefore(box,msgEl);
          }
          box.innerHTML='⚠️ هذا المريض لديه جلسة أخرى متعارضة بالوقت: '+d.conflict.start_datetime+' ('+(d.conflict.treatment_type||'')+')'+
            '<div style="margin-top:6px;display:flex;gap:6px;flex-wrap:wrap">'+
            '<button type="button" class="btn btn-gray btn-sm" onclick="document.getElementById(\\'patient_conflict_box\\').remove()">الاحتفاظ بالجلستين</button>'+
            '<button type="button" class="btn btn-red btn-sm" onclick="resolvePatientConflictDeleteOld('+d.conflict.id+')">حذف الجلسة القديمة والاحتفاظ بالجديدة</button>'+
            '</div>';
        } else if(box){ box.remove(); }
      }).catch(()=>{});
  }
  window.resolvePatientConflictDeleteOld=function(oldId){
    if(!confirm('سيتم حذف الجلسة القديمة نهائياً. متابعة؟')) return;
    fetch('/api/delete_session',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({id:oldId})})
      .then(r=>r.json()).then(function(d){
        var box=document.getElementById('patient_conflict_box');
        if(box) box.remove();
      });
  };
  dtEl.addEventListener('change',checkPatientConflict);
  if(spEl) spEl.addEventListener('change',checkPatientConflict);
  document.addEventListener('gs:patientSelected',checkPatientConflict);
})();

// Popups: view patient card / clone previous session / pick time slot
window.viewCurrentPatient=function(){
  var id=document.getElementById('f_pdbid').value;
  if(!id){ alert('اختر مريضاً أولاً'); return; }
  openSidePanel('/patients/'+id+'?embed=1','بطاقة المريض');
};
window.openClonePicker=function(){
  var pnum=(typeof CUR_PNUM!=='undefined')?CUR_PNUM:'';
  if(!pnum){ alert('اختر مريضاً أولاً'); return; }
  var sid=document.querySelector('input[name=id]')?document.querySelector('input[name=id]').value:'';
  openSidePanel('/sessions/picker?patient='+pnum+'&exclude='+sid,'استنساخ جلسة سابقة');
};
window.openSlotPicker=function(){
  var cn=document.getElementById('f_cn')?document.getElementById('f_cn').value:1;
  var dtEl=document.getElementById('f_dt');
  var dpart=(dtEl&&dtEl.value)?dtEl.value.split('T')[0]:new Date().toISOString().split('T')[0];
  var sid=document.querySelector('input[name=id]')?document.querySelector('input[name=id]').value:'';
  openSidePanel('/calendar/slotpicker?clinic='+cn+'&date='+dpart+'&sid='+sid,'اختيار الموعد');
};
window.addEventListener('message',function(ev){
  if(ev.data && ev.data.gsSlotPicked){
    var dtEl=document.getElementById('f_dt');
    if(dtEl){ dtEl.value=ev.data.gsSlotPicked; dtEl.dispatchEvent(new Event('change')); }
    closeSidePanel();
  }
  if(ev.data && ev.data.gsCloneSession){
    var src=ev.data.gsCloneSession;
    // Copy every field present in the form EXCEPT identity/time fields.
    // canal_details / canals_present are handled separately below because they
    // drive checkboxes + a per-canal input table that must be populated
    // individually (the submit handler rebuilds the canal_details hidden
    // field from those per-canal inputs, so just copying the raw hidden
    // value here would get silently overwritten/wiped on save).
    var skip={id:1,start_datetime:1,row_hash:1,import_hash:1,created_by:1,created_at:1,
              last_edited_by:1,last_edited_at:1,patient_label:1,patient_number:1,payment_sms_sent:1,
              canal_details:1,canals_present:1};
    Object.keys(src).forEach(function(k){
      if(skip[k]) return;
      var els=document.getElementsByName(k);
      if(els && els.length){
        var el=els[0];
        if(el.tagName==='SELECT'||el.tagName==='INPUT'||el.tagName==='TEXTAREA'){
          el.value=(src[k]===null||src[k]===undefined)?'':src[k];
          el.dispatchEvent(new Event('change'));
        }
      }
    });
    // Restore canal checkboxes + per-canal length/ref/state/prep/note inputs
    (function(){
      var chosen=(src.canals_present||'').split(',').map(function(s){return s.trim();}).filter(Boolean);
      var cd={};
      try{ cd = src.canal_details ? JSON.parse(src.canal_details) : {}; }catch(e){ cd={}; }
      document.querySelectorAll('input[name="canals_present_cb"]').forEach(function(cb){
        cb.checked = chosen.indexOf(cb.value) !== -1;
      });
      Object.keys(cd).forEach(function(c){
        var cid=c.replace('/','_');
        var d=cd[c]||{};
        ['len','ref','state','prep','note'].forEach(function(f){
          var el=document.querySelector('[name="cd_'+cid+'_'+f+'"]');
          if(el && d[f]!==undefined && d[f]!==null) el.value=d[f];
        });
      });
      if(typeof updateCanals==='function') updateCanals();
    })();
    // Tooth tags need special handling since they're rendered as chips, not a plain input
    if(src.tooth_number && document.getElementById('f_tooth')){
      document.getElementById('f_tooth').value=src.tooth_number;
      var wrap=document.getElementById('tooth_tags');
      if(wrap){
        wrap.querySelectorAll('.ttag').forEach(function(t){t.remove();});
        var inp=document.getElementById('tooth_input');
        String(src.tooth_number).split(',').forEach(function(n){
          n=n.trim(); if(!n) return;
          var tag=document.createElement('span');
          tag.className='ttag'; tag.dataset.n=n; tag.textContent=n+' x';
          tag.style.cssText='background:#1a6b3c;color:white;border-radius:4px;padding:2px 8px;font-size:13px;cursor:pointer;margin:2px';
          tag.addEventListener('click',function(){this.remove();});
          if(inp) wrap.insertBefore(tag,inp); else wrap.appendChild(tag);
        });
      }
    }
    if(typeof calcTotals==='function') calcTotals();
    closeSidePanel();
    alert('تم نسخ بيانات الجلسة. الوقت الحالي للجلسة الجديدة لم يتغيّر.');
  }
});
''')
        j.append('''
// ── قائمة حلقية عامة (نفس أداة بطاقة المريض) ──
function DentalRingMenu(x, y, items, onSelect){
  var old = document.getElementById('__ringmenu_overlay');
  if(old) old.remove();
  var overlay = document.createElement('div');
  overlay.id = '__ringmenu_overlay';
  overlay.style.cssText = 'position:fixed;inset:0;z-index:500;background:rgba(0,0,0,.06)';
  document.body.appendChild(overlay);
  function close(){ overlay.remove(); }
  overlay.addEventListener('click', function(e){ if(e.target===overlay) close(); });
  var n = items.length || 1;
  var R = Math.min(120, 50 + n*8);
  var vw = window.innerWidth, vh = window.innerHeight;
  var cx = Math.max(R+42, Math.min(x, vw-R-42));
  var cy = Math.max(R+42, Math.min(y, vh-R-42));
  items.forEach(function(it, i){
    var ang = (i/n) * Math.PI*2 - Math.PI/2;
    var bx = cx + R*Math.cos(ang), by = cy + R*Math.sin(ang);
    var btn = document.createElement('div');
    btn.textContent = it.label;
    btn.style.cssText = 'position:fixed;left:'+bx+'px;top:'+by+'px;transform:translate(-50%,-50%);'
      +'width:60px;height:60px;border-radius:50%;display:flex;align-items:center;justify-content:center;'
      +'text-align:center;font-size:10.5px;line-height:1.15;padding:3px;box-sizing:border-box;cursor:pointer;'
      +'background:'+(it.color||'#fff')+';color:'+(it.textColor||'#222')+';'
      +'border:2px solid '+(it.stroke||'#ddd')+';box-shadow:0 3px 10px rgba(0,0,0,.28);user-select:none';
    btn.addEventListener('click', function(ev){ ev.stopPropagation(); close(); onSelect(it.value, it); });
    overlay.appendChild(btn);
  });
  var closeBtn = document.createElement('div');
  closeBtn.textContent = '✕';
  closeBtn.style.cssText = 'position:fixed;left:'+cx+'px;top:'+cy+'px;transform:translate(-50%,-50%);'
    +'width:32px;height:32px;border-radius:50%;background:#333;color:#fff;display:flex;align-items:center;'
    +'justify-content:center;cursor:pointer;font-size:14px;box-shadow:0 2px 8px rgba(0,0,0,.3);z-index:1';
  closeBtn.addEventListener('click', function(ev){ ev.stopPropagation(); close(); });
  overlay.appendChild(closeBtn);
  return {close:close};
}

// ── مواد التيجان (نفس تلوين المخطط البصري لبطاقة المريض) ──
var CROWN_MATERIALS = [
  {label:'تاج زيركون كامل', value:'crown_zircon', color:'#e07a2c', textColor:'#fff'},
  {label:'خزف', value:'crown_ceramic', color:'#9aa0a6', textColor:'#fff'},
  {label:'زيركون مع ايماكس', value:'crown_zircon_emax', color:'#c9b27a', textColor:'#222'},
  {label:'معدن', value:'crown_metal', color:'#8a8f94', textColor:'#fff'}
];
var PULP_OPTIONS = [
  {label:'بتر اللب الجزئي', value:'بتر اللب الجزئي'},
  {label:'بتر اللب التاجي', value:'بتر اللب التاجي'},
  {label:'فتح الحجرة', value:'فتح الحجرة'},
  {label:'التغطية المباشرة', value:'التغطية المباشرة'}
];
var CANAL_SETS = {
  1: [{key:'m', label:'وحيدة'}],
  2: [{key:'b', label:'دهليزي'}, {key:'p', label:'حنكي/لهوي'}],
  3: [{key:'mb', label:'قريب دهليزي'}, {key:'db', label:'بعيد دهليزي'}, {key:'p', label:'حنكي/لهوي'}],
  4: [{key:'mb', label:'قريب دهليزي'}, {key:'mb2', label:'قريب دهليزي 2'}, {key:'db', label:'بعيد دهليزي'}, {key:'p', label:'حنكي/لهوي'}]
};
function VE_canalCountFor(n){
  var last = n % 10;
  if(last>=1 && last<=3) return 1;
  if(last===4 || last===5) return 2;
  return 3;  // تبسيط: نفترض 3 قنوات للأرحاء افتراضياً (قابل للتصحيح يدوياً من الحقول التفصيلية أدناه)
}
var VE_pulpChosen = {};   // tooth -> {right:bool,left:bool,mid:bool} للأجزاء المختارة من الحجرة اللبية (بتر جزئي/تغطية مباشرة)
var VE_canalStatusCache = {};

// ── ألوان مقاييس التحضير القياسية (ISO) ──
var VE_ISO_COLORS = {15:'#ffffff',20:'#fdd835',25:'#e53935',30:'#1e88e5',35:'#43a047',40:'#212121',
                      45:'#ffffff',50:'#fdd835',55:'#e53935',60:'#1e88e5',70:'#43a047',80:'#212121'};
function VE_isoTextColor(hex){ return (hex==='#ffffff'||hex==='#fdd835') ? '#222' : '#fff'; }
function VE_taperLines(t){
  var v = parseFloat(t);
  if(isNaN(v)) return 0;
  if(v<=0.02) return 0;
  if(v<=0.04) return 1;
  return 2;
}

// ── سحّاب طول/تحضير/قمعية القناة، مباشرةً على الدائرة داخل سطر القناة ──
// ماوس: نقرة تبدأ التعديل، تحريك الماوس (دون ضغط) يحدّث القيمة حياً، نقرة
// أخرى تُثبّت. لمس: ضغط مطوّل يبدأ، سحب الإصبع يحدّث، رفع الإصبع يُثبّت.
// أول مرة تُمسك فيها الدائرة تُحرَّر الطول عبر مسطرة تظهر من جانبها (بلا
// نافذة منبثقة). أي إمساك لاحق: إن كان أول تحرك للأعلى بشكل واضح تُفتح
// نافذة صغيرة خلف الدائرة لاختيار التحضير/القمعية، وإلا يُعاد تحرير الطول.
var VE_cg = {};            // cid -> حالة التفاعل الحالية لكل قناة
var VE_cgActiveCid = null; // القناة التي يجري التفاعل معها الآن (إن وُجدت)

function VE_cgIsTouch(){ return !!(window.matchMedia && window.matchMedia('(pointer:coarse)').matches); }
function VE_cgPrepList(){ return (typeof VE_CANAL_PREPS!=='undefined' && VE_CANAL_PREPS.length) ? VE_CANAL_PREPS : [15,20,25,30,35,40,45,50,55,60,70,80]; }
function VE_cgTaperList(){ return (typeof VE_CANAL_TAPERS!=='undefined' && VE_CANAL_TAPERS.length) ? VE_CANAL_TAPERS : ['.02','.04','.06']; }
function VE_cgCircleEl(cid){ return document.getElementById('cg_circle_'+cid); }
function VE_cgWrapEl(cid){ return document.getElementById('cg_wrap_'+cid); }

function VE_cgPaint(cid){
  var st = VE_cg[cid], el = VE_cgCircleEl(cid);
  if(!st || !el) return;
  if(st.mode==='length' || st.mode==='deciding'){
    el.style.background='#1a6b3c'; el.style.color='#fff'; el.style.border='none';
    el.innerHTML = Math.round(st.len);
  } else if(st.mode==='prepTaper'){
    var prepList=VE_cgPrepList(), prep=prepList[st.prepIdx];
    var color = VE_ISO_COLORS[parseInt(prep)] || '#888', tc = VE_isoTextColor(color);
    el.style.background=color; el.style.color=tc; el.style.border='2px solid #444';
    var lines = VE_taperLines(st.taper);
    var deco = lines===0?'':(lines===1
      ? '<div style="width:60%;height:1.5px;background:'+tc+';margin:1px auto 0"></div>'
      : '<div style="width:60%;height:1.5px;background:'+tc+';margin:1px auto 0"></div><div style="width:60%;height:1.5px;background:'+tc+';margin:1px auto 0"></div>');
    el.innerHTML = '<div style="text-align:center;line-height:1">'+Math.round(st.len)+'</div>'+deco;
  }
}

function VE_cgShowRuler(cid, show){
  var wrap = VE_cgWrapEl(cid);
  var ruler = document.getElementById('cg_ruler_'+cid);
  if(show){
    if(!wrap) return;
    if(!ruler){
      ruler = document.createElement('div');
      ruler.id='cg_ruler_'+cid;
      ruler.setAttribute('dir','ltr');
      ruler.style.cssText='position:absolute;top:50%;transform:translateY(-50%);right:50px;height:26px;width:150px;'
        +'background:#f3f1ea;border:1px solid #ddd;border-radius:13px;z-index:20;touch-action:none';
      wrap.appendChild(ruler);
    }
  } else if(ruler){ ruler.remove(); }
}

function VE_cgShowGraph(cid, show){
  var wrap = VE_cgWrapEl(cid);
  var g = document.getElementById('cg_graph_'+cid);
  if(show){
    if(!wrap || g) return;
    var touch = VE_cgIsTouch();
    g = document.createElement('div');
    g.id='cg_graph_'+cid;
    g.style.cssText='position:absolute;'+(touch?'top:-160px;right:-30px':'top:-8px;right:50px')+';'
      +'width:150px;height:150px;background:#fff;border-radius:12px;box-shadow:0 6px 20px rgba(0,0,0,.3);'
      +'border:1px solid #ddd;z-index:5;overflow:hidden';
    var prepList=VE_cgPrepList().slice().reverse();
    var rowsHtml = prepList.map(function(p){
      return '<div style="flex:1;background:'+(VE_ISO_COLORS[parseInt(p)]||'#ccc')+'"></div>';
    }).join('');
    g.innerHTML = '<div style="display:flex;flex-direction:column;height:100%">'+rowsHtml+'</div>'
      +'<div id="cg_cursor_'+cid+'" style="position:absolute;width:14px;height:14px;border-radius:50%;'
      +'background:#fff;border:2px solid #1a6b3c;box-shadow:0 0 0 2px rgba(0,0,0,.25);pointer-events:none"></div>';
    wrap.appendChild(g);
  } else if(g){ g.remove(); }
}

function VE_cgPaintGraphCursor(cid){
  var st=VE_cg[cid]; var g=document.getElementById('cg_graph_'+cid); var cur=document.getElementById('cg_cursor_'+cid);
  if(!st || !g || !cur) return;
  var prepList=VE_cgPrepList();
  var yFrac = 1 - (st.prepIdx/(Math.max(1,prepList.length-1)));
  var taperList=VE_cgTaperList();
  var idx0=Math.max(0, taperList.indexOf(st.taper));
  var xFrac = idx0/Math.max(1,taperList.length-1);
  cur.style.top = (yFrac*150-7)+'px';
  cur.style.left = (xFrac*150-7)+'px';
}

function VE_cgStartLength(cid){
  var st = {mode:'length', started:true, len: parseFloat(VE_fieldVal('[name="cd_'+cid+'_len"]')) || 21, lenMin:10, lenMax:35};
  VE_cg[cid]=st; VE_cgActiveCid=cid;
  VE_cgShowRuler(cid, true);
  VE_cgPaint(cid);
  VE_cgUpdateRulerHandle(cid);
}
function VE_cgUpdateRulerHandle(cid){
  var st=VE_cg[cid]; var ruler=document.getElementById('cg_ruler_'+cid);
  if(!st||!ruler) return;
  var w=ruler.clientWidth||150;
  var frac=(st.len-st.lenMin)/(st.lenMax-st.lenMin);
  var hx=Math.max(6,Math.min(w-6,frac*w));
  var dot=ruler.querySelector('.cg-ruler-dot');
  if(!dot){
    dot=document.createElement('div'); dot.className='cg-ruler-dot';
    dot.style.cssText='position:absolute;top:50%;width:12px;height:12px;border-radius:50%;background:#1a6b3c;'
      +'transform:translate(-50%,-50%);pointer-events:none';
    ruler.appendChild(dot);
  }
  dot.style.left=hx+'px';
}
function VE_cgUpdateLengthFromClientX(cid, clientX){
  var st=VE_cg[cid]; var ruler=document.getElementById('cg_ruler_'+cid);
  if(!st||!ruler) return;
  var rect=ruler.getBoundingClientRect();
  var frac=Math.max(0,Math.min(1,(clientX-rect.left)/(rect.width||150)));
  st.len=Math.round(st.lenMin+frac*(st.lenMax-st.lenMin));
  VE_cgUpdateRulerHandle(cid);
  VE_cgPaint(cid);
}
function VE_cgCommitLength(cid){
  var st=VE_cg[cid]; if(!st) return;
  VE_setField('[name="cd_'+cid+'_len"]', st.len);
  VE_cgActiveCid=null;
  VE_cgShowRuler(cid, false);
  VE_cg[cid]={mode:'idle', started:true};
  VE_renderPanel();
}

function VE_cgStartDecide(cid, clientX, clientY){
  var prepList=VE_cgPrepList(), taperList=VE_cgTaperList();
  var curPrep=VE_fieldVal('[name="cd_'+cid+'_prep"]');
  var prepIdx=prepList.indexOf(curPrep); if(prepIdx<0) prepIdx=Math.floor(prepList.length/2);
  var st = {mode:'deciding', started:true, startX:clientX, startY:clientY,
    len: parseFloat(VE_fieldVal('[name="cd_'+cid+'_len"]')) || 21, lenMin:10, lenMax:35,
    prepIdx: prepIdx, basePrepIdx: prepIdx,
    taper: VE_fieldVal('[name="cd_'+cid+'_taper"]') || taperList[0], baseTaper: VE_fieldVal('[name="cd_'+cid+'_taper"]') || taperList[0]};
  VE_cg[cid]=st; VE_cgActiveCid=cid;
}
function VE_cgHandleDecideMove(cid, clientX, clientY){
  var st=VE_cg[cid]; if(!st) return;
  var dx=clientX-st.startX, dy=clientY-st.startY;
  var dist=Math.sqrt(dx*dx+dy*dy);
  if(dist < 14) return;  // حركة صغيرة جداً بعد — ننتظر حتى تتضح النية قبل أن نحسم الاتجاه
  // نعطي أولوية للأعلى طالما الحركة العمودية صاعدة وتفوق نصف الحركة الأفقية
  // تقريباً (هامش تسامح، لأن اليد نادراً ما تتحرك بشكل عمودي صرف)، وإلا
  // تُعامَل كتعديل للطول (سحب جانبي أو للأسفل) تماماً كما هو مطلوب
  if(dy < 0 && Math.abs(dy) > Math.abs(dx)*0.6){
    st.mode='prepTaper';
    VE_cgShowGraph(cid, true);
    VE_cgPaint(cid);
    VE_cgPaintGraphCursor(cid);
  } else {
    st.mode='length';
    VE_cgShowRuler(cid, true);
    VE_cgUpdateLengthFromClientX(cid, clientX);
  }
}
function VE_cgHandlePrepTaperMove(cid, clientX, clientY){
  var st=VE_cg[cid]; if(!st) return;
  var dx=clientX-st.startX, dy=clientY-st.startY;
  var prepList=VE_cgPrepList(), taperList=VE_cgTaperList();
  if(dy < -12){
    var steps=Math.round((-dy-12)/22);
    st.prepIdx=Math.max(0, Math.min(prepList.length-1, st.basePrepIdx+steps));
  } else if(dy > 12){
    var stepsDown=Math.round((dy-12)/22);
    st.prepIdx=Math.max(0, Math.min(prepList.length-1, st.basePrepIdx-stepsDown));
  }
  if(Math.abs(dx) > 14){
    var tSteps=Math.round(dx/28);
    var idx0=Math.max(0, taperList.indexOf(st.baseTaper));
    var idx=Math.max(0, Math.min(taperList.length-1, idx0+tSteps));
    st.taper=taperList[idx];
  }
  VE_cgPaint(cid);
  VE_cgPaintGraphCursor(cid);
}
function VE_cgCommit(cid){
  var st=VE_cg[cid]; if(!st) return;
  if(st.mode==='prepTaper'){
    var prepList=VE_cgPrepList();
    VE_setField('[name="cd_'+cid+'_prep"]', prepList[st.prepIdx]);
    VE_setField('[name="cd_'+cid+'_taper"]', st.taper);
    VE_setField('[name="cd_'+cid+'_len"]', st.len);
    VE_cgShowGraph(cid, false);
  } else if(st.mode==='length'){
    VE_setField('[name="cd_'+cid+'_len"]', st.len);
    VE_cgShowRuler(cid, false);
  }
  VE_cgActiveCid=null;
  VE_cg[cid]={mode:'idle', started:true};
  VE_renderPanel();
}

// ── ربط الإيماءات (تفويض على مستوى الصفحة كي يبقى فعّالاً بعد كل إعادة رسم) ──
document.addEventListener('pointerdown', function(ev){
  var el = ev.target && ev.target.closest ? ev.target.closest('.cg-circle') : null;
  if(!el) return;
  var cid = el.dataset.cid;
  var touch = VE_cgIsTouch();
  if(touch){
    var timer = setTimeout(function(){
      var st = VE_cg[cid];
      if(!st || !st.started){ VE_cgStartLength(cid); }
      else { VE_cgStartDecide(cid, ev.clientX, ev.clientY); }
    }, 420);
    el.__cgPressTimer = timer;
  } else {
    // ماوس: نقرة واحدة تبدأ/تنهي كل طور دون الحاجة لضغط مستمر
    var st = VE_cg[cid];
    if(!st || st.mode==='idle'){
      if(!st || !st.started){ VE_cgStartLength(cid); }
      else { VE_cgStartDecide(cid, ev.clientX, ev.clientY); }
    } else if(st.mode==='length'){
      VE_cgCommitLength(cid);
    } else if(st.mode==='deciding'){
      VE_cgCommit(cid);
    } else if(st.mode==='prepTaper'){
      VE_cgCommit(cid);
    }
  }
});
document.addEventListener('pointermove', function(ev){
  var cid = VE_cgActiveCid; if(!cid) return;
  var st = VE_cg[cid]; if(!st) return;
  if(st.mode==='length') VE_cgUpdateLengthFromClientX(cid, ev.clientX);
  else if(st.mode==='deciding') VE_cgHandleDecideMove(cid, ev.clientX, ev.clientY);
  else if(st.mode==='prepTaper') VE_cgHandlePrepTaperMove(cid, ev.clientX, ev.clientY);
});
document.addEventListener('pointerup', function(ev){
  var el = ev.target && ev.target.closest ? ev.target.closest('.cg-circle') : null;
  if(el && el.__cgPressTimer){ clearTimeout(el.__cgPressTimer); el.__cgPressTimer=null; }
  var touch = VE_cgIsTouch();
  if(!touch) return;  // الماوس يُثبّت بالنقر (pointerdown) لا بالإفلات
  var cid = VE_cgActiveCid; if(!cid) return;
  var st = VE_cg[cid]; if(!st) return;
  if(st.mode==='deciding'){
    // ضغط مطوّل بلا حركة كافية لتحديد الاتجاه: نعامله كتحرير طول
    VE_cgStartLength(cid);
    return;
  }
  VE_cgCommit(cid);
});

function VE_canalColor(status){
  if(status==='filled') return '#f0a9c0';
  if(status==='apical_plug') return 'url(#ve_dotpat)';
  if(status==='untouched') return '#c0392b';
  return '#ffffff';
}

// ── تصنيف السن وتحديد الأقنية الافتراضية حسب موقعه في الفك ──
function VE_isUpperTooth(n){ var q=Math.floor(n/10); return q===1||q===2||q===5||q===6; }
function VE_mesialIsRight(n){ var q=Math.floor(n/10); return q===1||q===4; }
function VE_toothClass(n){
  var last = n % 10;
  if(last>=1 && last<=3) return 'incisor_canine';
  if(last===4 || last===5) return 'premolar';
  return 'molar';
}
var VE_DEFAULT_CANAL_SETS = {
  incisor_canine: ['B'],
  premolar_upper: ['B','P/L'],
  premolar_lower: ['B'],
  molar_upper: ['P/L','MB','DB','MB2'],
  molar_lower: ['MB','ML','D']
};
function VE_defaultCanalsFor(n){
  var cls = VE_toothClass(n), upper = VE_isUpperTooth(n);
  if(cls==='incisor_canine') return VE_DEFAULT_CANAL_SETS.incisor_canine.slice();
  if(cls==='premolar') return (upper?VE_DEFAULT_CANAL_SETS.premolar_upper:VE_DEFAULT_CANAL_SETS.premolar_lower).slice();
  return (upper?VE_DEFAULT_CANAL_SETS.molar_upper:VE_DEFAULT_CANAL_SETS.molar_lower).slice();
}
function VE_activeCanalsFor(n){
  return VE_ALL_CANALS.filter(function(c){
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
    return cb && cb.checked;
  });
}
var VE_defaultsApplied = {};  // سن -> صحيح بعد تطبيق الافتراضيات مرة، كي لا تُفرض مجدداً إن حذف المستخدم أقنيته عمداً
function VE_ensureCanalDefaults(n){
  if(VE_defaultsApplied[n]) return;
  VE_defaultsApplied[n]=true;
  if(VE_activeCanalsFor(n).length) return;  // موجودة مسبقاً (جلسة محفوظة) — لا نستبدلها
  VE_defaultCanalsFor(n).forEach(function(c){
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
    if(cb && !cb.checked) cb.checked=true;
  });
  if(typeof updateCanals==='function') updateCanals();
}

function VE_renderBigTooth(n){
  var box = document.getElementById('ve_bigtooth');
  if(!box) return;
  if(!n){ box.innerHTML=''; return; }
  VE_ensureCanalDefaults(n);
  var canals = VE_activeCanalsFor(n);
  var cached = VE_canalStatusCache[n];
  VE_drawBigTooth(box, n, canals, cached || 'progress');
  if(CUR_PNUM){
    fetch('/api/tooth_endo_status', {method:'POST', headers:{'Content-Type':'application/json'},
      body: JSON.stringify({patient_number:CUR_PNUM, tooth_number:n})})
      .then(function(r){return r.json();})
      .then(function(d){
        if(d.ok){ VE_canalStatusCache[n]=d.status; if(VE_activeTooth===n) VE_drawBigTooth(box, n, VE_activeCanalsFor(n), d.status); }
      }).catch(function(){});
  }
}

function VE_drawBigTooth(box, n, canals, status){
  var W=170, H=300, cx=85;
  var isUpper = VE_isUpperTooth(n);
  function Y(y){ return isUpper ? (H-y) : y; }             // نقطة مفردة (مسارات)
  function RY(top, h){ return isUpper ? (H-top-h) : top; } // مستطيل (يحتاج الزاوية العلوية بعد القلب)
  var crownTop=20, crownH=74, crownW=84, crownRX=20;
  var crownBottom=crownTop+crownH;              // 94 — حيث تتصل الحجرة اللبية بالأقنية
  var crownX0=cx-crownW/2, crownX1=cx+crownW/2;
  var rootOverlapTop=crownBottom-22;            // الجذر يبدأ متداخلاً مع التاج لإخفاء أي فاصل بينهما
  var rootTipBase=268;

  var nRoots=Math.max(1, canals.length);
  var rootGap=4;
  var bandW=(crownW-rootGap*(nRoots-1))/nRoots;
  var color=VE_canalColor(status);

  var bandCenters=[];
  var rootsOuterSvg = canals.map(function(c, i){
    var x0=crownX0+i*(bandW+rootGap), x1=x0+bandW, midX=(x0+x1)/2;
    bandCenters.push(midX);
    var tipY=rootTipBase-(i%2===0?0:10);
    return '<path class="ve-root-outer" '
      +'d="M '+x0+','+Y(rootOverlapTop)+' L '+x1+','+Y(rootOverlapTop)+' L '+(midX+3)+','+Y(tipY-12)+' '
      +'Q '+midX+','+Y(tipY)+' '+(midX-3)+','+Y(tipY-12)+' Z" '
      +'fill="#fdfcf8" stroke="#c9b79a" stroke-width="1.5"></path>';
  }).join('');

  var canalW=Math.min(bandW*0.42, 14);
  var canalTips=[];
  var canalsInnerSvg = canals.map(function(c, i){
    var midX=bandCenters[i];
    var x0=midX-canalW/2, x1=midX+canalW/2;
    var tipY=rootTipBase-(i%2===0?0:10)-22;   // تتوقف القناة قبل ذروة الجذر التشريحية بقليل
    canalTips.push(tipY);
    var cid=c.replace('/','_');
    return '<path data-canalkey="'+cid+'" data-canalname="'+c+'" class="ve-canal-zone" '
      +'d="M '+x0+','+Y(crownBottom)+' L '+x1+','+Y(crownBottom)+' L '+(midX+1.5)+','+Y(tipY-8)+' '
      +'Q '+midX+','+Y(tipY)+' '+(midX-1.5)+','+Y(tipY-8)+' Z" '
      +'fill="'+color+'" stroke="#a9776b" stroke-width="0.75" style="cursor:pointer"></path>';
  }).join('');

  var canalLabelsSvg = canals.map(function(c, i){
    var midX=bandCenters[i];
    var labelY = Y(canalTips[i]-8) + (isUpper?-8:16);
    return '<text data-canalname="'+c+'" class="ve-canal-label" x="'+midX+'" y="'+labelY+'" '
      +'text-anchor="middle" font-size="8.5" fill="#555" font-family="monospace" style="cursor:pointer;user-select:none">'+c+'</text>';
  }).join('');

  var pulpChosen = VE_pulpChosen[n] || {};
  function pulpFill(part){ return pulpChosen[part] ? 'url(#ve_dotpat)' : '#c0392b'; }
  var pw=15, ph=16;
  var pRowTop=crownTop+14, pRowBottom=pRowTop+ph;     // صف الأقسام الثلاثة الأقرب للسطح الإطباقي
  var funnelTop=pRowBottom, funnelBottom=crownBottom;  // القسم الرابع الأقرب لجذر السن — يصل الحجرة بالأقنية
  var funnelTopHalfW=pw*1.35, funnelBottomHalfW=(bandCenters.length? (bandCenters[bandCenters.length-1]-bandCenters[0])/2+canalW/2 : pw*0.6);

  var svg = ''
    +'<svg viewBox="0 0 '+W+' '+H+'" width="230" height="auto" style="max-width:100%" dir="ltr">'
    +'<defs><pattern id="ve_dotpat" width="6" height="6" patternUnits="userSpaceOnUse">'
    +'<rect width="6" height="6" fill="#fff"/><circle cx="3" cy="3" r="1.3" fill="#9a9a9a"/></pattern></defs>'
    // هالة التاج (تفتح قائمة مواد التيجان)
    +'<rect data-zone="halo" class="ve-zone" x="'+(crownX0-14)+'" y="'+RY(crownTop-14,crownH+28)+'" width="'+(crownW+28)+'" height="'+(crownH+28)+'" '
    +'rx="'+(crownRX+12)+'" fill="rgba(224,122,44,0.06)" stroke="#e0dccf" stroke-width="1.5" style="cursor:pointer"></rect>'
    // الجذور (خارجية بلون السن — تُرسم قبل التاج فيغطيها التاج جزئياً فيبدو الاتصال متصلاً)
    +rootsOuterSvg
    // جسم التاج
    +'<rect data-zone="crown" class="ve-zone" x="'+crownX0+'" y="'+RY(crownTop,crownH)+'" width="'+crownW+'" height="'+crownH+'" rx="'+crownRX+'" '
    +'fill="#fdfcf8" stroke="#c9b79a" stroke-width="1.5" style="cursor:pointer"></rect>'
    // الأقنية (داخل الجذور، ملوّنة حسب الحالة)
    +canalsInnerSvg
    +canalLabelsSvg
    // القسم الرابع من الحجرة اللبية (الأقرب لجذر السن) — قمعي الشكل، يصل بصرياً بين الحجرة والأقنية
    +'<path class="ve-pulp-funnel" '
    +'d="M '+(cx-funnelTopHalfW)+','+Y(funnelTop)+' L '+(cx+funnelTopHalfW)+','+Y(funnelTop)+' '
    +'L '+(cx+funnelBottomHalfW)+','+Y(funnelBottom)+' L '+(cx-funnelBottomHalfW)+','+Y(funnelBottom)+' Z" '
    +'fill="#c0392b" stroke="#7a2a20" stroke-width="1"></path>'
    // الحجرة اللبية: 3 أقسام متلاصقة أقرب للسطح الإطباقي (طرف أيمن/متوسط/طرف أيسر)
    +'<path data-zone="pulp" data-part="right" class="ve-zone" '
    +'d="M '+(cx+pw*0.28)+' '+Y(pRowTop)+' q '+(pw*0.85)+' '+(ph*0.15)+' 0 '+ph+' z" '
    +'fill="'+pulpFill('right')+'" stroke="#7a2a20" stroke-width="1" style="cursor:pointer"></path>'
    +'<rect data-zone="pulp" data-part="mid" class="ve-zone" x="'+(cx-pw*0.32)+'" y="'+RY(pRowTop,ph)+'" width="'+(pw*0.64)+'" height="'+ph+'" rx="4" '
    +'fill="'+pulpFill('mid')+'" stroke="#7a2a20" stroke-width="1" style="cursor:pointer"></rect>'
    +'<path data-zone="pulp" data-part="left" class="ve-zone" '
    +'d="M '+(cx-pw*0.28)+' '+Y(pRowTop)+' q -'+(pw*0.85)+' '+(ph*0.15)+' 0 '+ph+' z" '
    +'fill="'+pulpFill('left')+'" stroke="#7a2a20" stroke-width="1" style="cursor:pointer"></path>'
    // حرفا الأنسي/الوحشي (M/D) — يمين/يسار الرسم بحسب موقع السن من خط الوسط
    +'<text x="'+(VE_mesialIsRight(n)?crownX1+10:crownX0-10)+'" y="'+Y(crownTop+crownH*0.5)+'" text-anchor="middle" '
    +'font-size="10" font-weight="bold" fill="#8a6a3a" font-family="monospace">M</text>'
    +'<text x="'+(VE_mesialIsRight(n)?crownX0-10:crownX1+10)+'" y="'+Y(crownTop+crownH*0.5)+'" text-anchor="middle" '
    +'font-size="10" font-weight="bold" fill="#8a6a3a" font-family="monospace">D</text>'
    +'</svg>';
  box.innerHTML = svg
    + '<div style="margin-top:6px"><button type="button" id="ve_addcanal_btn" class="btn btn-gray btn-sm">➕ إضافة قناة</button></div>';
  var addBtn = box.querySelector('#ve_addcanal_btn');
  if(addBtn) addBtn.addEventListener('click', function(){ VE_openAddCanalPopup(n); });

  box.querySelectorAll('[data-zone="halo"]').forEach(function(el){
    el.addEventListener('click', function(ev){ ev.stopPropagation(); VE_openCrownRing(n, ev.clientX, ev.clientY); });
  });
  box.querySelectorAll('[data-zone="crown"]').forEach(function(el){
    el.addEventListener('click', function(ev){ ev.stopPropagation(); VE_openRestoRing(n, ev.clientX, ev.clientY); });
  });
  box.querySelectorAll('[data-zone="pulp"]').forEach(function(el){
    el.addEventListener('click', function(ev){ ev.stopPropagation(); VE_openPulpRing(n, el.dataset.part, ev.clientX, ev.clientY); });
  });
  box.querySelectorAll('.ve-canal-zone, .ve-canal-label').forEach(function(el){
    el.addEventListener('dblclick', function(ev){ ev.stopPropagation(); VE_deleteCanal(n, el.dataset.canalname); });
  });

  VE_positionCanalOverlays(box, n, canals, bandCenters, canalTips, isUpper, H);
}

// ── شارات دائرية شفافة فوق ذروة كل قناة، تُعيد استخدام نظام السحب (طول/تحضير/قمعية)
// نفسه المُستخدم في قائمة الأقنية النصية، عبر نفس فئة .cg-circle المفوَّضة ──
function VE_positionCanalOverlays(box, n, canals, bandCenters, canalTips, isUpper, H){
  var old = box.querySelectorAll('.cg-wrap-overlay');
  old.forEach(function(el){ el.remove(); });
  var svgEl = box.querySelector('svg');
  if(!svgEl) return;
  var svgRect = svgEl.getBoundingClientRect();
  var boxRect = box.getBoundingClientRect();
  var scale = svgRect.width / 170;
  canals.forEach(function(c, i){
    var cid = c.replace('/','_');
    var midX = bandCenters[i];
    var tipYLower = canalTips[i];
    var yMirrored = isUpper ? (H-(tipYLower-8)) : (tipYLower-8);
    var left = (svgRect.left-boxRect.left) + midX*scale;
    var top = (svgRect.top-boxRect.top) + yMirrored*scale;
    var len = VE_fieldVal('[name="cd_'+cid+'_len"]');
    var prep = VE_fieldVal('[name="cd_'+cid+'_prep"]');
    var taper = VE_fieldVal('[name="cd_'+cid+'_taper"]');
    var color = prep ? (VE_ISO_COLORS[parseInt(prep)]||'#eee') : '#eee';
    var tc = VE_isoTextColor(color);
    var wrap=document.createElement('div');
    wrap.id='cg_wrap_'+cid; wrap.className='cg-wrap cg-wrap-overlay'; wrap.dataset.cid=cid;
    wrap.style.cssText='position:absolute;left:'+(left-13)+'px;top:'+(top-13)+'px;width:26px;height:26px;z-index:8';
    var circle=document.createElement('div');
    circle.id='cg_circle_'+cid; circle.className='cg-circle'; circle.dataset.cid=cid;
    circle.style.cssText='width:26px;height:26px;border-radius:50%;background:'+color+';color:'+tc+';'
      +'border:1.5px solid #999;display:flex;align-items:center;justify-content:center;font-size:9px;font-weight:bold;'
      +'cursor:pointer;user-select:none;touch-action:none;box-shadow:0 1px 4px rgba(0,0,0,.25)';
    circle.textContent = len || '';
    wrap.appendChild(circle);
    box.appendChild(wrap);
  });
}

function VE_openCrownRing(n, x, y){
  DentalRingMenu(x, y, CROWN_MATERIALS, function(matValue, item){
    VE_setTT('تيجان');
    var pw = document.getElementById('f_pw');
    if(pw) pw.value = item.label;
    var wtEl = document.getElementById('ve_lab_worktype');
    if(wtEl){ wtEl.value = item.label; VE_labAutoPrice(); }
    var stageSel = document.getElementById('ve_lab_stage');
    if(stageSel){
      stageSel.innerHTML = VE_PROS_STAGES.map(function(s){return '<option value="'+s+'">'+s+'</option>';}).join('');
      stageSel.focus();
    }
    var lnEl = document.getElementById('ve_lab_name');
    if(lnEl) lnEl.focus();
    var box = document.getElementById('ve_labsection');
    if(box){ box.style.display=''; box.scrollIntoView({behavior:'smooth', block:'center'}); }
  });
}

// ── قائمة حلقية بأنواع الترميم (نقر جسم التاج بين الهالة والحجرة اللبية) ──
function VE_openRestoRing(n, x, y){
  var items = VE_RESTO_TYPES.map(function(t){ return {label:t, value:t, color:'#eef2f8', stroke:'#3d6ba3', textColor:'#222'}; });
  DentalRingMenu(x, y, items, function(rt){
    VE_setTT('ترميمي');
    VE_setField('[name="resto_type"]', rt);
    VE_renderPanel();
    VE_openRestoZonePicker(n);
  });
}

// ── نافذة منبثقة بالمظهر الإطباقي لتحديد مناطق الترميم (الحجرة اللبية حمراء، بقية السن بلون السن) ──
var VE_restoZones = {};  // سن -> مجموعة الأسطح المختارة
function VE_occlusalPickerSvg(n, S, sel){
  var cx=S/2, cy=S/2, inner=S*0.34;
  function on(k){ return sel.indexOf(k)>=0; }
  function fillOf(k){ return k==='O' ? '#c0392b' : (on(k) ? '#cfe3da' : '#fdfcf8'); }
  function strokeOf(k){ return on(k) ? '#0f6e6e' : '#b7c7c6'; }
  function wOf(k){ return on(k) ? 3 : 1; }
  var leftKey = VE_mesialIsRight(n) ? 'D' : 'M';
  var rightKey = VE_mesialIsRight(n) ? 'M' : 'D';
  return '<svg width="'+S+'" height="'+S+'" viewBox="0 0 '+S+' '+S+'">'
    +'<path data-surf="B" fill="'+fillOf('B')+'" stroke="'+strokeOf('B')+'" stroke-width="'+wOf('B')+'" d="M2 2 H'+(S-2)+' L'+(cx+inner/2)+' '+(cy-inner/2)+' H'+(cx-inner/2)+' Z"/>'
    +'<path data-surf="'+rightKey+'" fill="'+fillOf(rightKey)+'" stroke="'+strokeOf(rightKey)+'" stroke-width="'+wOf(rightKey)+'" d="M'+(S-2)+' 2 V'+(S-2)+' L'+(cx+inner/2)+' '+(cy+inner/2)+' V'+(cy-inner/2)+' Z"/>'
    +'<path data-surf="L" fill="'+fillOf('L')+'" stroke="'+strokeOf('L')+'" stroke-width="'+wOf('L')+'" d="M'+(S-2)+' '+(S-2)+' H2 L'+(cx-inner/2)+' '+(cy+inner/2)+' H'+(cx+inner/2)+' Z"/>'
    +'<path data-surf="'+leftKey+'" fill="'+fillOf(leftKey)+'" stroke="'+strokeOf(leftKey)+'" stroke-width="'+wOf(leftKey)+'" d="M2 '+(S-2)+' V2 L'+(cx-inner/2)+' '+(cy-inner/2)+' V'+(cy+inner/2)+' Z"/>'
    +'<rect data-surf="O" fill="'+fillOf('O')+'" stroke="#7a2a20" stroke-width="1.5" x="'+(cx-inner/2)+'" y="'+(cy-inner/2)+'" width="'+inner+'" height="'+inner+'"/>'
    +'</svg>';
}
function VE_openRestoZonePicker(n){
  var old = document.getElementById('__restozone_overlay');
  if(old) old.remove();
  var overlay = document.createElement('div');
  overlay.id='__restozone_overlay';
  overlay.style.cssText='position:fixed;inset:0;z-index:600;background:rgba(0,0,0,.35);display:flex;align-items:center;justify-content:center';
  document.body.appendChild(overlay);
  var sel = (VE_restoZones[n] || []).slice();
  var panel = document.createElement('div');
  panel.style.cssText='background:#fff;border-radius:14px;padding:18px;box-shadow:0 10px 30px rgba(0,0,0,.3);text-align:center';
  panel.innerHTML='<div style="font-weight:bold;color:#1a6b3c;margin-bottom:8px">حدد مناطق الترميم</div>'
    +'<div id="rz_svg_wrap"></div>'
    +'<div style="font-size:11px;color:#888;margin:8px 0">انقر المناطق المشمولة بالترميم (الحجرة اللبية بالأحمر ثابتة، لتوضيح موقعها فقط)</div>'
    +'<button type="button" id="rz_done" class="btn btn-green btn-sm">تم</button>';
  overlay.appendChild(panel);
  function paint(){
    document.getElementById('rz_svg_wrap').innerHTML = VE_occlusalPickerSvg(n, 160, sel);
    document.getElementById('rz_svg_wrap').querySelectorAll('[data-surf]').forEach(function(el){
      var k=el.dataset.surf;
      if(k==='O') return;  // الحجرة اللبية للعرض فقط، ليست جزءاً من التحديد
      el.style.cursor='pointer';
      el.addEventListener('click', function(){
        var idx=sel.indexOf(k);
        if(idx>=0) sel.splice(idx,1); else sel.push(k);
        paint();
      });
    });
  }
  paint();
  panel.querySelector('#rz_done').addEventListener('click', function(){
    VE_restoZones[n]=sel;
    VE_setField('[name="cavity_size"]', sel.join('+'));
    overlay.remove();
  });
  overlay.addEventListener('click', function(e){ if(e.target===overlay) overlay.remove(); });
}

function VE_openCanalRing(n, canalKey, x, y){
  var items = VE_ENDO_STAGES.map(function(s){ return {label:s, value:s, color:'#eef5f1', stroke:'#1a6b3c', textColor:'#222'}; });
  DentalRingMenu(x, y, items, function(stage){
    VE_setTT('لبية');
    VE_setField('[name="endo_stage"]', stage);
    var newStatus = (stage==='سدادة ذروية') ? 'apical_plug' : 'progress';
    VE_canalStatusCache[n] = newStatus;
    VE_renderPanel();
    VE_renderBigTooth(n);
  });
}

function VE_openPulpRing(n, part, x, y){
  var items = PULP_OPTIONS.map(function(o){ return {label:o.label, value:o.value, color:'#f5efe6', stroke:'#8a6a3a', textColor:'#222'}; });
  DentalRingMenu(x, y, items, function(proc){
    VE_setTT('لبية');
    VE_setField('[name="endo_type"]', proc);
    if(!VE_pulpChosen[n]) VE_pulpChosen[n] = {};
    if(proc==='بتر اللب التاجي'){
      VE_pulpChosen[n] = {right:true, mid:true, left:true};
    } else if(proc==='بتر اللب الجزئي' || proc==='التغطية المباشرة'){
      VE_pulpChosen[n][part] = !VE_pulpChosen[n][part];
    }
    VE_renderPanel();
    VE_renderBigTooth(n);
  });
}

// ── إضافة قناة: نافذة صغيرة بمرشحين مصطفّين حول شكل إطباقي مربّع بحسب توافقهم
// مع الأحرف B/L/M/D الظاهرة على الرسم ──
function VE_openAddCanalPopup(n){
  var old = document.getElementById('__addcanal_overlay');
  if(old) old.remove();
  var active = VE_activeCanalsFor(n);
  var candidates = VE_ALL_CANALS.filter(function(c){ return active.indexOf(c)<0; });
  if(!candidates.length){ alert('كل الأقنية المتاحة مُفعَّلة بالفعل'); return; }
  var overlay = document.createElement('div');
  overlay.id='__addcanal_overlay';
  overlay.style.cssText='position:fixed;inset:0;z-index:600;background:rgba(0,0,0,.3);display:flex;align-items:center;justify-content:center';
  document.body.appendChild(overlay);
  var mesialRight = VE_mesialIsRight(n);
  function posFor(c){
    // B للأعلى، L/P للأسفل، الجهة الأنسية (M) يمين أو يسار بحسب موقع السن
    var vert = c.indexOf('B')>=0 ? 'top' : (c.indexOf('L')>=0||c.indexOf('P')>=0 ? 'bottom' : 'mid');
    var horiz = c.indexOf('M')>=0 ? (mesialRight?'right':'left') : (c.indexOf('D')>=0 ? (mesialRight?'left':'right') : 'mid');
    return {vert:vert, horiz:horiz};
  }
  var sq = document.createElement('div');
  sq.style.cssText='position:relative;width:170px;height:170px;background:#faf8f2;border:2px solid #ddd;border-radius:10px';
  sq.innerHTML='<div style="position:absolute;inset:0;display:flex;align-items:center;justify-content:center;color:#bbb;font-size:11px">الأقنية المتاحة</div>';
  candidates.forEach(function(c){
    var p = posFor(c);
    var top = p.vert==='top' ? 8 : (p.vert==='bottom' ? 122 : 65);
    var left = p.horiz==='left' ? 8 : (p.horiz==='right' ? 122 : 65);
    var btn = document.createElement('div');
    btn.textContent=c;
    btn.style.cssText='position:absolute;top:'+top+'px;left:'+left+'px;width:40px;height:40px;border-radius:50%;'
      +'background:#eef5f1;color:#1a6b3c;border:2px solid #1a6b3c;display:flex;align-items:center;justify-content:center;'
      +'font-size:10.5px;font-weight:bold;cursor:pointer;box-shadow:0 2px 6px rgba(0,0,0,.2)';
    btn.addEventListener('click', function(){
      var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
      if(cb){ cb.checked=true; if(typeof updateCanals==='function') updateCanals(); }
      overlay.remove();
      VE_renderPanel();
      VE_renderBigTooth(n);
    });
    sq.appendChild(btn);
  });
  var panel=document.createElement('div');
  panel.style.cssText='background:#fff;border-radius:14px;padding:16px;box-shadow:0 10px 30px rgba(0,0,0,.3);text-align:center';
  panel.innerHTML='<div style="font-weight:bold;color:#1a6b3c;margin-bottom:8px">أضف قناة</div>';
  panel.appendChild(sq);
  var cancelBtn=document.createElement('button');
  cancelBtn.type='button'; cancelBtn.className='btn btn-gray btn-sm'; cancelBtn.textContent='إلغاء';
  cancelBtn.style.marginTop='10px';
  cancelBtn.addEventListener('click', function(){ overlay.remove(); });
  panel.appendChild(document.createElement('br'));
  panel.appendChild(cancelBtn);
  overlay.appendChild(panel);
  overlay.addEventListener('click', function(e){ if(e.target===overlay) overlay.remove(); });
}
window.VE_openAddCanalPopup = VE_openAddCanalPopup;

// ── حذف قناة (نقر مزدوج على اسمها في الرسم) — خيار خاص للقناة D: حذف فقط، أو استبدالها بـ DB وDL ──
function VE_deleteCanal(n, canalName){
  function doDelete(){
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+canalName+'"]');
    if(cb){ cb.checked=false; if(typeof updateCanals==='function') updateCanals(); }
  }
  function doAdd(c){
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
    if(cb){ cb.checked=true; }
  }
  if(canalName==='D'){
    var choice = confirm('حذف القناة D فقط؟\\n(إلغاء = حذفها مع إضافة DB وDL بدلاً منها)');
    doDelete();
    if(!choice){ doAdd('DB'); doAdd('DL'); if(typeof updateCanals==='function') updateCanals(); }
  } else {
    if(!confirm('حذف قناة '+canalName+'؟')) return;
    doDelete();
  }
  VE_renderPanel();
  VE_renderBigTooth(n);
}
window.VE_deleteCanal = VE_deleteCanal;
''')
        j.append('''
var VE_UPPER=[18,17,16,15,14,13,12,11,21,22,23,24,25,26,27,28];
var VE_LOWER=[48,47,46,45,44,43,42,41,31,32,33,34,35,36,37,38];
var VE_UPPER_P=[55,54,53,52,51,61,62,63,64,65];
var VE_LOWER_P=[85,84,83,82,81,71,72,73,74,75];
var VE_primary=false;  // false=دائمة (زر يعرض "أرقام مؤقتة")، true=مؤقتة (زر يعرض "أرقام دائمة")
var VE_TT={tt_json};
var LAB_PRICES={lab_prices_json};
var VE_ENDO_TYPES={endo_types_json};
var VE_ENDO_STAGES={endo_stages_json};
var VE_CANAL_STATES={canal_states_json};
var VE_CANAL_PREPS={canal_preps_json};
var VE_CANAL_LENGTHS={canal_lengths_json};
var VE_CANAL_TAPERS={canal_tapers_json};
var VE_ALL_CANALS={all_canals_json};
var VE_RESTO_TYPES={resto_types_json};
var VE_RESTO_CATS={resto_cats_json};
var VE_PROS_STAGES={pros_stages_json};
var VE_SHADES={shade_json};
var VE_activeTooth=null;

function VE_esc(s){{return String(s).replace(/'/g,"\\\\'");}}
function VE_chip(label,active,onclick){{
  return '<button type="button" onclick="'+onclick+'" style="border:1px solid '+(active?'#1a6b3c':'#c9d9d8')+';'
    +'background:'+(active?'#1a6b3c':'#fff')+';color:'+(active?'#fff':'#333')+';border-radius:14px;padding:5px 12px;'
    +'font-size:12.5px;cursor:pointer;margin:2px">'+label+'</button>';
}}
function VE_ticks(vals){{
  var s='<div dir="ltr" style="display:flex;justify-content:space-between;font-size:9px;color:#888;padding:0 2px">';
  vals.forEach(function(v){{s+='<span>'+v+'</span>';}});
  s+='</div>';
  return s;
}}
function VE_slider(fieldName,uid,min,max,step,curVal,unit,decimals,tickVals){{
  decimals=decimals||0;
  var v=(curVal!==undefined&&curVal!=='')?curVal:min;
  var roundExpr = decimals>0 ? "(Math.round(this.value*Math.pow(10,"+decimals+"))/Math.pow(10,"+decimals+"))" : "this.value";
  var oninputStr = "var _v="+roundExpr+";document.getElementById('"+uid+"_lbl').textContent=_v+'"+unit+"';VE_setField('[name=\\\\'"+fieldName+"\\\\']',_v)";
  var s='<div style="padding:2px 0 4px">';
  s+='<div id="'+uid+'_lbl" style="text-align:center;font-weight:bold;color:#1a6b3c;font-size:12.5px">'+v+unit+'</div>';
  s+='<input type="range" dir="rtl" min="'+min+'" max="'+max+'" step="'+step+'" value="'+v+'" style="width:100%;accent-color:#1a6b3c" oninput="'+oninputStr+'">';
  if(tickVals) s+=VE_ticks(tickVals.slice().reverse());
  s+='</div>';
  return s;
}}
function VE_fieldVal(sel){{var e=document.querySelector(sel);return e?e.value:'';}}
function VE_setField(sel,val){{var e=document.querySelector(sel);if(e)e.value=val;}}

function VE_renderMini(){{
  var el=document.getElementById('ve_minichart');
  if(!el)return;
  var teeth=(window.veTeethList?window.veTeethList():[]).map(String);
  function row(arr){{
    var s='<div dir="ltr" style="display:flex;justify-content:center;gap:2px;min-width:max-content">';
    arr.forEach(function(n){{
      var sel=teeth.indexOf(String(n))>=0;
      var active=VE_activeTooth===n;
      s+='<div onclick="VE_pick('+n+')" style="cursor:pointer;text-align:center;padding:3px 4px;border-radius:5px;min-width:22px;'
        +'background:'+(active?'#1a6b3c':(sel?'#d7ecdf':'transparent'))+';color:'+(active?'#fff':'#333')+';font-size:11px;font-family:monospace">'+n+'</div>';
    }});
    s+='</div>';
    return s;
  }}
  var upper=VE_primary?VE_UPPER_P:VE_UPPER, lower=VE_primary?VE_LOWER_P:VE_LOWER;
  el.innerHTML=row(upper)+'<div style="height:6px;border-top:1px dashed #ccc;margin:4px 20%"></div>'+row(lower);
}}

function VE_toggleNumbering(){{
  VE_primary=!VE_primary;
  var btn=document.getElementById('ve_numtoggle');
  if(btn) btn.textContent=VE_primary?'أرقام دائمة':'أرقام مؤقتة';
  VE_renderMini();
}}
window.VE_toggleNumbering=VE_toggleNumbering;

function VE_pick(n){{
  VE_activeTooth=n;
  if(window.addTooth)window.addTooth(n);
  VE_renderMini();
  VE_renderPanel();
  VE_renderBigTooth(n);
}}

function VE_refresh(){{
  var teeth=(window.veTeethList?window.veTeethList():[]).map(String);
  if(VE_activeTooth&&teeth.indexOf(String(VE_activeTooth))<0){{VE_activeTooth=teeth.length?parseInt(teeth[0]):null;}}
  VE_renderMini();
  VE_renderPanel();
  VE_renderLabSection();
  VE_renderBigTooth(VE_activeTooth);
}}
window.VE_refresh=VE_refresh;

// ── قسم اختيار/إضافة سجل مخبر من القسم البصري ──
function VE_renderLabSection(){{
  var box=document.getElementById('ve_labsection');
  var list=document.getElementById('ve_lablist');
  if(!box||!list)return;
  if(!CUR_PNUM){{box.style.display='none';return;}}
  box.style.display='';
  var mine=LABS.filter(function(l){{return l.pnum==CUR_PNUM;}});
  if(!mine.length){{
    list.innerHTML='<div style="font-size:12px;color:#999">لا توجد إدخالات مخبر لهذا المريض بعد</div>';
    return;
  }}
  list.innerHTML='';
  mine.slice(0,30).forEach(function(l){{
    var txt=(l.work||'')+(l.tooth?' — سن '+l.tooth:'')+(l.date?' ('+l.date+')':'');
    var row=document.createElement('div');
    row.textContent=txt;
    row.style.cssText='padding:5px 8px;font-size:12.5px;border:1px solid #dfe9e4;border-radius:6px;cursor:pointer;background:#fff';
    row.addEventListener('mouseenter',function(){{row.style.background='#e8f5ee';}});
    row.addEventListener('mouseleave',function(){{row.style.background='#fff';}});
    row.addEventListener('click',function(){{VE_pickLab(txt);}});
    list.appendChild(row);
  }});
}}

function VE_pickLab(txt){{
  var pw=document.getElementById('f_pw');
  if(pw) pw.value=txt;
  var ls=document.getElementById('lab_s');
  if(ls) ls.value=txt;
}}

function VE_labLoadAccount(){{var acc=document.getElementById('ve_lab_account');var dl=document.getElementById('dl_wt_ve');if(!acc||!dl)return;var ps=LAB_PRICES[acc.value]||{{}};dl.innerHTML='';Object.keys(ps).sort().forEach(function(n){{var o=document.createElement('option');o.value=n;dl.appendChild(o);}});}}
window.VE_labLoadAccount=VE_labLoadAccount;
function VE_labComputePrice(wt, pieces){{
  var acc=document.getElementById('ve_lab_account');var prices=LAB_PRICES[acc&&acc.value||'']||{{}};var cost=prices[(wt||'').trim()];
  if(cost===undefined||cost===null)return null;
  var n=1; try{{n=parseFloat(pieces)||1;}}catch(x){{}}
  return Math.round(cost*n*100)/100;
}}

function VE_labAutoPrice(){{
  var wtEl=document.getElementById('ve_lab_worktype');
  var pcEl=document.getElementById('ve_lab_pieces');
  var prEl=document.getElementById('ve_lab_price');
  if(!wtEl||!prEl)return;
  var p=VE_labComputePrice(wtEl.value, pcEl&&pcEl.value);
  if(p!==null) prEl.value=p;
}}
window.VE_labAutoPrice=VE_labAutoPrice;

function VE_addLabQuick(){{
  var wtEl=document.getElementById('ve_lab_worktype');
  var pcEl=document.getElementById('ve_lab_pieces');
  var lnEl=document.getElementById('ve_lab_account');
  var prEl=document.getElementById('ve_lab_price');
  var wt=(wtEl&&wtEl.value||'').trim();
  if(!wt){{alert('اكتب نوع التعويض أولاً');return;}}
  if(!CUR_PNUM){{alert('اختر المريض أولاً');return;}}
  var tooth=(document.getElementById('f_tooth')||{{}}).value||'';
  // نعيد احتساب السعر من مكتبة الأسعار هنا مباشرة (وليس فقط عبر أحداث الكتابة)
  // كضمانة، لأن بعض متصفحات الأندرويد لا تُطلق حدث input عند اختيار عنصر
  // من قائمة datalist بالنقر
  var priceVal=(prEl&&prEl.value||'').trim();
  if(!priceVal || parseFloat(priceVal)===0){{
    var p=VE_labComputePrice(wt, pcEl&&pcEl.value);
    if(p!==null){{ priceVal=String(p); if(prEl) prEl.value=priceVal; }}
  }}
  var body={{
    patient_number:CUR_PNUM,
    patient_label:document.getElementById('f_plabel').value||'',
    lab_id:(lnEl&&lnEl.value||'').trim(),
    lab_name:(lnEl&&lnEl.options[lnEl.selectedIndex]&&lnEl.selectedIndex>0?lnEl.options[lnEl.selectedIndex].text:''),
    send_sms:!!(document.getElementById('ve_lab_sms')&&document.getElementById('ve_lab_sms').checked),
    work_type:wt,
    pieces_count:pcEl?pcEl.value:'1',
    total_price:priceVal,
    tooth_number:tooth,
    send_date:(document.getElementById('f_dt')||{{}}).value?String((document.getElementById('f_dt')||{{}}).value).slice(0,10):''
  }};
  fetch('/api/add_lab_quick',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify(body)}})
    .then(function(r){{return r.json();}})
    .then(function(d){{
      if(!d.ok){{alert(d.error||'تعذّرت الإضافة');return;}}
      LABS.unshift(d.lab);
      VE_pickLab(d.lab.txt);
      if(wtEl) wtEl.value='';
      if(pcEl) pcEl.value='1';
      if(prEl) prEl.value='';
      if(lnEl) lnEl.value='';
      var smsEl=document.getElementById('ve_lab_sms');if(smsEl)smsEl.checked=false;
      VE_renderLabSection();
    }})
    .catch(function(){{alert('تعذّر الاتصال بالخادم');}});
}}
window.VE_addLabQuick=VE_addLabQuick;

function VE_renderPanel(){{
  var el=document.getElementById('ve_toothpanel');
  if(!el)return;
  if(!VE_activeTooth){{el.innerHTML='<div style="font-size:12px;color:#888">انقر سناً أعلاه للبدء</div>';return;}}
  var curTT=(document.getElementById('f_tt')||{{}}).value||'';
  var html='<div style="font-weight:bold;color:#1a6b3c;margin-bottom:6px">السن '+VE_activeTooth+'</div>';
  html+='<div style="font-size:12px;color:#555;margin-bottom:4px">نوع المعالجة:</div><div>';
  VE_TT.forEach(function(t){{html+=VE_chip(t,curTT===t,"VE_setTT('"+VE_esc(t)+"')");}});
  html+='</div><div id="ve_sub" style="margin-top:8px"></div>';
  el.innerHTML=html;
  VE_renderSub(curTT);
}}

function VE_setTT(v){{
  var sel=document.getElementById('f_tt');
  if(sel){{sel.value=v;applyTT(v);}}
  VE_renderPanel();
}}

function VE_renderSub(tt){{
  var sub=document.getElementById('ve_sub');
  if(!sub)return;
  if(tt==='لبية')sub.innerHTML=VE_endoHtml();
  else if(tt==='ترميمي')sub.innerHTML=VE_restoHtml();
  else if(tt==='تيجان')sub.innerHTML=VE_crownHtml();
  else if(tt==='متحركة')sub.innerHTML=VE_colorHtml();
  else sub.innerHTML='';
}}

function VE_endoHtml(){{
  var h='<div style="font-size:12px;color:#555;margin:4px 0">نوع المعالجة اللبية:</div><div>';
  VE_ENDO_TYPES.forEach(function(t){{h+=VE_chip(t,VE_fieldVal('[name="endo_type"]')===t,"VE_setField('[name=\\\\'endo_type\\\\']','"+VE_esc(t)+"');VE_renderPanel();");}});
  h+='</div><div style="font-size:12px;color:#555;margin:8px 0 4px">مرحلة المعالجة:</div><div>';
  VE_ENDO_STAGES.forEach(function(t){{h+=VE_chip(t,VE_fieldVal('[name="endo_stage"]')===t,"VE_setField('[name=\\\\'endo_stage\\\\']','"+VE_esc(t)+"');VE_renderPanel();");}});
  h+='</div><div style="font-size:12px;color:#555;margin:8px 0 4px">الأقنية — انقر لتفعيل القناة:</div>';
  h+='<div style="display:flex;flex-wrap:wrap;gap:4px;margin-bottom:6px">';
  VE_ALL_CANALS.forEach(function(c){{
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
    var on=cb&&cb.checked;
    h+=VE_chip(c,on,"VE_toggleCanal('"+c+"')");
  }});
  h+='</div>';
  h+='<div style="display:flex;flex-direction:column;gap:2px">';
  VE_ALL_CANALS.forEach(function(c){{
    var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
    var on=cb&&cb.checked;
    if(on){{ var cid=c.replace('/','_'); h+=VE_canalRowHtml(cid, c); }}
  }});
  h+='</div>';
  return h;
}}

// ── سطر واحد لكل قناة: الاسم، ثم الدائرة القابلة للسحب (طول/تحضير/قمعية)، ثم حالة القناة (تُختصر بعد الاختيار) ──
var VE_canalStateExpanded = {{}};
function VE_setCanalState(cid, s){{
  VE_setField('[name="cd_'+cid+'_state"]', s);
  VE_canalStateExpanded[cid] = false;
  VE_renderPanel();
}}
function VE_expandCanalState(cid){{
  VE_canalStateExpanded[cid] = true;
  VE_renderPanel();
}}
function VE_canalRowHtml(cid, label){{
  var len=VE_fieldVal('[name="cd_'+cid+'_len"]');
  var prep=VE_fieldVal('[name="cd_'+cid+'_prep"]');
  var taper=VE_fieldVal('[name="cd_'+cid+'_taper"]');
  var curState=VE_fieldVal('[name="cd_'+cid+'_state"]');
  var expanded = curState ? !!VE_canalStateExpanded[cid] : true;
  var color = prep ? (VE_ISO_COLORS[parseInt(prep)]||'#eee') : '#eee';
  var tc = VE_isoTextColor(color);
  var lines = VE_taperLines(taper);
  var lineDeco = lines===0 ? '' : (lines===1
    ? '<div style="width:60%;height:1.5px;background:'+tc+';margin-top:1px"></div>'
    : '<div style="width:60%;height:1.5px;background:'+tc+';margin-top:1px"></div><div style="width:60%;height:1.5px;background:'+tc+';margin-top:1px"></div>');
  var h='<div class="cg-row" style="display:flex;align-items:center;gap:8px;position:relative;padding:3px 0">';
  h+='<div style="min-width:66px;font-size:12px;font-weight:bold;color:#333">'+label+'</div>';
  h+='<div id="cg_wrap_'+cid+'" class="cg-wrap" data-cid="'+cid+'" style="position:relative;width:44px;height:44px;flex-shrink:0">';
  h+='<div id="cg_circle_'+cid+'" class="cg-circle" data-cid="'+cid+'" style="width:44px;height:44px;border-radius:50%;background:'+color+';color:'+tc+';'
    +'border:2px solid #999;display:flex;flex-direction:column;align-items:center;justify-content:center;font-size:11px;font-weight:bold;'
    +'cursor:pointer;user-select:none;touch-action:none">'+(len||'—')+lineDeco+'</div>';
  h+='</div>';
  h+='<div style="flex:1;display:flex;flex-wrap:wrap;gap:4px">';
  if(expanded){{
    VE_CANAL_STATES.forEach(function(s){{
      h+=VE_chip(s, s===curState, "VE_setCanalState('"+cid+"','"+VE_esc(s)+"')");
    }});
  }} else {{
    h+='<span onclick="VE_expandCanalState(\\''+cid+'\\')" style="cursor:pointer;font-size:11px;background:#eef5f1;color:#1a6b3c;'
      +'border:1px solid #1a6b3c;border-radius:12px;padding:3px 10px">'+curState+'</span>';
  }}
  h+='</div>';
  h+='</div>';
  return h;
}}

function VE_toggleCanal(c){{
  var cb=document.querySelector('input[name="canals_present_cb"][value="'+c+'"]');
  if(cb){{cb.checked=!cb.checked;if(typeof updateCanals==='function')updateCanals();}}
  VE_renderPanel();
}}

function VE_restoHtml(){{
  var h='<div style="font-size:12px;color:#555;margin:4px 0">نوع الترميم:</div><div>';
  VE_RESTO_TYPES.forEach(function(t){{h+=VE_chip(t,VE_fieldVal('[name="resto_type"]')===t,"VE_setField('[name=\\\\'resto_type\\\\']','"+VE_esc(t)+"');VE_renderPanel();");}});
  h+='</div><div style="font-size:12px;color:#555;margin:8px 0 4px">صنف الترميم:</div><div>';
  VE_RESTO_CATS.forEach(function(t){{h+=VE_chip(t,VE_fieldVal('[name="resto_category"]')===t,"VE_setField('[name=\\\\'resto_category\\\\']','"+VE_esc(t)+"');VE_renderPanel();");}});
  h+='</div>';
  h+=VE_colorHtml();
  return h;
}}

function VE_crownHtml(){{
  var h='<div style="font-size:12px;color:#555;margin:4px 0">مرحلة التعويض:</div><div>';
  VE_PROS_STAGES.forEach(function(t){{h+=VE_chip(t,VE_fieldVal('[name="prosthetic_stage"]')===t,"VE_setField('[name=\\\\'prosthetic_stage\\\\']','"+VE_esc(t)+"');VE_renderPanel();");}});
  h+='</div><div style="font-size:11px;color:#888;margin-top:4px">التعويض نفسه يُختار من حقل البحث في المخبر أسفل هذا القسم.</div>';
  h+=VE_colorHtml();
  return h;
}}

function VE_colorHtml(){{
  var h='<div style="font-size:12px;color:#555;margin:8px 0 4px">اللون:</div><div>';
  VE_SHADES.forEach(function(s){{h+=VE_chip(s,VE_fieldVal('[name="color"]')===s,"VE_setField('[name=\\\\'color\\\\']','"+s+"');VE_renderPanel();");}});
  h+='</div>';
  return h;
}}

VE_renderMini();
(function(){{var t0=(window.veTeethList?window.veTeethList():[]);if(t0.length){{VE_activeTooth=parseInt(t0[0]);}}VE_renderPanel();VE_renderBigTooth(VE_activeTooth);}})();
VE_renderLabSection();
'''.format(
            tt_json=_jj.dumps(tt_list, ensure_ascii=False),
            lab_prices_json=lab_prices_json,
            endo_types_json=_jj.dumps(endo_types, ensure_ascii=False),
            endo_stages_json=_jj.dumps(endo_stages, ensure_ascii=False),
            canal_states_json=_jj.dumps(canal_states_ve, ensure_ascii=False),
            canal_preps_json=_jj.dumps(canal_preps_ve, ensure_ascii=False),
            canal_lengths_json=_jj.dumps(canal_lengths_ve, ensure_ascii=False),
            canal_tapers_json=_jj.dumps(canal_tapers_ve, ensure_ascii=False),
            all_canals_json=_jj.dumps(all_canals_ve, ensure_ascii=False),
            resto_types_json=_jj.dumps(resto_types, ensure_ascii=False),
            resto_cats_json=_jj.dumps(resto_cats, ensure_ascii=False),
            pros_stages_json=_jj.dumps(pros_stages, ensure_ascii=False),
            shade_json=_jj.dumps(shade_list_ve, ensure_ascii=False),
        ))
        j.append('</script>')

        self.html(self._hp('جلسة', ''.join(h) + ''.join(j)))

    def pg_lab_entry(self, conn, lid, m, e):
        l = conn.execute("SELECT * FROM lab_orders WHERE id=?", (lid,)).fetchone()
        if not l: self.html(self._hp("خطأ", "<div class='card'>الطلب غير موجود</div>")); return
        l = dict(l)
        # Related patient
        pt = conn.execute("SELECT * FROM patients WHERE patient_number=?", (l.get('patient_number'),)).fetchone()
        pt_link = f"<a href='/patients/{pt['id']}' class='btn btn-blue btn-sm'>بطاقة المريض</a>" if pt else ''
        # Related sessions for same patient
        sessions = conn.execute(
            "SELECT * FROM sessions WHERE patient_number=? ORDER BY rowid DESC",
            (l.get('patient_number'),)).fetchall()
        sess_rows = ''.join([
            f"<tr><td>{s['start_datetime'] or ''}</td><td>{s['treatment_type'] or ''}</td>"
            f"<td>{s['tooth_number'] or ''}</td><td>{s['endo_stage'] or s['prosthetic_stage'] or ''}</td>"
            f"<td>{_i(s['total_cost']):,} ل.س</td>"
            f"<td><a href='/sessions/{s['id']}' class='btn btn-blue btn-sm'>عرض</a> "
            f"<a href='/sessions/{s['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a></td></tr>"
            for s in sessions
        ]) or "<tr><td colspan='6' style='text-align:center;color:#999;padding:12px'>لا توجد جلسات</td></tr>"
        # Other lab orders for same patient
        other_labs = conn.execute(
            "SELECT * FROM lab_orders WHERE patient_number=? AND id!=? ORDER BY rowid DESC",
            (l.get('patient_number'), lid)).fetchall()
        other_rows = ''.join([
            f"<tr><td>{o['send_date'] or ''}</td><td>{o['lab_name'] or ''}</td>"
            f"<td>{o['work_type'] or ''}</td><td>{o['tooth_number'] or ''}</td>"
            f"<td>{o['total_price'] or 0}$</td>"
            f"<td><a href='/lab/{o['id']}' class='btn btn-blue btn-sm'>عرض</a></td></tr>"
            for o in other_labs
        ]) or "<tr><td colspan='6' style='text-align:center;color:#999;padding:12px'>لا توجد طلبات أخرى</td></tr>"

        remaining = round(_n(l.get('total_price')) - _n(l.get('paid')), 2)
        rem_color = 'red' if remaining > 0 else 'green'

        h = []
        h.append(f'''<div class="card">
        <h2>طلب مخبر — {l.get("work_type") or ""} <span>
          <a href="/lab/{lid}/edit" class="btn btn-gray btn-sm">تعديل</a> <a href="/lab/{lid}/duplicate" class="btn btn-blue btn-sm">نسخ</a>
          <button class="btn btn-red btn-sm"
           onclick="if(confirm('حذف هذا الطلب نهائياً؟')){{fetch('/api/delete_lab',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:{lid}}})}}).then(()=>location.href='/lab')}}">حذف</button>
          {pt_link}
        </span></h2>
        <div class="form-row three">
          <div><label>المريض</label><div class="val-display">{l.get("patient_label") or "—"}</div></div>
          <div><label>المخبر</label><div class="val-display">{l.get("lab_name") or "—"}</div></div>
          <div><label>نوع العمل</label><div class="val-display" style="font-weight:bold;color:#1a6b3c">{l.get("work_type") or "—"}</div></div>
        </div>
        <div class="form-row three">
          <div><label>رقم السن</label><div class="val-display">{l.get("tooth_number") or "—"}</div></div>
          <div><label>عدد القطع</label><div class="val-display">{l.get("pieces_count") or "—"}</div></div>
          <div><label>تاريخ الإرسال</label><div class="val-display">{l.get("send_date") or "—"}</div></div>
        </div>
        <div class="form-row three" style="margin-top:12px">
          <div><label>السعر الإجمالي</label><div class="val-display" style="font-weight:bold">{l.get("total_price") or 0}$</div></div>
          <div><label>المدفوع</label><div class="val-display" style="color:green;font-weight:bold">{l.get("paid") or 0}$</div></div>
          <div><label>الباقي</label><div class="val-display" style="color:{rem_color};font-weight:bold">{remaining}$</div></div>
        </div>
        </div>''')

        h.append(f'''<div class="card"><h2>جلسات المريض ({len(sessions)})
          <a href="/sessions/new?pnum={l.get("patient_number","")}" class="btn btn-green btn-sm">+ جلسة جديدة</a></h2>
          <table><tr><th>التاريخ</th><th>المعالجة</th><th>السن</th><th>المرحلة</th><th>التكلفة</th><th></th></tr>
          {sess_rows}</table></div>''')

        if other_labs:
            h.append(f'''<div class="card"><h2>طلبات مخبر أخرى للمريض ({len(other_labs)})</h2>
              <table><tr><th>الإرسال</th><th>المخبر</th><th>العمل</th><th>السن</th><th>السعر</th><th></th></tr>
              {other_rows}</table></div>''')

        self.html(self._hp("طلب مخبر", '\n'.join(h)))

    def pg_lab(self, conn, search, m, e):
        from urllib.parse import parse_qs, urlparse as _up
        qs2 = parse_qs(_up(self.path).query)
        qg  = lambda k: unquote(qs2.get(k, [''])[0])
        f_features = qg('features')
        f_lab_id = qg('lab_id')
        conditions, values = [], []
        if f_lab_id:
            conditions.append('lab_id=?'); values.append(f_lab_id)
        if search:
            conditions.append("(patient_label LIKE ? OR lab_name LIKE ? OR work_type LIKE ? OR features LIKE ?)")
            values += [f'%{search}%']*4
        if f_features:
            conditions.append("features LIKE ?"); values.append(f'%{f_features}%')
        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''
        rows = conn.execute(f"SELECT * FROM lab_orders {where} ORDER BY rowid DESC", values).fetchall()
        ta = sum(_n(r['total_price']) for r in rows)
        pa = sum(_n(r['paid']) for r in rows)
        feat_rows = conn.execute("SELECT DISTINCT features FROM lab_orders WHERE features IS NOT NULL AND features!='' ORDER BY features").fetchall()
        feat_dl = ''.join(f'<option value="{r["features"]}">' for r in feat_rows)
        lab_filter_options = ''.join('<option value="%s" %s>%s</option>' % (r['id'], 'selected' if str(r['id']) == f_lab_id else '', _html.escape(r['name'])) for r in conn.execute("SELECT id,name FROM lab_accounts ORDER BY COALESCE(sort_order,0),name").fetchall())
        filter_html = (
            f'<div style="display:flex;gap:8px;margin-bottom:10px;flex-wrap:wrap">'
            f'<form method="GET" action="/lab"><select name="lab_id" onchange="this.form.submit()"><option value="">كل حسابات المخابر</option>{lab_filter_options}</select></form>'
            f'<input type="text" id="feat_f" list="lab_feat_dl" value="{f_features}" placeholder="فلتر بالسمة..." style="padding:6px;border:1px solid #ccc;border-radius:4px;font-size:13px;width:180px">'
            f'<datalist id="lab_feat_dl">{feat_dl}</datalist>'
            f'<button onclick="location=\'/lab?features=\'+encodeURIComponent(document.getElementById(\'feat_f\').value)+(document.getElementById(\'s\').value?\'&search=\'+encodeURIComponent(document.getElementById(\'s\').value):\'\')" class="btn btn-gray btn-sm">فلتر</button>'
            f'<a href="/lab" class="btn btn-gray btn-sm">إعادة</a>'
            f'</div>'
        )
        tr = ''.join(['<tr style="cursor:pointer" onclick="location=\'/lab/'+str(l['id'])+'\'"><td>'+(l['send_date'] or '')+'</td><td>'+(l['patient_label'] or '')+'</td><td>'+(l['lab_name'] or '')+'</td><td>'+(l['work_type'] or '')+'</td><td>'+str(l['tooth_number'] or '')+'</td><td>'+(l['features'] or '')+'</td><td>'+str(round(_n(l['total_price']),2))+'$</td><td>'+str(round(_n(l['paid']),2))+'$</td><td><span class="badge '+('badge-red' if _n(l['total_price'])>_n(l['paid']) else 'badge-green')+'">'+str(round(_n(l['total_price'])-_n(l['paid']),2))+'$</span></td><td><a href="/lab/'+str(l['id'])+'" class="btn btn-blue btn-sm" onclick="event.stopPropagation()">عرض</a></td></tr>' for l in rows])
        self.html(self._hp("المخبر", f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>إجماليات المخبر <small style="font-size:11px;color:#888">({'النتائج المصفاة' if (search or f_features or f_lab_id) else 'الكل'})</small></h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{ta:.2f}</div><div class="lbl">إجمالي السعر ($)</div></div>
            <div class="fin-item"><div class="val" style="color:green">{pa:.2f}</div><div class="lbl">إجمالي المدفوع ($)</div></div>
            <div class="fin-item"><div class="val" style="color:red">{ta-pa:.2f}</div><div class="lbl">إجمالي المتبقي ($)</div></div>
          </div></div>
        <div class="card"><h2>أعمال المخبر ({len(rows)}) <span><a href='/lab/new' class='btn btn-green btn-sm'>+ طلب</a> <a href='/lab/pricelist' class='btn btn-blue btn-sm'>نشرة الأسعار</a> <a href='/labs/accounts' class='btn btn-gray btn-sm'>حسابات المخابر</a></span></h2>
        <div class="search-bar"><input type="text" id="s" placeholder="بحث..." value="{search}" oninput="debounceSearch(this,'/lab')" onkeydown="if(event.key=='Enter')location='/lab?search='+encodeURIComponent(this.value)">
        <button class="btn btn-green" onclick="location='/lab?search='+encodeURIComponent(document.getElementById('s').value)">بحث</button></div>
        {filter_html}
        <table><tr><th>الإرسال</th><th>المريض</th><th>المخبر</th><th>العمل</th><th>السن</th><th>السمات</th><th>السعر</th><th>المدفوع</th><th>الباقي</th><th></th></tr>
        {tr or "<tr><td colspan='10' style='text-align:center;color:#999;padding:20px'>لا توجد أعمال</td></tr>"}
        </table></div>"""))

    def pg_lab_form(self, conn, popup=False, init_pnum='', init_tooth='', lab_id=None, duplicate=False):
        import json as _j
        pts = conn.execute("SELECT * FROM patients ORDER BY patient_number DESC").fetchall()
        pts_json = _j.dumps([{
            "v": f"{p['patient_number']} {p['first_name']} {(p['family_name'] or '')}".strip(),
            "n": f"{p['first_name']} {(p['family_name'] or '')}".strip(),
            "pnum": p['patient_number']
        } for p in pts], ensure_ascii=False)
        # Pre-fill if editing an existing lab entry.
        lab = {}
        if lab_id:
            row = conn.execute("SELECT * FROM lab_orders WHERE id=?", (lab_id,)).fetchone()
            if row: lab = dict(row)
            if not init_pnum and lab.get('patient_number'):
                init_pnum = str(lab['patient_number'])
            if not init_tooth and lab.get('tooth_number'):
                init_tooth = str(lab['tooth_number'])

        lab_accounts = conn.execute("SELECT * FROM lab_accounts ORDER BY COALESCE(sort_order,0), name").fetchall()
        current_lab_id = str(lab.get('lab_id') or '') if lab_id else ''
        if not current_lab_id and not lab_id and lab_accounts:
            current_lab_id = str(lab_accounts[0]['id'])
        if not current_lab_id and lab.get('lab_name'):
            _la = conn.execute("SELECT id FROM lab_accounts WHERE name=?", (lab.get('lab_name'),)).fetchone()
            current_lab_id = str(_la['id']) if _la else ''
        pl = conn.execute("SELECT * FROM lab_pricelist WHERE lab_id=? ORDER BY work_name", (int(current_lab_id) if current_lab_id.isdigit() else -1,)).fetchall()
        prices_json = _j.dumps({r['work_name']: float(r['cost_usd'] or 0) for r in pl}, ensure_ascii=False)
        lab_opts = ''.join('<option value="%s" %s>%s</option>' % (r['id'], 'selected' if str(r['id'])==current_lab_id else '', r['name']) for r in lab_accounts)
        def lv(k): return str(lab.get(k,'') or '')
        init_label = ''
        if init_pnum:
            pr = conn.execute("SELECT * FROM patients WHERE patient_number=?", (init_pnum,)).fetchone()
            if pr:
                init_label = f"{pr['patient_number']} {pr['first_name']} {pr['family_name'] or ''}".strip()
        init_label_safe = init_label.replace('"', '&quot;')
        back = 'window.close()' if popup else '/lab'
        form_title = 'تعديل طلب مخبر' if lab_id else 'إضافة طلب مخبر جديد'
        css = (
            '<style>'
            '.pt-sw{position:relative;display:flex;gap:4px}'
            '.pt-sw input{flex:1}'
            '#lpt_dd{position:absolute;top:100%;right:0;left:0;background:white;border:1px solid #ccc;'
            'border-radius:6px;z-index:200;max-height:200px;overflow-y:auto;display:none;'
            'box-shadow:0 4px 12px rgba(0,0,0,.15)}'
            '#lpt_dd div{padding:8px 10px;cursor:pointer;font-size:13px;border-bottom:1px solid #f0f4f0}'
            '#lpt_dd div:hover{background:#e8f5ee}'
            '</style>'
        )
        body = (
            css +
            '<div class="card">'
            '<h2>'+form_title+'</h2>'
            '<form id="mainForm" method="POST" action="/lab/save">'
            + ('<input type="hidden" name="popup" value="1">' if popup else f'<input type="hidden" name="return_to" value="{self._referer_path()}">')
            + (f'<input type="hidden" name="id" value="{lab_id}">' if lab_id else '') +
            '<div class="form-row">'
            '<div><label>المريض</label>'
            '<div class="pt-sw">'
            f'<input type="text" id="lpt_s" placeholder="ابحث باسم أو رقم..." value="{init_label_safe}" autocomplete="off">'
            '<div id="lpt_dd"></div>'
            '</div>'
            f'<input type="hidden" name="patient_label" id="lpt_val" value="{init_label_safe}">'
            '</div>'
            f'<div><label>حساب المخبر</label><select name="lab_id" id="lab_account_select" required onchange="loadLabPrices(this.value)"><option value="">اختر المخبر</option>{lab_opts}</select><input type="hidden" name="lab_name" id="lab_name_hidden" value="{lv("lab_name")}"></div>'
            '</div>'
            '<div class="form-row three">'
            '<div><label>نوع العمل</label>'
            f'<input name="work_type" id="f_wt" list="dl_wt" autocomplete="off" value="{lv("work_type")}" oninput="autoPrice(this.value)">'
            '<datalist id="dl_wt">'
            + ''.join(f'<option value="{r["work_name"]}">' for r in pl) +
            '</datalist>'
            '</div>'
            '<div><label>رقم السن</label>'
            '<div id="ltags" style="display:flex;flex-wrap:wrap;gap:4px;padding:4px 6px;'
            'border:1px solid #ccc;border-radius:6px;min-height:38px;align-items:center;background:white">'
            + ''.join(
                '<span class="lttag" data-n="{n}" style="background:#1a6b3c;color:white;'
                'border-radius:4px;padding:2px 8px;font-size:13px;cursor:pointer;margin:2px">{n} x</span>'.format(n=t.strip())
                for t in (lv('tooth_number') or init_tooth or '').split(',') if t.strip()
            ) +
            '<input type="number" id="ltooth_inp" min="1" max="48" placeholder="رقم ثم Enter..." style="border:none;outline:none;width:110px;font-size:14px">'
            '</div>'
            + '<input type="hidden" name="tooth_number" id="f_lth" value="'
            + (lv('tooth_number') or init_tooth or '') + '">'
            + '</div>'
            '<div><label>عدد القطع</label>'
            f'<input name="pieces_count" id="f_lpc" type="number" value="{lv("pieces_count") or 1}" oninput="updateLabPrice()"></div>'
            '</div>'
            '<div class="form-row three">'
            f'<div><label>تاريخ الإرسال</label><input name="send_date" type="date" value="{date.today().isoformat()}"></div>'
            f'<div><label>السعر ($)</label><input name="total_price" id="f_lpr" type="number" step="0.01" value="{lv("total_price")}"></div>'
            f'<div><label>المدفوع ($)</label><input name="paid" type="number" step="0.01" value="{lv("paid") or "0"}"></div>'
            '</div>'
        )
        script = (
            '<script>'
            f'var LPT={pts_json};'
            f'var PRICES={prices_json};'
            "function loadLabPrices(id){fetch('/api/lab_prices',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({lab_id:id})}).then(r=>r.json()).then(d=>{PRICES=d.prices||{};var w=document.getElementById('f_wt');if(w)autoPrice(w.value);});var sel=document.getElementById('lab_account_select');var opt=sel&&sel.options[sel.selectedIndex];var hn=document.getElementById('lab_name_hidden');if(hn)hn.value=opt?opt.text:'';}"
            'function filterLPt(q){'
            'var dd=document.getElementById("lpt_dd");if(!dd)return;'
            'var ql=q.trim().toLowerCase();'
            'var matched=[];'
            'for(var i=0;i<LPT.length&&matched.length<20;i++){'
            'var p=LPT[i];'
            'if(!ql||p.n.toLowerCase().includes(ql)||String(p.v.split(" ")[0]).startsWith(ql))'
            'matched.push(p);}'
            'if(!matched.length){dd.style.display="none";return;}'
            'dd.innerHTML="";'
            'matched.forEach(function(p){'
            'var el=document.createElement("div");el.textContent=p.v;'
            'el.addEventListener("click",function(){'
            'document.getElementById("lpt_s").value=p.v;'
            'document.getElementById("lpt_val").value=p.v;'
            'dd.style.display="none";});'
            'dd.appendChild(el);});'
            'dd.style.display="block";}'
            'var ls=document.getElementById("lpt_s");'
            'if(ls){'
            'ls.addEventListener("input",function(){filterLPt(this.value);document.getElementById("lpt_val").value=this.value;});'
            'ls.addEventListener("focus",function(){filterLPt(this.value);});}'
            'document.addEventListener("click",function(e){'
            'var d=document.getElementById("lpt_dd");'
            'if(d&&e.target.id!=="lpt_s"&&!d.contains(e.target))d.style.display="none";});'
            'function autoPrice(wt){'
            'var p=PRICES[wt];'
            'if(p===undefined)return;'
            'var n=1;try{n=parseFloat(document.getElementById("f_lpc").value)||1;}catch(x){}'
            'var el=document.getElementById("f_lpr");if(el)el.value=Math.round(p*n*100)/100;}'
            'function updateLabPrice(){var w=document.getElementById("f_wt");if(w&&PRICES[w.value]!==undefined)autoPrice(w.value);}'
            + (f'filterLPt("{init_label_safe}");' if init_label_safe else '') +
            '(function(){'
            'var wrap=document.getElementById("ltags");'
            'var inp=document.getElementById("ltooth_inp");'
            'var hid=document.getElementById("f_lth");'
            'if(!wrap||!inp)return;'
            'function teeth(){return Array.from(wrap.querySelectorAll(".lttag")).map(function(t){return t.dataset.n;});}'
            'function sync(){hid.value=teeth().join(",");}'
            'function addT(n){n=parseInt(n);if(!n||n<1||n>48)return;'
            'if(teeth().indexOf(String(n))!==-1)return;'
            'var tag=document.createElement("span");'
            'tag.className="lttag";tag.dataset.n=n;tag.textContent=n+" x";'
            'tag.style.cssText="background:#1a6b3c;color:white;border-radius:4px;padding:2px 8px;font-size:13px;cursor:pointer;margin:2px";'
            'tag.addEventListener("click",function(){this.remove();sync();});'
            'wrap.insertBefore(tag,inp);inp.value="";sync();}'
            'inp.addEventListener("keydown",function(e){if(e.key==="Enter"){e.preventDefault();addT(this.value);}});'
            'inp.addEventListener("blur",function(){if(this.value.trim())addT(this.value);});'
            'wrap.querySelectorAll(".lttag").forEach(function(tag){tag.addEventListener("click",function(){this.remove();sync();});});'
            '})();'
            "document.addEventListener('DOMContentLoaded',function(){if(typeof initTagChips==='function')initTagChips('lab_feat_tags','lab_feat_input','lab_f_features');});"
            '</script>'
        )
        # Add features + photo_tag fields to lab body
        lab_feat_sug = conn.execute("SELECT DISTINCT features FROM lab_orders WHERE features IS NOT NULL AND features!='' ORDER BY features").fetchall()
        lab_ph_sug   = conn.execute("SELECT DISTINCT photo_tag FROM lab_orders WHERE photo_tag IS NOT NULL AND photo_tag!='' ORDER BY photo_tag").fetchall()
        lab_feat_dl  = ''.join(f'<option value="{r["features"]}">' for r in lab_feat_sug)
        lab_ph_dl    = ''.join(f'<option value="{r["photo_tag"]}">' for r in lab_ph_sug)
        lv2 = lambda k: (dict(conn.execute("SELECT * FROM lab_orders WHERE id=?", (lab_id,)).fetchone()) if lab_id else {}).get(k, '') or ''
        extra_fields = (
            f'<datalist id="dl_lab_feat">{lab_feat_dl}</datalist>'
            f'<datalist id="dl_lab_ph">{lab_ph_dl}</datalist>'
            f'<div class="form-row"><div><label>سمات <small style="color:#888;font-weight:normal">(اكتب ثم Enter)</small></label>'
            f'<div id="lab_feat_tags" style="display:flex;flex-wrap:wrap;gap:4px;padding:4px 6px;'
            f'border:1px solid #ccc;border-radius:6px;align-items:center;min-height:38px">'
            f'<input type="text" id="lab_feat_input" list="dl_lab_feat" placeholder="سمة ثم Enter..." '
            f'style="border:none;outline:none;flex:1;min-width:90px;font-size:13px;padding:4px"></div>'
            f'<input type="hidden" name="features" id="lab_f_features" value="{lv2("features")}"></div></div>'
            f'<div class="form-row"><div><label>وسم الصورة</label>'
            f'<input name="photo_tag" list="dl_lab_ph" value="{lv2("photo_tag")}" placeholder="مثال: قبل، بعد، أشعة..."></div></div>'
            '<br><label style="display:flex;align-items:center;gap:6px;margin:8px 0"><input type="checkbox" name="send_lab_sms" value="1" style="width:auto"> 📱 إرسال تفاصيل العمل للمخبر عند الحفظ</label><button type="submit" class="btn btn-green">💾 حفظ</button>'
            + (f'<button type="button" class="btn btn-gray" style="margin-right:8px" onclick="{back}">إلغاء</button>' if popup
               else '<a href="/lab" class="btn btn-gray" style="margin-right:8px">إلغاء</a>') +
            '</form></div>'
        )
        body = body + extra_fields
        self.html(self._hp("طلب مخبر", body + script))

    def pg_sms_templates(self, conn, m='', e=''):
        if self._role() != 'admin':
            self.html(self._hp('غير مصرح', "<div class='card'>غير مصرح</div>"),403); return
        specs = [
            ('payment','رسالة دفعة المريض','تم استلام دفعة بقيمة {amount} ل.س من المريض {patient_name}. المتبقي {patient_balance} ل.س.','patient_name patient_first_name patient_family_name patient_number patient_phone amount payment_date patient_total_cost patient_total_paid patient_balance tooth_number teeth_count treatment_type doctor_name doctor_phone session_id session_cost amount_paid session_balance appointment_date appointment_time clinic_name'),
            ('patient_appointment','موعد المريض','{verb}: {patient_name}، موعدك يوم {date_time} لدى {doctor_name}. السن {tooth_number}، العلاج {treatment_type}.','verb patient_name patient_first_name patient_family_name patient_number patient_phone date_time appointment_date appointment_time doctor_name doctor_phone tooth_number teeth_count treatment_type session_cost amount_paid session_balance patient_balance duration next_appointment session_id clinic_name'),
            ('doctor_appointment','موعد الطبيب الفردي','{verb}: لديك موعد مع المريض {patient_name} يوم {date_time}، السن {tooth_number}، العلاج {treatment_type}، المدة {duration} دقيقة.','verb patient_name patient_number patient_phone date_time appointment_date appointment_time doctor_name doctor_phone tooth_number teeth_count treatment_type session_cost amount_paid session_balance patient_balance duration next_appointment session_id clinic_name'),
            ('doctor_daily','جدول مواعيد الطبيب اليومي','تذكير: مواعيدك اليوم {date_time}: {details} — عدد المواعيد {appointment_count}.','doctor_name date_time appointment_count details clinic_name'),
            ('lab','حساب المخبر','يوجد عمل جديد: {work_type} — المريض {patient_name} — السن {tooth_number} — السعر {price}$ — المدفوع {paid}$ — المتبقي {lab_balance}$.','work_type patient_name patient_first_name patient_family_name patient_number patient_phone tooth_number teeth_count pieces_count lab_name lab_phone price paid lab_balance lab_total_amount lab_total_paid order_balance patient_balance send_date lab_order_id session_id clinic_name'),
            ('doctor_commission_withdrawal','إشعار سحب حصة الطبيب','تم سحب مبلغ {amount} ل.س من حساب الطبيب {doctor_name}. الرصيد المتبقي {doctor_balance} ل.س. التاريخ {date}.','doctor_name amount doctor_balance date description clinic_name'),
            ('accounting_commission_withdrawal','إشعار مسؤول الحسابات بسحب حصة طبيب','تم سحب مبلغ {amount} ل.س من حصة الطبيب {doctor_name}. الرصيد المتبقي {doctor_balance} ل.س. بواسطة {created_by} بتاريخ {date}.','doctor_name amount doctor_balance date description created_by clinic_name')]
        all_vars = sorted(set(v for _,_,_,vv in specs for v in vv.split()))
        fields=[]
        for key,label,default,vars_ in specs:
            val=self._get_setting(conn,'sms_template_'+key,default)
            chips=''.join(f"<button type='button' class='btn btn-gray btn-sm sms-var' data-var='{{{v}}}' onclick=\"insertSmsVar(&quot;sms_tpl_{key}&quot;,&quot;{{{v}}}&quot;)\" style='margin:3px'>{_html.escape(v)}</button>" for v in vars_.split())
            fields.append(f"<div style='margin-bottom:18px;border-bottom:1px solid #eee;padding-bottom:12px'><label>{label}</label><textarea id='sms_tpl_{key}' name='template_{key}' rows='3' style='width:100%;direction:rtl'>{_html.escape(val)}</textarea><div style='margin-top:6px'><small style='color:#777'>انقر على المتغير لإدراجه عند موضع المؤشر:</small><div style='display:flex;flex-wrap:wrap;gap:2px'>{chips}</div></div></div>")
        script="""<script>
        function insertSmsVar(id, token){
          var el=document.getElementById(id); if(!el)return;
          var a=(typeof el.selectionStart==='number')?el.selectionStart:el.value.length;
          var b=(typeof el.selectionEnd==='number')?el.selectionEnd:a;
          el.value=el.value.substring(0,a)+token+el.value.substring(b);
          var pos=a+token.length; el.focus();
          if(el.setSelectionRange)el.setSelectionRange(pos,pos);
        }
        </script>"""
        body=f"{al(m)}{al(e,'error')}<div class='card'><h2>قوالب رسائل SMS</h2><p>انقر على مربع المتغير لإدراجه في مكان المؤشر داخل نص الرسالة. المتغيرات التي لا تتوفر بياناتها في نوع الرسالة تُترك فارغة.</p><form method='POST' action='/settings/sms_templates/save'>{''.join(fields)}<button class='btn btn-green'>حفظ القوالب</button></form></div>{script}"
        self.html(self._hp('قوالب SMS',body))

    def pg_lab_accounts(self, conn, m='', e=''):
        if self._role() != 'admin':
            self.html(self._hp('غير مصرح', "<div class='card'>غير مصرح</div>"),403); return
        rows=conn.execute("SELECT * FROM lab_accounts ORDER BY COALESCE(sort_order,0),name").fetchall()
        others=''.join(f"<option value='{r['id']}'>{_html.escape(r['name'])}</option>" for r in rows)
        cards=[]
        for r in rows:
            cards.append(f"""<div class='card'><form method='POST' action='/labs/accounts/save'>
              <input type='hidden' name='id' value='{r['id']}'><div class='form-row three'>
              <div><label>اسم المخبر</label><input name='name' value='{_html.escape(r['name'])}' required></div>
              <div><label>رقم الهاتف المخصص</label><input name='phone' value='{_html.escape(r['phone'] or '')}'></div>
              <div><label>الترتيب (الأصغر أولاً، والأول افتراضياً)</label><input type='number' name='sort_order' value='{int(r['sort_order'] or 0)}'></div></div>
              <button class='btn btn-green btn-sm'>حفظ</button> <a class='btn btn-blue btn-sm' href='/lab/pricelist?lab_id={r['id']}'>نشرة الأسعار</a>
              <button type='button' class='btn btn-orange btn-sm' onclick="mergeLab({r['id']},'{_html.escape(r['name'])}')">دمج الحساب</button>
              <button type='button' class='btn btn-red btn-sm' onclick="deleteLabAccount({r['id']},'{_html.escape(r['name'])}')">إزالة</button></form></div>""")
        body=f"""{al(m)}{al(e,'error')}<div class='card'><h2>إضافة حساب مخبر</h2><form method='POST' action='/labs/accounts/save' class='form-row'>
        <div><label>اسم المخبر</label><input name='name' required></div><div><label>رقم الهاتف</label><input name='phone'></div><div><label>الترتيب</label><input type='number' name='sort_order' value='0'></div><div style='display:flex;align-items:flex-end'><button class='btn btn-green'>إضافة</button></div></form></div>
        {''.join(cards) or '<div class="card">لا توجد حسابات مخابر بعد</div>'}
        <div class='modal' id='mergeLabModal'><div class='modal-box'><h3>دمج حساب مخبر</h3><input type='hidden' id='mergeSource'><label>دمج الحساب في</label><select id='mergeTarget'>{others}</select><p style='font-size:12px;color:#777'>ستُنقل جميع الأعمال إلى الحساب المحدد. عند تعارض اسم عمل في نشرتي الأسعار، سيُحتفظ بسعر الحساب المستهدف.</p><button class='btn btn-orange' onclick='confirmMergeLab()'>تنفيذ الدمج</button> <button class='btn btn-gray' onclick="document.getElementById('mergeLabModal').style.display='none'">إلغاء</button></div></div>
        <script>
        function mergeLab(id,name){{document.getElementById('mergeSource').value=id;var s=document.getElementById('mergeTarget');Array.from(s.options).forEach(o=>o.disabled=o.value==id);s.value=Array.from(s.options).find(o=>!o.disabled)?.value||'';document.getElementById('mergeLabModal').style.display='flex';}}
        function confirmMergeLab(){{var id=document.getElementById('mergeSource').value,target=document.getElementById('mergeTarget').value;if(!target)return alert('اختر الحساب المستهدف');if(!confirm('سيتم نقل الأعمال ودمج الأسعار وحذف الحساب المصدر. متابعة؟'))return;fetch('/api/lab_account_action',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id,target_id:target,action:'merge'}})}}).then(r=>r.json()).then(d=>{{if(d.ok)location.reload();else alert(d.error||'تعذر الدمج');}});}}
        function deleteLabAccount(id,name){{if(!confirm('إزالة حساب '+name+'؟ لا يمكن إزالة حساب مرتبط بأعمال؛ استخدم الدمج أولاً.'))return;fetch('/api/lab_account_action',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id,action:'delete'}})}}).then(r=>r.json()).then(d=>{{if(d.ok)location.reload();else alert(d.error||'تعذر الحذف');}});}}
        </script>"""
        self.html(self._hp('حسابات المخابر',body))

    def pg_lab_pricelist(self, conn, m='', e=''):
        from urllib.parse import parse_qs, urlparse as _up
        qs = parse_qs(_up(self.path).query)
        labs = conn.execute("SELECT * FROM lab_accounts ORDER BY COALESCE(sort_order,0), name").fetchall()
        lab_id = str(qs.get('lab_id',[''])[0])
        if not lab_id and labs: lab_id = str(labs[0]['id'])
        lab = conn.execute("SELECT * FROM lab_accounts WHERE id=?", (lab_id,)).fetchone() if lab_id else None
        rows = conn.execute("SELECT * FROM lab_pricelist WHERE lab_id=? ORDER BY work_name", (lab_id or -1,)).fetchall()
        tr = ''.join('<tr><td>{}</td><td>{} $</td><td><button onclick="editPrice({}, {}, {})" class="btn btn-gray btn-sm">تعديل</button> <button onclick="delPrice({}, {})" class="btn btn-red btn-sm">حذف</button></td></tr>'.format(_html.escape(str(r['work_name'])), r['cost_usd'] or 0, r['id'], json.dumps(str(r['work_name']), ensure_ascii=False), r['cost_usd'] or 0, r['id'], json.dumps(str(r['work_name']), ensure_ascii=False)) for r in rows)
        lab_opts = ''.join(f"<option value='{r['id']}' {'selected' if str(r['id'])==lab_id else ''}>{r['name']}</option>" for r in labs)
        self.html(self._hp("نشرة الأسعار", f"""{al(m)}{al(e,'error')}
        <div class='card'><h2>نشرة أسعار المخبر</h2><form method='GET' action='/lab/pricelist'><select name='lab_id' onchange='this.form.submit()'>{lab_opts}</select></form>
        <p style='margin:8px 0'>الحساب المحدد: <b>{lab['name'] if lab else '—'}</b></p>
        <button onclick="editPrice(0,'',0)" class='btn btn-green btn-sm'>+ إضافة</button>
        <table><tr><th>نوع العمل</th><th>التكلفة (USD)</th><th></th></tr>{tr}</table></div>
        <div class='modal' id='priceModal'><div class='modal-box'><h3 id='priceMTitle'>إضافة / تعديل سعر</h3>
        <form method='POST' action='/lab/pricelist/save'><input type='hidden' name='id' id='price_id'><input type='hidden' name='lab_id' value='{lab_id}'>
        <div style='margin-bottom:10px'><label>نوع العمل</label><input name='work_name' id='price_name' required></div>
        <div style='margin-bottom:10px'><label>التكلفة ($)</label><input name='cost_usd' id='price_cost' type='number' step='0.01'></div>
        <div class='modal-btns'><button type='submit' class='btn btn-green'>💾 حفظ</button><button type='button' class='btn btn-gray' onclick="document.getElementById('priceModal').style.display='none'">إلغاء</button></div></form></div></div>
        <script>function editPrice(id,name,cost){{document.getElementById('price_id').value=id||'';document.getElementById('price_name').value=name||'';document.getElementById('price_cost').value=cost||'';document.getElementById('priceModal').style.display='flex';}}
        function delPrice(id,name){{if(confirm('حذف '+name+'؟'))fetch('/api/delete_price',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id}})}}).then(()=>location.reload());}}</script>"""))

    def pg_calendar(self, conn, year_s='', month_s=''):
        import calendar as cal_mod
        from urllib.parse import parse_qs, urlparse as _up2
        qs2 = parse_qs(_up2(self.path).query)
        clinic_filter_raw = qs2.get('clinic', ['1'])[0]
        try: clinic_filter = int(unquote(clinic_filter_raw))
        except: clinic_filter = 1
        selected_date = unquote(qs2.get('date', [''])[0])
        today = date.today()
        try: year = int(year_s) if year_s else today.year
        except: year = today.year
        try: month = int(month_s) if month_s else today.month
        except: month = today.month
        if month < 1: month = 12; year -= 1
        if month > 12: month = 1; year += 1
        # Sync year/month from selected_date ONLY when no explicit year/month params given
        # (i.e. first load) — so the prev/next arrows are not overridden by the date param
        if selected_date and not year_s and not month_s:
            try:
                _sd = date.fromisoformat(selected_date)
                year = _sd.year; month = _sd.month
            except: pass
        # When changing month via arrows, reset selected_date to first day of new month
        # unless the selected_date is already in the new month
        if selected_date and (year_s or month_s):
            try:
                _sd = date.fromisoformat(selected_date)
                if _sd.year != year or _sd.month != month:
                    selected_date = '%d-%02d-01' % (year, month)
            except:
                selected_date = '%d-%02d-01' % (year, month)
        prev_m = month - 1 if month > 1 else 12
        prev_y = year if month > 1 else year - 1
        next_m = month + 1 if month < 12 else 1
        next_y = year if month < 12 else year + 1
        month_str = '%d-%02d' % (year, month)

        # Fetch sessions for this month + clinic, joined with patient phone/name
        sessions = conn.execute(
            "SELECT s.*, p.phone, p.first_name, p.family_name, d.phone AS doctor_phone "
            "FROM sessions s LEFT JOIN patients p ON p.patient_number = s.patient_number "
            "LEFT JOIN doctors d ON d.name=s.referring_doctor "
            "WHERE s.start_datetime LIKE ? "
            "AND (s.clinic_number = ? OR s.clinic_number IS NULL) "
            "ORDER BY s.start_datetime",
            ('%' + month_str + '%', clinic_filter)).fetchall()

        # Group by day number
        day_sessions = {}
        for s in sessions:
            dt_str = s['start_datetime'] or ''
            try: d2 = int(dt_str[8:10])
            except: continue
            if d2 not in day_sessions: day_sessions[d2] = []
            day_sessions[d2].append(s)

        AR_MONTHS = ['','يناير','فبراير','مارس','أبريل','مايو','يونيو',
                     'يوليو','أغسطس','سبتمبر','أكتوبر','نوفمبر','ديسمبر']
        AR_DAYS = ['الأحد','الإثنين','الثلاثاء','الأربعاء','الخميس','الجمعة','السبت']

        # Build calendar grid
        import calendar as _cal
        first_day = date(year, month, 1)
        start_dow = (first_day.weekday() + 1) % 7   # Sun=0
        days_in_month = _cal.monthrange(year, month)[1]

        # Default selected date
        if not selected_date:
            if year == today.year and month == today.month:
                selected_date = today.isoformat()
            else:
                selected_date = '%d-%02d-01' % (year, month)

        header_cells = ''.join(
            "<div style='text-align:center;font-weight:bold;color:#1a6b3c;"
            "font-size:12px;padding:4px'>%s</div>" % d for d in AR_DAYS)
        cells = '<div></div>' * start_dow
        for day in range(1, days_in_month + 1):
            date_str = '%d-%02d-%02d' % (year, month, day)
            is_today    = (year == today.year and month == today.month and day == today.day)
            is_selected = (date_str == selected_date)
            has_s   = day in day_sessions
            s_count = len(day_sessions.get(day, []))
            dot  = "<span class='session-dot'>%d</span>" % s_count if has_s else ''
            if is_selected: border = '2px solid #e67e22'; bg = '#fff8f0'
            elif is_today:  border = '2px solid #1a6b3c'; bg = 'white'
            elif has_s:     border = '1px solid #e8f5ee'; bg = '#d4edda'
            else:           border = '1px solid #e8f5ee'; bg = 'white'
            nav_url = "/calendar?year=%d&month=%d&clinic=%d&date=%s" % (year, month, clinic_filter, date_str)
            cells += (
                "<div class='cal-day' style='border:%s;background:%s' onclick=\"location='%s'\">"
                "<div class='day-num'>%d</div>%s</div>"
            ) % (border, bg, nav_url, day, dot)

        # Clinic switcher buttons
        clinics = conn.execute("SELECT clinic_number, label FROM clinic_numbers ORDER BY clinic_number").fetchall()
        if not clinics: clinics = [{'clinic_number': 1, 'label': 'عيادة 1'}]
        clinic_btns = ''
        for c in clinics:
            cn   = c['clinic_number']
            lbl  = c['label'] or ('عيادة %d' % cn)
            cls  = 'btn-green' if cn == clinic_filter else 'btn-gray'
            clinic_btns += (
                "<a href='/calendar?year=%d&month=%d&clinic=%d&date=%s' "
                "class='btn %s btn-sm'>%s</a> "
            ) % (year, month, cn, selected_date, cls, lbl)

        # ── Day schedule panel ──────────────────────────────────────────────
        try: sel_day = int(selected_date[8:10])
        except: sel_day = 0
        day_rows = day_sessions.get(sel_day, [])

        def _pname(s):
            fn = str(s['first_name'] or '')
            ln = str(s['family_name'] or '')
            full = (fn + ' ' + ln).strip()
            if full: return full
            lbl = s['patient_label'] or ''
            parts = lbl.split(' ', 1)
            return parts[1].strip() if len(parts) > 1 else lbl.strip()

        def _dname(s):
            rd = str(s['referring_doctor'] or '').strip()
            return rd if rd else 'د ماهر السحلي'

        # Bulk SMS list: individual patient reminders and one daily schedule per doctor.
        bulk = []
        doctor_bulk = {}
        for s in day_rows:
            if s['session_status'] in ('cancelled', 'completed'):
                continue
            tstr_b = (s['start_datetime'] or '')[11:16]
            date_b = (s['start_datetime'] or '')[:10]
            ph = str(s['phone'] or '').strip()
            if ph:
                _pctx = sms_patient_context(conn, s['patient_number'])
                msg = format_sms_template(conn,'patient_appointment','تذكير بموعدك يا {patient_name} يوم {date_time} لدى {doctor_name} — عيادة {clinic_name}.',**_pctx,verb='تذكير',patient_name=_pname(s),date_time=date_b + (' ' + tstr_b if tstr_b else ''),appointment_date=date_b,appointment_time=tstr_b,doctor_name=_dname(s),tooth_number=s['tooth_number'] or '',treatment_type=s['treatment_type'] or '',session_id=s['id'],session_cost=s['total_cost'] or 0,amount_paid=s['total_paid'] or 0,session_balance=s['remaining'] or 0,next_appointment='',clinic_name='د. ماهر السحلي')
                bulk.append({'number': ph, 'message': msg, 'preview': 'المريض: '+_pname(s)+(' — '+tstr_b if tstr_b else ''), 'session_id': str(s['id']), 'sms_type':'reminder'})
            dph = str(s['doctor_phone'] or '').strip()
            if dph:
                doctor_bulk.setdefault((str(s['referring_doctor'] or 'د ماهر السحلي'), dph), []).append((s,tstr_b))
        for (dname,dph), appts in doctor_bulk.items():
            details = '، '.join(f"{_pname(x)} (سن {x['tooth_number'] or '—'}) الساعة {tm}" for x,tm in appts)
            ids = [str(x['id']) for x,tm in appts]
            bulk.append({'number':dph, 'message':format_sms_template(conn,'doctor_daily','تذكير: مواعيدك اليوم {date_time}: {details} — عيادة {clinic_name}.',verb='تذكير',patient_name='',date_time=selected_date,doctor_name=dname,duration='',details=details,appointment_count=len(appts),next_appointment='',clinic_name='د. ماهر السحلي'), 'preview':f'الطبيب: {dname} — {len(appts)} مواعيد', 'session_ids':ids, 'sms_type':'doctor'})

        # Time-proportional rendering
        PX_PER_MIN = 2      # pixels per minute
        MIN_H      = 44     # minimum block height in px

        parsed = []
        for s in day_rows:
            dt = s['start_datetime'] or ''
            try:
                hh = int(dt[11:13]); mm = int(dt[14:16])
                sm = hh * 60 + mm
                period = int(s['session_period'] or 30)
            except:
                sm = None; period = 30
            parsed.append((s, sm, period))

        timed = [(s, sm, per) for s, sm, per in parsed if sm is not None]
        if timed:
            t0 = min(sm for _, sm, _ in timed)
            t1 = max(sm + per for _, sm, per in timed)
            t0 = max(0, t0 - 15)   # 15 min padding before first session
        else:
            t0 = 0; t1 = 0

        # Always show 8:00–22:00 range; expand if sessions go beyond
        FULL_T0 = 8 * 60   # 08:00
        FULL_T1 = 22 * 60  # 22:00
        if timed:
            display_t0 = min(FULL_T0, t0)
            display_t1 = max(FULL_T1, t1)
        else:
            display_t0 = FULL_T0
            display_t1 = FULL_T1
        tl_height = (display_t1 - display_t0) * PX_PER_MIN + 20

        # Rebuild ruler for full range
        ruler = ''
        t = display_t0 - (display_t0 % 30)
        while t <= display_t1:
            top = (t - display_t0) * PX_PER_MIN
            is_hour = (t % 60 == 0)
            ruler += (
                "<div style='position:absolute;top:%dpx;right:0;left:0;"
                "border-top:1px %s #%s;font-size:10px;color:#%s;padding-right:4px;pointer-events:none'>%s</div>"
            ) % (top,
                 'solid' if is_hour else 'dashed',
                 'bbb' if is_hour else 'e0e0e0',
                 '888' if is_hour else 'bbb',
                 ('%02d:%02d' % (t // 60, t % 60)) if is_hour else '')
            t += 30

        # Recompute block positions with new display_t0
        blocks = ''
        if timed:
            blocks2 = ''
            for s, sm, period in parsed:
                sid_v2  = str(s['id'])
                pname2  = _pname(s)
                tt2     = str(s['treatment_type'] or '')
                tn2     = str(s['tooth_number'] or '')
                tstr2   = (s['start_datetime'] or '')[11:16]
                ph2b    = str(s['phone'] or '').strip()
                sms_btn2 = ''
                rc2 = 0
                try: rc2 = int(s['reminder_sms_count'] or 0)
                except: pass
                _drc2 = int(s['doctor_reminder_sms_count'] or 0)
                if rc2 > 0:
                    rb2 = ("<span style='font-size:11px;color:#155724;"
                           "background:#d4edda;border-radius:8px;"
                           "padding:2px 6px;margin-left:4px'>%s</span>"
                           ) % ('✅' if rc2 == 1 else '✅×' + str(rc2))
                else:
                    rb2 = ''
                if _drc2 > 0: rb2 += ("<span style='font-size:11px;color:#24527a;background:#dcecff;border-radius:8px;padding:2px 6px;margin-left:4px'>👨‍⚕️✅×%s</span>" % _drc2)
                if ph2b:
                    ph2c = ph2b.replace("'", '').replace('"', '')
                    tns2 = (' الساعة ' + tstr2) if tstr2 else ''
                    _pctx2 = sms_patient_context(conn, s['patient_number'])
                    msg3 = format_sms_template(conn,'patient_appointment','تذكير بموعدك يا {patient_name} يوم {date_time} لدى {doctor_name} — عيادة {clinic_name}.',**_pctx2,verb='تذكير',patient_name=pname2,date_time=(str(s['start_datetime'] or '')[:16].replace('T',' ')),appointment_date=(str(s['start_datetime'] or '')[:10]),appointment_time=(str(s['start_datetime'] or '')[11:16]),doctor_name=_dname(s),tooth_number=s['tooth_number'] or '',treatment_type=s['treatment_type'] or '',session_id=s['id'],session_cost=s['total_cost'] or 0,amount_paid=s['total_paid'] or 0,session_balance=s['remaining'] or 0,next_appointment='',clinic_name='د. ماهر السحلي').replace("'", '').replace('"', '')
                    prv3 = (pname2 + ((' — ' + tstr2) if tstr2 else '')
                            + '  ' + ph2c
                            ).replace("'", '').replace('"', '')
                    sms_btn2 = (
                        "<button onclick=\"event.stopPropagation();"
                        "singleSMS('%s','%s','%s','%s')\" "
                        "class='btn btn-orange btn-sm' "
                        "style='font-size:11px;padding:3px 8px;"
                        "margin-top:3px;float:left;clear:left'>📱 SMS</button>"
                    ) % (ph2c, msg3, prv3, sid_v2)
                _dph2 = str(s['doctor_phone'] or '').strip()
                if _dph2:
                    _dctx2 = sms_patient_context(conn, s['patient_number'])
                    _dmsg = format_sms_template(conn,'doctor_appointment','تذكير: لديك موعد مع المريض {patient_name} يوم {date_time} — عيادة {clinic_name}.',**_dctx2,verb='تذكير',patient_name=pname2,date_time=(str(s['start_datetime'] or '')[:16].replace('T',' ')),appointment_date=(str(s['start_datetime'] or '')[:10]),appointment_time=(str(s['start_datetime'] or '')[11:16]),doctor_name=_dname(s),tooth_number=s['tooth_number'] or '',treatment_type=s['treatment_type'] or '',session_id=s['id'],session_cost=s['total_cost'] or 0,amount_paid=s['total_paid'] or 0,session_balance=s['remaining'] or 0,duration=s['session_period'] or 30,next_appointment='',details='',clinic_name='د. ماهر السحلي')
                    _dmsg = _dmsg.replace("'",'').replace('"','')
                    sms_btn2 += ("<button onclick=\"event.stopPropagation();singleSMS('%s','%s','تذكير الطبيب','%s')\" class='btn btn-blue btn-sm' style='font-size:11px;padding:3px 8px;margin-top:3px;float:left;clear:left'>📱 للطبيب</button>" % (_dph2.replace("'",''), _dmsg, sid_v2))
                sub2 = tt2 + (' — سن ' + tn2 if tn2 else '')
                if sm is not None:
                    top2 = (sm - display_t0) * PX_PER_MIN
                    h2   = max(MIN_H, period * PX_PER_MIN)
                    # Color by status: yellow=upcoming, green=completed/past
                    _now_dt = datetime.now().strftime('%Y-%m-%d %H:%M')
                    _sdt2 = (s['start_datetime'] or '')[:16]
                    _is_upcoming2 = False
                    try:
                        _st2 = s['session_status'] if 'session_status' in s.keys() else None
                        if _st2 == 'upcoming':
                            _is_upcoming2 = True
                        elif _st2 is None and _sdt2 > _now_dt:
                            _is_upcoming2 = True
                    except Exception:
                        _is_upcoming2 = (_sdt2 > _now_dt)
                    blk_bg = '#fff9c4' if _is_upcoming2 else '#e8f5ee'
                    blk_border = '#f0c040' if _is_upcoming2 else '#1a6b3c'
                    blk_color = '#856404' if _is_upcoming2 else '#1a6b3c'
                    blk_label = '📅 قادم' if _is_upcoming2 else '✅ منجز'
                    blocks2 += (
                        "<div data-sid='{sid}' style='position:absolute;"
                        "top:{top}px;right:0;left:0;height:{h}px;"
                        "background:{bg};border:1px solid {bdr};"
                        "border-radius:8px;padding:6px 10px;cursor:pointer;"
                        "overflow:hidden;box-sizing:border-box;z-index:2'>"
                        "<div style='font-weight:bold;font-size:13px;"
                        "color:{clr}'>{ts} — {name} <span style='font-size:10px;opacity:.7'>{lbl}</span></div>"
                        "<div style='font-size:12px;color:#555'>{sub}</div>"
                        "<div style='margin-top:3px;overflow:hidden'>"
                        "{rb}{sms}</div></div>"
                    ).format(sid=sid_v2, top=top2, h=h2, bg=blk_bg, bdr=blk_border, clr=blk_color,
                             ts=tstr2, name=pname2, sub=sub2, lbl=blk_label,
                             rb=rb2, sms=sms_btn2)
                else:
                    blocks2 += (
                        "<div data-sid='{sid}' style='background:#f8f9fa;"
                        "border:1px solid #dee2e6;border-radius:8px;"
                        "padding:8px 10px;margin-bottom:6px;cursor:pointer'>"
                        "<div style='font-weight:bold;font-size:13px'>"
                        "{name}</div>"
                        "<div style='font-size:12px;color:#555'>{sub}</div>"
                        "<div style='margin-top:3px;overflow:hidden'>"
                        "{rb}{sms}</div></div>"
                    ).format(sid=sid_v2, name=pname2, sub=sub2,
                             rb=rb2, sms=sms_btn2)
            blocks = blocks2


        # calTimeline itself handles clicks; session blocks call stopPropagation
        day_content = (
            "<div id='calTimeline'"
            " data-date='%s' data-t0='%d' data-pxpm='%d'"
            " onclick='calTimelineClick(event)'"
            " style='position:relative;height:%dpx;margin:8px 4px;"
            "overflow:visible;cursor:crosshair'>%s%s</div>"
        ) % (selected_date, display_t0, PX_PER_MIN, tl_height, ruler, blocks)
        if not timed and blocks:
            day_content = (
                "<div id='calTimeline'"
                " data-date='%s' data-t0='%d' data-pxpm='%d'"
                " onclick='calTimelineClick(event)'"
                " style='position:relative;min-height:200px;"
                "cursor:crosshair'>%s</div>"
            ) % (selected_date, display_t0, PX_PER_MIN, blocks)

        # Bulk SMS button
        import json as _json
        bulk_json = _json.dumps(bulk, ensure_ascii=False)
        bulk_btn  = ''
        if bulk:
            bulk_btn = (
                "<button onclick='sendBulkSMS()' class='btn btn-orange' style='font-size:13px'>"
                "📱 SMS للجميع (%d)</button>"
            ) % len(bulk)

        # Day header label
        try:
            sd_obj = date.fromisoformat(selected_date)
            dow_ar = AR_DAYS[(sd_obj.weekday() + 1) % 7]
            day_label = '%s %d %s %d' % (dow_ar, sd_obj.day, AR_MONTHS[sd_obj.month], sd_obj.year)
        except:
            day_label = selected_date

        schedule_card = (
            "<div class='card' style='margin-top:12px'>"
            "<h2 style='display:flex;align-items:center;justify-content:space-between;flex-wrap:wrap;gap:8px'>"
            "<span>📅 %s — <span style='color:#1a6b3c'>%d جلسة</span></span>"
            "<span style='display:flex;gap:8px;flex-wrap:wrap;align-items:center'>%s"
            "<a href='/sessions/new' class='btn btn-green btn-sm'>+ جلسة جديدة</a></span>"
            "</h2>%s</div>"
            "<script>"
            "var _bulkSMS=%s;"
            "var _calPopup=null;"
            "function calTimelineClick(e){"
              "var t=e.target;"
              "while(t&&t!==e.currentTarget){"
                "if(t.dataset&&t.dataset.sid){"
                  "window.location='/sessions/'+t.dataset.sid;return;"
                "}"
                "if(t.getAttribute&&t.getAttribute('data-href')){"
                  "window.location=t.getAttribute('data-href');return;"
                "}"
                "t=t.parentElement;"
              "}"
              "var tl=e.currentTarget;"
              "var rect=tl.getBoundingClientRect();"
              "var y=e.clientY-rect.top;"
              "var t0=parseInt(tl.dataset.t0);"
              "var pxpm=parseInt(tl.dataset.pxpm);"
              "var mins=Math.round(y/pxpm/15)*15+t0;"
              "if(mins<0)mins=0;"
              "var hh=Math.floor(mins/60),mm=mins%%60;"
              "var tstr=('0'+hh).slice(-2)+':'+('0'+mm).slice(-2);"
              "var dt=tl.dataset.date;"
              "removeCalPopup();"
              "var popup=document.createElement('div');"
              "popup.id='calTimePopup';"
              "var popTop=Math.min(e.clientY-rect.top+4,tl.offsetHeight-120);"
              "popup.style.cssText='position:absolute;top:'+popTop+'px;left:50%%;transform:translateX(-50%%);"
                "background:white;border:2px solid #1a6b3c;border-radius:12px;"
                "box-shadow:0 6px 24px rgba(0,0,0,.22);padding:12px 16px;"
                "z-index:100;min-width:180px;direction:rtl;font-size:13px';"
              "popup.innerHTML="
                "'<div style=\"font-weight:bold;color:#1a6b3c;margin-bottom:10px;font-size:15px;text-align:center\">⏱ '+tstr+'</div>'"
                "+'<a href=\"/sessions/new?dt='+encodeURIComponent(dt+'T'+tstr)+'\" "
                "style=\"display:block;background:#1a6b3c;color:white;text-align:center;"
                "padding:10px;border-radius:8px;text-decoration:none;font-weight:bold;"
                "margin-bottom:8px;font-size:14px\">📋 جلسة جديدة</a>'"
                "+'<button onclick=\"removeCalPopup();event.stopPropagation()\" "
                "style=\"width:100%%;background:#f5f5f5;border:1px solid #ddd;border-radius:8px;"
                "padding:8px;cursor:pointer;font-size:13px\">إلغاء</button>';"
              "popup.onclick=function(ev){ev.stopPropagation();};"
              "tl.appendChild(popup);"
              "_calPopup=popup;"
              "e.stopPropagation();"
            "}"
            "function removeCalPopup(){if(_calPopup){_calPopup.remove();_calPopup=null;}}"
            "document.addEventListener('click',function(e){"
              "if(_calPopup&&!_calPopup.contains(e.target))removeCalPopup();"
            "});"
            "function singleSMS(ph,msg,preview,sid){"
            "var _smsType=(preview==='تذكير الطبيب'?'doctor_reminder':'reminder');"
            "if(!confirm('إرسال رسالة تذكير؟\\n\\n'+preview))return;"
            "fetch('/api/send_sms',{method:'POST',headers:{'Content-Type':'application/json'},"
            "body:JSON.stringify({number:ph,message:msg,session_id:sid,sms_type:_smsType})})"
            ".then(r=>r.json()).then(function(d){"
            "if(d.ok!==false){alert('✅ تم إرسال الرسالة');location.reload();}"
            "else alert('❌ فشل الإرسال');"
            "}).catch(function(){alert('❌ خطأ في الإرسال');});"
            "}"
            "function sendBulkSMS(){"
            "if(!_bulkSMS.length){alert('لا توجد أرقام هواتف للمرضى أو الأطباء في هذا اليوم');return;}"
            "var preview=_bulkSMS.map(function(x){return x.preview;}).join('\\n');"
            "if(!confirm('إرسال تذكير لـ '+_bulkSMS.length+' مريض؟\\n\\n'+preview))return;"
            "var i=0,n=_bulkSMS.length,sent=0,failed=0;"
            "function nxt(){if(i>=n){"
            "alert('✅ تم: '+sent+' رسالة'+(failed?' | ❌ فشل: '+failed:'')+ '.');"
            "if(sent>0)location.reload();return;}"
            "var x=_bulkSMS[i++];"
            "fetch('/api/send_sms',{method:'POST',headers:{'Content-Type':'application/json'},"
            "body:JSON.stringify({number:x.number,message:x.message,session_id:x.session_id,session_ids:x.session_ids||undefined,sms_type:x.sms_type==='doctor'?'doctor_reminder':'reminder'})})"
            ".then(r=>r.json()).then(function(d){if(d.ok!==false)sent++;else failed++;setTimeout(nxt,700);})"
            ".catch(function(){failed++;setTimeout(nxt,700);});"
            "}nxt();}"
            "</script>"
        ) % (day_label, len(day_rows), bulk_btn, day_content, bulk_json)

        cal_html = (
            "<style>"
            ".cal-layout{display:flex;gap:16px;align-items:flex-start}"
            ".cal-month-panel{flex:0 0 auto;width:290px}"
            ".cal-day-panel{flex:1;min-width:0}"
            # Desktop: make the month panel sticky so it stays while scrolling the timeline
            "@media(min-width:701px){"
            "  .cal-month-panel{position:sticky;top:60px;max-height:calc(100vh - 80px);overflow-y:auto}"
            "  .cal-month-collapsible{display:block!important}"
            "  .cal-month-toggle-btn{display:none!important}"
            "}"
            # Mobile: stacked layout, month above, collapsible grid
            "@media(max-width:700px){"
            "  .cal-layout{flex-direction:column}"
            "  .cal-month-panel{width:100%%;max-width:none}"
            "  .cal-month-collapsible{display:none}"
            "  .cal-month-collapsible.open{display:block}"
            "  .cal-month-toggle-btn{display:inline-flex!important}"
            "}"
            "</style>"
            "<div class='cal-layout'>"
            "<div class='cal-month-panel'>"
            "<div class='card' style='padding:10px'>"
            "<div style='display:flex;gap:6px;flex-wrap:wrap;margin-bottom:10px;align-items:center'>"
            "<span style='font-size:12px;font-weight:bold;color:#555'>العيادة:</span> %s"
            "</div>"
            # Month nav row (always visible) — contains toggle button for mobile
            "<div style='display:flex;align-items:center;justify-content:space-between;margin-bottom:8px;gap:4px'>"
            "<a href='/calendar?year=%d&month=%d&clinic=%d&date=%s' class='btn btn-gray btn-sm'>◀</a>"
            "<a href='/calendar?year=%d&month=%d&clinic=%d&date=%s' class='btn btn-green btn-sm' title='الرجوع لليوم الحالي'>اليوم</a>"
            "<h3 style='margin:0;font-size:14px;flex:1;text-align:center'>%s %d</h3>"
            "<a href='/calendar?year=%d&month=%d&clinic=%d&date=%s' class='btn btn-gray btn-sm'>▶</a>"
            "<button id='calToggleBtn' class='btn btn-gray btn-sm cal-month-toggle-btn' style='display:none' "
            "onclick=\"var g=document.getElementById('calGrid');var open=g.classList.toggle('open');"
            "this.textContent=open?'▲':'▼ الشهر'\">▼ الشهر</button>"
            "</div>"
            "<div id='calGrid' class='cal-month-collapsible'>"
            "<div class='cal-grid' style='font-size:11px'>%s%s</div>"
            "</div>"
            "</div></div>"
            "<div class='cal-day-panel'>%s</div>"
            "</div>"
        ) % (
            clinic_btns,
            prev_y, prev_m, clinic_filter, selected_date,
            today.year, today.month, clinic_filter, today.isoformat(),
            AR_MONTHS[month], year,
            next_y, next_m, clinic_filter, selected_date,
            header_cells, cells,
            schedule_card
        )
        self.html(self._hp('التقويم', cal_html))

    def pg_schedule(self, conn, ds, m, e):
        # Merged into calendar — redirect
        if not ds: ds = date.today().isoformat()
        self.redir('/calendar?date=' + ds)


    # ── INVENTORY (المستودع) ───────────────────────────
    # ── STATISTICS (الإحصائيات) ────────────────────────
    def _compute_period_stats(self, conn, start, end):
        """start/end are ISO date strings, end exclusive. Computes full period statistics."""
        sess_rows = conn.execute(
            "SELECT * FROM sessions WHERE start_datetime >= ? AND start_datetime < ?",
            (start, end)).fetchall()
        income = sum(self._eff_paid(r) for r in sess_rows)
        sess_count = len(sess_rows)
        # Effective duration per session: use session_duration if sane (1–480 min),
        # otherwise fall back to session_period (the scheduled slot length). Sessions where
        # neither is valid contribute 0 and are flagged for the admin to review/correct.
        durations = []
        invalid_duration_count = 0
        for r in sess_rows:
            mins, was_fallback_or_invalid = self._eff_duration(r)
            durations.append(mins)
            if was_fallback_or_invalid and mins == 0:
                invalid_duration_count += 1
        total_minutes = sum(durations)
        valid_count = sum(1 for d in durations if d > 0)
        avg_minutes = (total_minutes / valid_count) if valid_count else 0
        work_hours = total_minutes / 60.0

        inv_paid = _n(conn.execute(
            "SELECT COALESCE(SUM(paid),0) FROM inventory_entries WHERE entry_date>=? AND entry_date<?",
            (start, end)).fetchone()[0])
        lab_paid_usd = _n(conn.execute(
            "SELECT COALESCE(SUM(paid),0) FROM lab_orders WHERE send_date>=? AND send_date<?",
            (start, end)).fetchone()[0])

        def t_sum_period(etype):
            return _n(conn.execute(
                "SELECT COALESCE(SUM(amount),0) FROM treasury_entries WHERE entry_type=? AND entry_date>=? AND entry_date<?",
                (etype, start, end)).fetchone()[0])

        salary = t_sum_period('salary')
        maintenance = t_sum_period('maintenance')
        other = t_sum_period('other_expense')
        dev = t_sum_period('dev_contribution')

        total_expenses = inv_paid + salary + maintenance + other
        profit = income - total_expenses
        avg_profit_per_hour = (profit / work_hours) if work_hours > 0 else 0

        return dict(start=start, end=end, income=income, sessions_count=sess_count,
                    total_minutes=round(total_minutes,1), work_hours=round(work_hours,2),
                    avg_session_minutes=round(avg_minutes,1),
                    valid_duration_count=valid_count, invalid_duration_count=invalid_duration_count,
                    lab_paid_usd=round(lab_paid_usd,2), inventory_paid=round(inv_paid,2),
                    salaries_paid=round(salary,2), maintenance_paid=round(maintenance,2),
                    extra_expenses_paid=round(other,2), dev_paid=round(dev,2),
                    total_payments=round(inv_paid+salary+maintenance+other+dev,2),
                    total_expenses=round(total_expenses,2), profit=round(profit,2),
                    avg_profit_per_hour=round(avg_profit_per_hour,2))

    def _has_col(self, conn, table, col):
        try:
            cols = [c[1] for c in conn.execute(f"PRAGMA table_info({table})").fetchall()]
            return col in cols
        except Exception:
            return False

    def _pending_periods(self, conn):
        """Returns completed (month, year) periods that don't yet have a saved snapshot."""
        today = date.today()
        pending = []
        # previous month
        first_this_month = date(today.year, today.month, 1)
        prev_month_last_day = first_this_month - timedelta(days=1)
        pm_key = prev_month_last_day.strftime('%Y-%m')
        exists = conn.execute("SELECT 1 FROM statistics_snapshots WHERE period_type='monthly' AND period_key=?", (pm_key,)).fetchone()
        if not exists:
            pending.append(('monthly', pm_key, f'إحصائية شهر {pm_key}'))
        # previous year (only once year has ended)
        if today.month == 1:
            py_key = str(today.year - 1)
            exists = conn.execute("SELECT 1 FROM statistics_snapshots WHERE period_type='yearly' AND period_key=?", (py_key,)).fetchone()
            if not exists:
                pending.append(('yearly', py_key, f'إحصائية سنة {py_key}'))
        return pending

    def pg_statistics(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        pending = self._pending_periods(conn)
        pending_html = ''
        if pending:
            btns = ''.join(
                f"""<form method="POST" action="/statistics/generate" style="display:inline-block;margin:4px">
                    <input type="hidden" name="period_type" value="{pt}"><input type="hidden" name="period_key" value="{pk}">
                    <button class="btn btn-orange">✅ تنفيذ {lbl}</button></form>"""
                for pt, pk, lbl in pending)
            pending_html = f"""<div class="card" style="border:2px solid #e67e22"><h2>⏰ إشعار: إحصائيات بانتظار التنفيذ</h2>
                <p style="margin-bottom:10px;color:#555">انتهت فترة محاسبية ولم يتم حساب إحصائياتها بعد. اضغط للموافقة على التنفيذ:</p>
                {btns}</div>"""

        snaps = conn.execute("SELECT * FROM statistics_snapshots ORDER BY period_type, period_key DESC").fetchall()
        rows_html = ''.join(
            f"<tr><td>{'شهرية' if s['period_type']=='monthly' else 'سنوية'}</td><td>{s['period_key']}</td>"
            f"<td>{s['created_at'] or ''}</td>"
            f"<td><a href='/statistics/{s['id']}' class='btn btn-blue btn-sm'>عرض/طباعة</a> "
            f"<form method='POST' action='/statistics/generate' style='display:inline-block;margin-right:4px'>"
            f"<input type='hidden' name='period_type' value='{s['period_type']}'>"
            f"<input type='hidden' name='period_key' value='{s['period_key']}'>"
            f"<button class='btn btn-orange btn-sm' title='يعيد احتساب هذه الفترة من جديد ويستبدل القيم المحفوظة'>🔄 إعادة احتساب</button></form> "
            f"<button class='btn btn-red btn-sm' onclick=\"document.getElementById('delConfirm').dataset.id='{s['id']}';confirmDel('حذف هذه الإحصائية؟','/api/delete_statistics',true)\">حذف</button></td></tr>"
            for s in snaps)

        today = date.today()
        cur_month_key = today.strftime('%Y-%m')
        cur_year_key = str(today.year)
        # Per-doctor live summary (no date filter — shows all time per doctor)
        doctors_list = self._get_doctors_list(conn)
        doc_rows = ''
        for doc in doctors_list:
            sess_r = conn.execute(
                "SELECT COUNT(*) as cnt, COALESCE(SUM(total_paid),0) as paid FROM sessions WHERE referring_doctor=?", (doc,)).fetchone()
            doc_rows += (f"<tr><td>{doc}</td><td>{sess_r['cnt']}</td>"
                         f"<td>{_n(sess_r['paid']):,.0f}</td>"
                         f"<td><a href='/sessions?doctor={doc}' class='btn btn-blue btn-sm'>جلساته</a></td></tr>")

        body = f"""{al(m)}{al(e,'error')}
        {pending_html}
        <div class="card"><h2>ملخص الأطباء</h2>
          <table><tr><th>الطبيب</th><th>عدد الجلسات</th><th>إجمالي الوارد (ل.س)</th><th></th></tr>
          {doc_rows or "<tr><td colspan='4' style='text-align:center;color:#999;padding:12px'>لا يوجد أطباء بعد</td></tr>"}
          </table>
          <a href='/doctors' class='btn btn-gray btn-sm' style='margin-top:10px'>⚙ إدارة قائمة الأطباء</a>
        </div>
        <div class="card"><h2>تنفيذ يدوي</h2>
          <div style="display:flex;gap:10px;flex-wrap:wrap">
            <form method="POST" action="/statistics/generate">
              <input type="hidden" name="period_type" value="monthly">
              <input type="hidden" name="period_key" value="{cur_month_key}">
              <button class="btn btn-green">حساب الشهر الحالي ({cur_month_key}) حتى الآن</button>
            </form>
            <form method="POST" action="/statistics/generate">
              <input type="hidden" name="period_type" value="yearly">
              <input type="hidden" name="period_key" value="{cur_year_key}">
              <button class="btn btn-green">حساب السنة الحالية ({cur_year_key}) حتى الآن</button>
            </form>
          </div>
        </div>
        <div class="card"><h2>الإحصائيات المحفوظة ({len(snaps)})</h2>
        <table><tr><th>النوع</th><th>الفترة</th><th>تاريخ التنفيذ</th><th></th></tr>
        {rows_html or "<tr><td colspan='4' style='text-align:center;color:#999;padding:20px'>لا توجد إحصائيات محفوظة بعد</td></tr>"}
        </table></div>"""
        self.html(self._hp("الإحصائيات", body))

    def pg_statistics_view(self, conn, sid):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        s = conn.execute("SELECT * FROM statistics_snapshots WHERE id=?", (sid,)).fetchone()
        if not s:
            self.html(self._hp("غير موجود", "<div class='card'>الإحصائية غير موجودة</div>")); return
        d = json.loads(s['data_json'])
        label = f"إحصائية {'شهرية' if s['period_type']=='monthly' else 'سنوية'} — {s['period_key']}"
        body = f"""
        <div class="no-print" style="margin-bottom:10px">
          <a href="/statistics" class="btn btn-gray">عودة</a>
          <button class="btn btn-blue" onclick="window.print()">🖨 طباعة / حفظ PDF</button>
        </div>
        <div class="card"><h2>{label}</h2>
          <p style="color:#888;font-size:12px;margin-bottom:14px">الفترة: {d['start']} إلى {d['end']} | تم التنفيذ بواسطة {s['created_by']} بتاريخ {s['created_at']}</p>
          <div class="fin-row">
            <div class="fin-item"><div class="val" style="color:green">{d['income']:,.0f}</div><div class="lbl">الوارد</div></div>
            <div class="fin-item"><div class="val" style="color:red">{d['total_expenses']:,.0f}</div><div class="lbl">إجمالي المدفوعات/المصاريف</div></div>
            <div class="fin-item"><div class="val">{d['profit']:,.0f}</div><div class="lbl">الربح</div></div>
          </div>
        </div>
        <div class="card"><h2>تفصيل المدفوعات (ل.س)</h2>
          <table>
            <tr><th>البند</th><th>المبلغ</th></tr>
            <tr><td>المدفوع للمخبر (دولار، منفصل)</td><td>{d['lab_paid_usd']:,.2f}$</td></tr>
            <tr><td>المدفوع للمستودع</td><td>{d['inventory_paid']:,.0f}</td></tr>
            <tr><td>المدفوع للمساعدات (رواتب)</td><td>{d['salaries_paid']:,.0f}</td></tr>
            <tr><td>الصيانة</td><td>{d['maintenance_paid']:,.0f}</td></tr>
            <tr><td>مصاريف إضافية</td><td>{d['extra_expenses_paid']:,.0f}</td></tr>
            <tr><td>المدفوع لصندوق التطوير</td><td>{d['dev_paid']:,.0f}</td></tr>
            <tr style="font-weight:bold"><td>إجمالي المدفوعات (ل.س)</td><td>{d['total_payments']:,.0f}</td></tr>
          </table>
        </div>
        <div class="card"><h2>إحصائيات الجلسات</h2>
          <div class="stat-grid">
            <div class="stat"><div class="num">{d['sessions_count']}</div><div class="lbl">عدد الجلسات</div></div>
            <div class="stat"><div class="num">{d['work_hours']:,.1f}</div><div class="lbl">ساعات العمل المشغولة</div></div>
            <div class="stat"><div class="num">{d['avg_session_minutes']:,.0f}</div><div class="lbl">متوسط زمن الجلسة (دقيقة)</div></div>
            <div class="stat"><div class="num">{d['avg_profit_per_hour']:,.0f}</div><div class="lbl">متوسط الربح بالساعة</div></div>
          </div>
          {f'<p class="no-print" style="color:#e67e22;font-size:12px;margin-top:10px">⚠️ تم استبعاد {d.get("invalid_duration_count",0)} جلسة من حساب الزمن لاحتوائها على قيمة مدة غير منطقية (تحتاج تصحيح يدوي). الحساب اعتمد على {d.get("valid_duration_count",0)} جلسة موثوقة فقط من أصل {d["sessions_count"]}.</p>' if d.get("invalid_duration_count",0) else ''}
        </div>"""
        self.html(self._hp(label, body))

    # ── DATA QUALITY (تعارضات الاستيراد والقيم غير المنطقية) ──
    def pg_data_quality(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return

        # ── Import conflicts ──
        conflicts = conn.execute("SELECT * FROM import_conflicts WHERE status='pending' ORDER BY id DESC LIMIT 200").fetchall()
        def _summ(row):
            try:
                d = json.loads(row['row_data_json'])
                return d.get('patient_label') or d.get('first_name') or d.get('lab_name') or '—'
            except Exception:
                return '—'
        conf_rows = ''.join(
            f"<tr><td>{c['table_name']}</td><td>{_summ(c)}</td><td>{c['reason']}</td><td>{c['created_at'] or ''}</td>"
            f"<td><button class='btn btn-green btn-sm' onclick=\"resolveConflict({c['id']},'import')\">استيراد رغم التكرار</button> "
            f"<button class='btn btn-gray btn-sm' onclick=\"resolveConflict({c['id']},'ignore')\">تجاهل نهائياً</button></td></tr>"
            for c in conflicts)

        # ── Anomaly scan: sessions with unreasonable values ──
        sess_rows = conn.execute("SELECT * FROM sessions").fetchall()
        anomalies = []
        for r in sess_rows:
            dur = _n(r['session_duration']) if 'session_duration' in r.keys() else 0
            if dur and not (0 < dur <= 480):
                anomalies.append((r['id'], r['patient_label'] or '', 'session_duration', f'{dur:,.0f}', 'مدة جلسة غير منطقية (خارج 1–480 دقيقة)'))
            cost = _n(r['total_cost']) if 'total_cost' in r.keys() else 0
            paid = _n(r['total_paid']) if 'total_paid' in r.keys() else 0
            rem = _n(r['remaining']) if 'remaining' in r.keys() else 0
            if cost < 0:
                anomalies.append((r['id'], r['patient_label'] or '', 'total_cost', f'{cost:,.0f}', 'تكلفة سالبة'))
            if paid < 0:
                anomalies.append((r['id'], r['patient_label'] or '', 'total_paid', f'{paid:,.0f}', 'مدفوع سالب'))
            if abs((cost - paid) - rem) > 1 and (cost or paid or rem):
                anomalies.append((r['id'], r['patient_label'] or '', 'remaining', f'{rem:,.0f}', f'الباقي لا يطابق (التكلفة-المدفوع={cost-paid:,.0f})'))
        anom_rows = ''.join(
            f"<tr><td>{sid}</td><td>{pl}</td><td>{field}</td><td>{val}</td><td>{reason}</td>"
            f"<td><a href='/sessions/{sid}/edit' class='btn btn-blue btn-sm'>تعديل الجلسة</a> "
            f"<button class='btn btn-orange btn-sm' onclick=\"fixAnomaly({sid},'{field}')\">تصفير الحقل</button></td></tr>"
            for sid, pl, field, val, reason in anomalies)

        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>تعارضات الاستيراد المعلّقة ({len(conflicts)})</h2>
        <p style="color:#888;font-size:12px;margin-bottom:10px">صفوف تم تجاهلها تلقائياً أثناء الاستيراد لأنها مكررة أو حدث خطأ بمعالجتها. يمكنك استيرادها رغم ذلك أو تجاهلها نهائياً.</p>
        <table><tr><th>الجدول</th><th>المريض/الاسم</th><th>السبب</th><th>التاريخ</th><th></th></tr>
        {conf_rows or "<tr><td colspan='5' style='text-align:center;color:#999;padding:16px'>لا توجد تعارضات معلّقة</td></tr>"}
        </table></div>

        <div class="card"><h2>قيم غير منطقية في الجلسات ({len(anomalies)})</h2>
        <p style="color:#888;font-size:12px;margin-bottom:10px">يمكنك فتح الجلسة وتصحيح القيمة يدوياً، أو الضغط "تصفير الحقل" لإعادته للصفر مؤقتاً.</p>
        <table><tr><th>رقم الجلسة</th><th>المريض</th><th>الحقل</th><th>القيمة الحالية</th><th>السبب</th><th></th></tr>
        {anom_rows or "<tr><td colspan='6' style='text-align:center;color:#999;padding:16px'>لا توجد قيم غير منطقية مكتشفة</td></tr>"}
        </table></div>
        <script>
        function resolveConflict(id,action){{
          if(action=='import' && !confirm('استيراد هذا الصف رغم أنه مكرر/متعارض؟')) return;
          fetch('/api/resolve_conflict',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id,action:action}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'فشل'); }});
        }}
        function fixAnomaly(id,field){{
          if(!confirm('تصفير قيمة '+field+' لهذه الجلسة؟')) return;
          fetch('/api/fix_session_anomaly',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id,field:field,value:0}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'فشل'); }});
        }}
        </script>"""
        self.html(self._hp("جودة البيانات", body))

    # ── SUPPLIERS (الموردون) ─────────────────────────────
    def pg_suppliers(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        suppliers = conn.execute("SELECT * FROM suppliers ORDER BY name").fetchall()

        rows = []
        total_all_due = 0; total_all_paid = 0
        for s in suppliers:
            tot = _n(conn.execute("SELECT COALESCE(SUM(total_price),0) FROM inventory_entries WHERE supplier_id=?", (s['id'],)).fetchone()[0])
            paid = _n(conn.execute("SELECT COALESCE(SUM(paid),0) FROM inventory_entries WHERE supplier_id=?", (s['id'],)).fetchone()[0])
            due = tot - paid
            total_all_due += tot; total_all_paid += paid
            cl = _n(s['credit_limit']) if s['credit_limit'] else None
            cl_badge = f'<span class="badge {"badge-red" if cl and due>cl else "badge-green"}">حد: {cl:,.0f}</span>' if cl else ''
            rows.append(f"""<tr>
                <td><a href="/suppliers/{s['id']}">{s['name']}</a></td>
                <td>{s['phone'] or '—'}</td>
                <td>{tot:,.0f}</td>
                <td style="color:green">{paid:,.0f}</td>
                <td style="color:{'red' if due>0 else 'green'};font-weight:bold">{due:,.0f}</td>
                <td>{cl_badge}</td>
                <td>
                  <a href="/suppliers/{s['id']}/edit" class="btn btn-gray btn-sm">تعديل</a>
                  <button class="btn btn-red btn-sm" onclick="document.getElementById('delConfirm').dataset.id='{s['id']}';confirmDel('حذف المورد؟','/api/delete_supplier',true)">حذف</button>
                </td></tr>""")

        total_rem = total_all_due - total_all_paid
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>إجماليات الموردين</h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{total_all_due:,.0f}</div><div class="lbl">إجمالي الفواتير</div></div>
            <div class="fin-item"><div class="val" style="color:green">{total_all_paid:,.0f}</div><div class="lbl">إجمالي المدفوع</div></div>
            <div class="fin-item"><div class="val" style="color:red">{total_rem:,.0f}</div><div class="lbl">إجمالي الدين المتبقي</div></div>
          </div>
        </div>
        <div class="card"><h2>الموردون ({len(suppliers)}) <span><a href="/suppliers/new" class="btn btn-green btn-sm">+ مورد جديد</a></span></h2>
        <table><tr><th>اسم المورد</th><th>الهاتف</th><th>إجمالي الفواتير</th><th>المدفوع</th><th>الباقي</th><th>حد الائتمان</th><th></th></tr>
        {''.join(rows) or "<tr><td colspan='7' style='text-align:center;color:#999;padding:20px'>لا يوجد موردون بعد</td></tr>"}
        </table></div>"""
        self.html(self._hp("الموردون", body))

    def pg_supplier_form(self, conn, sid=None):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        s = {}
        if sid:
            row = conn.execute("SELECT * FROM suppliers WHERE id=?", (sid,)).fetchone()
            if row: s = dict(row)
        def lv(k): return str(s.get(k,'') or '')
        title = 'تعديل مورد' if sid else 'إضافة مورد جديد'
        body = f"""<div class="card"><h2>{title}</h2>
        <form id="mainForm" method="POST" action="/suppliers/save">
        {'<input type="hidden" name="id" value="'+str(sid)+'">' if sid else ''}
        <input type="hidden" name="return_to" value="{self._referer_path()}">
        <div class="form-row"><div><label>اسم المورد *</label><input name="name" value="{lv('name')}" required></div>
        <div><label>الهاتف</label><input name="phone" value="{lv('phone')}"></div></div>
        <div class="form-row one"><div><label>العنوان</label><input name="address" value="{lv('address')}"></div></div>
        <div class="form-row"><div><label>حد الائتمان (ل.س) — اختياري</label><input name="credit_limit" type="number" step="0.01" value="{lv('credit_limit')}"></div>
        <div><label>ملاحظات</label><input name="notes" value="{lv('notes')}"></div></div>
        <div style="margin-top:14px"><button class="btn btn-green">💾 حفظ</button>
        <a href="/suppliers" class="btn btn-gray">إلغاء</a></div>
        </form></div>"""
        self.html(self._hp(title, body))

    def pg_supplier_account(self, conn, sid, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        s = conn.execute("SELECT * FROM suppliers WHERE id=?", (sid,)).fetchone()
        if not s: self.html(self._hp("خطأ", "<div class='card'>المورد غير موجود</div>")); return
        entries = conn.execute("""SELECT * FROM inventory_entries WHERE supplier_id=?
            ORDER BY entry_date DESC, id DESC""", (sid,)).fetchall()

        total = sum(_n(r['total_price']) for r in entries)
        paid  = sum(_n(r['paid']) for r in entries)
        due   = total - paid
        cl    = _n(s['credit_limit']) if s['credit_limit'] else None

        # running balance per row (oldest first, then reverse for display)
        running = []; balance = 0
        for r in reversed(entries):
            balance += _n(r['total_price']) - _n(r['paid'])
            running.insert(0, balance)

        can_del = self._can('delete')
        tr = ''.join([
            f"""<tr>
            <td>{entries[i]['entry_date'] or ''}</td>
            <td>{entries[i]['item_name'] or ''}</td>
            <td>{entries[i]['quantity'] or ''}</td>
            <td>{_n(entries[i]['total_price']):,.0f}</td>
            <td style="color:green">{_n(entries[i]['paid']):,.0f}</td>
            <td><span class="badge {'badge-red' if _n(entries[i]['total_price'])>_n(entries[i]['paid']) else 'badge-green'}">{_n(entries[i]['total_price'])-_n(entries[i]['paid']):,.0f}</span></td>
            <td style="{'color:red;font-weight:bold' if running[i]>0 else 'color:green'}">{running[i]:,.0f}</td>
            <td>
              <a href="/inventory/{entries[i]['id']}/edit" class="btn btn-gray btn-sm">تعديل</a>
              {'<button class="btn btn-red btn-sm" onclick="document.getElementById(\'delConfirm\').dataset.id=\''+str(entries[i]['id'])+'\';confirmDel(\'حذف الإدخال؟\',\'/api/delete_inventory\',true)">حذف</button>' if can_del else ''}
            </td></tr>"""
            for i in range(len(entries))])

        cl_info = f'<span class="badge {"badge-red" if cl and due>cl else "badge-green"}">حد الائتمان: {cl:,.0f} | المستخدم: {due:,.0f} ({due/cl*100:.0f}%)</span>' if cl else ''

        body = f"""{al(m)}{al(e,'error')}
        <div class="card">
          <h2>حساب: {s['name']} <span><a href="/suppliers/{sid}/edit" class="btn btn-gray btn-sm">تعديل بيانات المورد</a></span></h2>
          {f'<p style="color:#888;font-size:13px">{s["phone"] or ""} {("— "+s["address"]) if s["address"] else ""}</p>' if s['phone'] or s['address'] else ''}
          {cl_info}
          <div class="fin-row" style="margin-top:12px">
            <div class="fin-item"><div class="val">{total:,.0f}</div><div class="lbl">إجمالي الفواتير</div></div>
            <div class="fin-item"><div class="val" style="color:green">{paid:,.0f}</div><div class="lbl">إجمالي المدفوع</div></div>
            <div class="fin-item"><div class="val" style="color:{'red' if due>0 else 'green'};font-weight:bold">{due:,.0f}</div><div class="lbl">الرصيد المتبقي (الدين)</div></div>
          </div>
        </div>

        <div class="card"><h2>تسجيل دفعة</h2>
          <form method="POST" action="/suppliers/add_payment">
            <input type="hidden" name="supplier_id" value="{sid}">
            <div class="form-row three">
              <div><label>المبلغ (ل.س)</label><input name="amount" type="number" step="0.01" required></div>
              <div><label>البيان</label><input name="description" placeholder="مثال: دفعة شهر يونيو..."></div>
              <div style="display:flex;align-items:flex-end"><button class="btn btn-green">تسجيل الدفعة</button></div>
            </div>
          </form>
        </div>

        <div class="card"><h2>سجل الحركات ({len(entries)})
          <span><a href="/inventory/new?supplier_id={sid}" class="btn btn-green btn-sm">+ إدخال فاتورة</a></span>
        </h2>
        <table>
          <tr><th>التاريخ</th><th>البيان</th><th>الكمية</th><th>قيمة الفاتورة</th><th>المدفوع</th><th>باقي الإدخال</th><th>الرصيد التراكمي</th><th></th></tr>
          {tr or "<tr><td colspan='8' style='text-align:center;color:#999;padding:20px'>لا توجد حركات بعد</td></tr>"}
        </table></div>"""
        self.html(self._hp(f"حساب {s['name']}", body))

    def pg_inventory(self, conn, search, m, e):
        conditions, values = [], []
        if search:
            conditions.append("(e.item_name LIKE ? OR e.notes LIKE ? OR s.name LIKE ?)")
            values += [f'%{search}%']*3
        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''
        rows = conn.execute(f"""SELECT e.*, s.name as supplier_name, s.id as s_id
            FROM inventory_entries e LEFT JOIN suppliers s ON e.supplier_id=s.id
            {where} ORDER BY e.id DESC""", values).fetchall()
        ta = sum(_n(r['total_price']) for r in rows)
        pa = sum(_n(r['paid']) for r in rows)
        can_del = self._can('delete')
        def sup_link(r):
            if r['s_id']: return f'<a href="/suppliers/{r["s_id"]}">{r["supplier_name"]}</a>'
            return '<span style="color:#bbb">—</span>'
        tr = ''.join([
            '<tr><td>'+(r['entry_date'] or '')+'</td>'
            '<td>'+sup_link(r)+'</td>'
            '<td>'+(r['item_name'] or '')+'</td><td>'+(r['quantity'] or '')+'</td>'
            '<td>'+str(round(_n(r['total_price']),2))+'</td><td>'+str(round(_n(r['paid']),2))+'</td>'
            '<td><span class="badge '+('badge-red' if _n(r['total_price'])>_n(r['paid']) else 'badge-green')+'">'+str(round(_n(r['total_price'])-_n(r['paid']),2))+'</span></td>'
            '<td>'+(r['notes'] or '')+'</td>'
            '<td><a href="/inventory/'+str(r['id'])+'/edit" class="btn btn-gray btn-sm">تعديل</a> '
            + (f'<button onclick="document.getElementById(\'delConfirm\').dataset.id=\'{r["id"]}\';confirmDel(\'حذف هذا الإدخال؟\',\'/api/delete_inventory\',true)" class="btn btn-red btn-sm">حذف</button>' if can_del else '')
            + '</td></tr>' for r in rows])

        # Suppliers summary for the merged tab
        suppliers = conn.execute("SELECT * FROM suppliers ORDER BY name").fetchall()
        grand_total = grand_paid = grand_debt = 0
        sup_rows = ''
        for s in suppliers:
            b = self._supplier_balance(conn, s['id'])
            grand_total += b['total']; grand_paid += b['paid']; grand_debt += b['debt']
            phones = conn.execute("SELECT phone, label FROM supplier_phones WHERE supplier_id=? ORDER BY id", (s['id'],)).fetchall()
            phone_str = s['phone'] or ''
            if phones:
                phone_str = ', '.join(f"{p['phone']}{' ('+p['label']+')' if p['label'] else ''}" for p in phones)
            debt_col = 'color:red' if b['debt'] > 0 else 'color:green'
            sup_rows += (f"<tr><td><a href='/suppliers/{s['id']}'><strong>{s['name']}</strong></a></td>"
                         f"<td style='font-size:12px'>{phone_str}</td>"
                         f"<td>{b['total']:,.0f}</td>"
                         f"<td style='color:green'>{b['paid']:,.0f}</td>"
                         f"<td style='{debt_col}'><strong>{b['debt']:,.0f}</strong></td>"
                         f"<td><a href='/suppliers/{s['id']}' class='btn btn-blue btn-sm'>تفصيل</a> "
                         f"<a href='/suppliers/{s['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a></td></tr>")

        # Build contact options from BOTH inventory_contacts and supplier phones
        contacts = conn.execute("SELECT name, phone FROM inventory_contacts ORDER BY name").fetchall()
        sup_phones_for_sms = conn.execute(
            "SELECT s.name, sp.phone, sp.label FROM supplier_phones sp JOIN suppliers s ON sp.supplier_id=s.id ORDER BY s.name").fetchall()
        all_contacts = (
            [(c['name'], c['phone']) for c in contacts] +
            [(f"{p['name']}{' – '+p['label'] if p['label'] else ''}", p['phone']) for p in sup_phones_for_sms] +
            [(s['name'], s['phone']) for s in suppliers if s['phone']]
        )
        # Deduplicate by phone
        seen_phones = set()
        unique_contacts = []
        for name2, ph2 in all_contacts:
            if ph2 and ph2 not in seen_phones:
                seen_phones.add(ph2); unique_contacts.append((name2, ph2))
        contact_opts = ''.join(f'<option value="{ph2}">{name2} ({ph2})</option>' for name2, ph2 in unique_contacts)
        is_admin = self._role() == 'admin'

        suppliers_section = ''
        if is_admin and suppliers:
            suppliers_section = f"""<div class="card">
              <h2>الموردون ({len(suppliers)}) <a href='/suppliers/new' class='btn btn-green btn-sm'>+ مورد جديد</a>
                <small style="font-size:12px;color:#888;font-weight:normal"> — إجمالي الديون: <span style="color:red">{grand_debt:,.0f}</span> ل.س</small></h2>
              <table><tr><th>المورد</th><th>الهاتف</th><th>إجمالي الفواتير</th><th>المدفوع</th><th>المتبقي</th><th></th></tr>
              {sup_rows}</table>
            </div>"""

        needed = conn.execute("SELECT * FROM inventory_needed_items ORDER BY id").fetchall()
        needed_lis = ''.join(
            f'<li style="display:flex;justify-content:space-between;align-items:center;padding:6px 8px;border-bottom:1px solid #eee">'
            f'<span>{n["item_text"]}</span>'
            f'<button class="btn btn-red btn-sm" onclick="delNeeded({n["id"]})">حذف</button></li>'
            for n in needed)

        needed_card = f"""
        <div class="card"><h2>قائمة المواد المطلوبة <span>{'<a href="/inventory/contacts" class="btn btn-blue btn-sm">إدارة جهات الاتصال</a>' if is_admin else ''}</span></h2>
          <div style="display:flex;gap:8px;margin-bottom:10px">
            <input type="text" id="needed_input" placeholder="اكتب اسم المادة المطلوبة..." onkeydown="if(event.key==='Enter')addNeeded()">
            <button class="btn btn-green" onclick="addNeeded()">إضافة</button>
          </div>
          <ul id="needed_list" style="list-style:none">
            {needed_lis or '<li style="color:#999;padding:8px">لا توجد مواد مطلوبة حالياً</li>'}
          </ul>
          <div style="display:flex;gap:8px;margin-top:12px;flex-wrap:wrap;align-items:center">
            <select id="needed_contact" style="flex:1;min-width:160px">
              <option value="">— اختر جهة اتصال —</option>
              {contact_opts}
            </select>
            <button class="btn btn-orange" onclick="sendNeededSms()">إرسال SMS بالقائمة</button>
          </div>
          <div id="needed_sms_result" style="margin-top:8px;font-size:13px"></div>
        </div>
        <script>
        function addNeeded(){{
          var v=document.getElementById('needed_input').value.trim();
          if(!v)return;
          fetch('/inventory/needed/add',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{item_text:v}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); }});
        }}
        function delNeeded(id){{
          fetch('/api/delete_needed_item',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{id:id}})}})
            .then(()=>location.reload());
        }}
        function sendNeededSms(){{
          var phone=document.getElementById('needed_contact').value;
          if(!phone){{ document.getElementById('needed_sms_result').textContent='الرجاء اختيار جهة اتصال'; return; }}
          var items=[...document.querySelectorAll('#needed_list li span')].map(s=>s.textContent);
          if(!items.length){{ document.getElementById('needed_sms_result').textContent='القائمة فارغة'; return; }}
          var msg='المواد المطلوبة من المستودع:\\n- '+items.join('\\n- ');
          document.getElementById('needed_sms_result').textContent='جاري الإرسال...';
          fetch('/api/send_sms',{{method:'POST',headers:{{'Content-Type':'application/json'}},body:JSON.stringify({{number:phone,message:msg}})}})
            .then(r=>r.json()).then(d=>{{ document.getElementById('needed_sms_result').textContent = d.ok ? '✅ تم الإرسال' : '❌ '+d.error; }});
        }}
        </script>"""

        self.html(self._hp("المستودع والموردون", f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>إجماليات المستودع</h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{ta:.2f}</div><div class="lbl">إجمالي قيمة المشتريات</div></div>
            <div class="fin-item"><div class="val" style="color:green">{pa:.2f}</div><div class="lbl">إجمالي المدفوع</div></div>
            <div class="fin-item"><div class="val" style="color:red">{ta-pa:.2f}</div><div class="lbl">إجمالي الباقي (دين)</div></div>
          </div></div>
        {suppliers_section}
        {needed_card}
        <div class="card"><h2>مشتريات المستودع ({len(rows)}) <span><a href='/inventory/new' class='btn btn-green btn-sm'>+ إدخال جديد</a></span></h2>
        <div class="search-bar"><input type="text" id="s" placeholder="بحث..." value="{search}" oninput="debounceSearch(this,'/inventory')" onkeydown="if(event.key=='Enter')location='/inventory?search='+encodeURIComponent(this.value)">
        <button class="btn btn-green" onclick="location='/inventory?search='+encodeURIComponent(document.getElementById('s').value)">بحث</button></div>
        <table><tr><th>التاريخ</th><th>المورد</th><th>المادة</th><th>الكمية</th><th>السعر الإجمالي</th><th>المدفوع</th><th>الباقي</th><th>ملاحظات</th><th></th></tr>
        {tr or "<tr><td colspan='9' style='text-align:center;color:#999;padding:20px'>لا توجد إدخالات</td></tr>"}
        </table></div>"""))

    # ── SUPPLIERS (الموردون) ────────────────────────────
    def _supplier_balance(self, conn, supplier_id=None):
        """Returns balance dict for one supplier or all suppliers combined."""
        where = f"WHERE supplier_id={supplier_id}" if supplier_id else ""
        total = _n(conn.execute(f"SELECT COALESCE(SUM(total_price),0) FROM inventory_entries {where}").fetchone()[0])
        paid  = _n(conn.execute(f"SELECT COALESCE(SUM(paid),0) FROM inventory_entries {where}").fetchone()[0])
        return dict(total=total, paid=paid, debt=total - paid)

    def pg_suppliers(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        suppliers = conn.execute("SELECT * FROM suppliers ORDER BY name").fetchall()

        rows_html = ''
        grand_total = grand_paid = grand_debt = 0
        for s in suppliers:
            b = self._supplier_balance(conn, s['id'])
            grand_total += b['total']; grand_paid += b['paid']; grand_debt += b['debt']
            debt_color = 'color:red' if b['debt'] > 0 else 'color:green'
            rows_html += (
                f"<tr><td><a href='/suppliers/{s['id']}'><strong>{s['name']}</strong></a></td>"
                f"<td>{s['phone'] or '—'}</td>"
                f"<td>{b['total']:,.0f}</td>"
                f"<td style='color:green'>{b['paid']:,.0f}</td>"
                f"<td style='{debt_color}'><strong>{b['debt']:,.0f}</strong></td>"
                f"<td><a href='/suppliers/{s['id']}' class='btn btn-blue btn-sm'>تفصيل</a> "
                f"<a href='/suppliers/{s['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a> "
                f"<button class='btn btn-red btn-sm' onclick=\"document.getElementById('delConfirm').dataset.id='{s['id']}';confirmDel('حذف المورد؟','/api/delete_supplier',true)\">حذف</button></td></tr>"
            )

        body = f"""{al(m)}{al(e,'error')}
        <div class="card">
          <h2>إجماليات الموردين</h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{grand_total:,.0f}</div><div class="lbl">إجمالي الفواتير</div></div>
            <div class="fin-item"><div class="val" style="color:green">{grand_paid:,.0f}</div><div class="lbl">إجمالي المدفوع</div></div>
            <div class="fin-item"><div class="val" style="color:red">{grand_debt:,.0f}</div><div class="lbl">إجمالي الديون المستحقة</div></div>
          </div>
        </div>
        <div class="card">
          <h2>الموردون ({len(suppliers)}) <a href='/suppliers/new' class='btn btn-green btn-sm'>+ مورد جديد</a></h2>
          <table>
            <tr><th>اسم المورد</th><th>الهاتف</th><th>إجمالي الفواتير</th><th>المدفوع</th><th>المتبقي (دين)</th><th></th></tr>
            {rows_html or "<tr><td colspan='6' style='text-align:center;color:#999;padding:16px'>لا يوجد موردون بعد</td></tr>"}
          </table>
        </div>"""
        self.html(self._hp("الموردون", body))

    def pg_supplier_detail(self, conn, supplier_id, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        s = conn.execute("SELECT * FROM suppliers WHERE id=?", (supplier_id,)).fetchone()
        if not s:
            self.html(self._hp("خطأ", "<div class='card'>المورد غير موجود</div>")); return
        b = self._supplier_balance(conn, supplier_id)
        entries = conn.execute(
            "SELECT * FROM inventory_entries WHERE supplier_id=? ORDER BY id DESC", (supplier_id,)).fetchall()

        rows_html = ''
        for r in entries:
            debt = _n(r['total_price']) - _n(r['paid'])
            badge = f"<span class='badge {'badge-red' if debt > 0 else 'badge-green'}'>{debt:,.0f}</span>"
            rows_html += (
                f"<tr><td>{r['entry_date'] or ''}</td>"
                f"<td>{r['item_name'] or ''}</td>"
                f"<td>{r['quantity'] or ''}</td>"
                f"<td>{_n(r['total_price']):,.0f}</td>"
                f"<td>{_n(r['paid']):,.0f}</td>"
                f"<td>{badge}</td>"
                f"<td>{r['notes'] or ''}</td>"
                f"<td><a href='/inventory/{r['id']}/edit' class='btn btn-gray btn-sm'>تعديل</a></td></tr>"
            )

        debt_color = 'color:red' if b['debt'] > 0 else 'color:green'
        body = f"""{al(m)}{al(e,'error')}
        <div class="card">
          <h2>🏭 {s['name']}</h2>
          <div style="font-size:13px;color:#666;margin-bottom:12px">
            {'📞 '+s['phone'] if s['phone'] else ''} {'| '+s['address'] if s['address'] else ''}
            {'| '+s['notes'] if s['notes'] else ''}
          </div>
          <div class="fin-row">
            <div class="fin-item"><div class="val">{b['total']:,.0f}</div><div class="lbl">إجمالي الفواتير (ل.س)</div></div>
            <div class="fin-item"><div class="val" style="color:green">{b['paid']:,.0f}</div><div class="lbl">المدفوع</div></div>
            <div class="fin-item"><div class="val" style="{debt_color}"><strong>{b['debt']:,.0f}</strong></div><div class="lbl">المتبقي (دين)</div></div>
          </div>
          <a href='/suppliers/{supplier_id}/edit' class='btn btn-gray btn-sm'>تعديل بيانات المورد</a>
          <a href='/inventory/new?supplier_id={supplier_id}' class='btn btn-green btn-sm'>+ فاتورة جديدة</a>
        </div>

        <div class="sec-box sec-3"><div class="sec-box-title">💳 تسجيل دفعة</div>
          <form method="POST" action="/suppliers/pay" class="form-row three">
            <input type="hidden" name="supplier_id" value="{supplier_id}">
            <div><label>المبلغ المدفوع (ل.س)</label><input name="amount" type="number" step="0.01" required></div>
            <div><label>ملاحظة (اختياري)</label><input name="notes" placeholder="مثل: دفعة نقدية، تحويل..."></div>
            <div style="display:flex;align-items:flex-end"><button class='btn btn-green'>💾 تسجيل الدفعة</button></div>
          </form>
        </div>

        <div class="card">
          <h2>الفواتير والإدخالات ({len(entries)})</h2>
          <table>
            <tr><th>التاريخ</th><th>المادة</th><th>الكمية</th><th>السعر الإجمالي</th><th>المدفوع</th><th>المتبقي</th><th>ملاحظات</th><th></th></tr>
            {rows_html or "<tr><td colspan='8' style='text-align:center;color:#999;padding:16px'>لا توجد إدخالات</td></tr>"}
          </table>
        </div>
        <a href='/suppliers' class='btn btn-gray no-print'>← قائمة الموردين</a>"""
        self.html(self._hp(f"المورد: {s['name']}", body))

    def pg_supplier_form(self, conn, supplier_id=None):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        s = {}
        extra_phones = []
        if supplier_id:
            row = conn.execute("SELECT * FROM suppliers WHERE id=?", (supplier_id,)).fetchone()
            if row: s = dict(row)
            extra_phones = conn.execute("SELECT * FROM supplier_phones WHERE supplier_id=? ORDER BY id", (supplier_id,)).fetchall()
        def lv(k): return str(s.get(k,'') or '')
        title = 'تعديل مورد' if supplier_id else 'إضافة مورد جديد'
        # Build extra phones rows
        phones_rows = ''.join(
            f'<div class="form-row extra-phone-row" style="margin-bottom:6px">'
            f'<div><input name="extra_phone[]" value="{p["phone"]}" placeholder="رقم هاتف إضافي"></div>'
            f'<div><input name="extra_phone_label[]" value="{p["label"] or ""}" placeholder="تسمية (اختياري، مثل: واتساب)"></div>'
            f'<div style="display:flex;align-items:flex-end"><button type="button" class="btn btn-red btn-sm" onclick="this.closest(\'.extra-phone-row\').remove()">حذف</button></div>'
            f'</div>'
            for p in extra_phones)
        body = f"""<div class="card"><h2>{title}</h2>
          <form id="mainForm" method="POST" action="/suppliers/save">
            {'<input type="hidden" name="id" value="'+str(supplier_id)+'">' if supplier_id else ''}
            <input type="hidden" name="return_to" value="{self._referer_path()}">
            <div class="form-row">
              <div><label>اسم المورد *</label><input name="name" value="{lv('name')}" required></div>
              <div><label>الهاتف الرئيسي</label><input name="phone" value="{lv('phone')}"></div>
            </div>
            <div class="sec-box sec-2"><div class="sec-box-title">📞 أرقام هاتف إضافية</div>
              <div id="extra_phones_wrap">{phones_rows}</div>
              <button type="button" class="btn btn-blue btn-sm" onclick="addPhoneRow()">+ إضافة رقم</button>
            </div>
            <div class="form-row one">
              <div><label>العنوان</label><input name="address" value="{lv('address')}"></div>
            </div>
            <div class="form-row one">
              <div><label>ملاحظات</label><textarea name="notes" rows="2">{lv('notes')}</textarea></div>
            </div>
            <div class="form-row">
              <div><label>حد الائتمان (ل.س، اختياري)</label><input name="credit_limit" type="number" step="0.01" value="{lv('credit_limit')}"></div>
            </div>
            <div style="margin-top:14px">
              <button type="submit" class="btn btn-green">💾 حفظ</button>
              <a href="/inventory" class="btn btn-gray">إلغاء</a>
            </div>
          </form>
        </div>
        <script>
        function addPhoneRow(){{
          var wrap=document.getElementById('extra_phones_wrap');
          var div=document.createElement('div'); div.className='form-row extra-phone-row'; div.style.marginBottom='6px';
          div.innerHTML='<div><input name="extra_phone[]" placeholder="رقم هاتف إضافي"></div>'+
            '<div><input name="extra_phone_label[]" placeholder="تسمية (اختياري، مثل: واتساب)"></div>'+
            '<div style="display:flex;align-items:flex-end"><button type="button" class="btn btn-red btn-sm" onclick="this.closest(\\".extra-phone-row\\").remove()">حذف</button></div>';
          wrap.appendChild(div);
        }}
        </script>"""
        self.html(self._hp(title, body))

    def pg_doctors(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        doctors = conn.execute("SELECT * FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()
        # Auto-import any doctors from sessions not yet in the table — but never
        # re-add a name the admin deliberately deleted (see doctor_exclusions).
        excluded_names = {r['name'] for r in conn.execute("SELECT name FROM doctor_exclusions").fetchall()}
        sess_docs = conn.execute(
            "SELECT DISTINCT referring_doctor FROM sessions "
            "WHERE referring_doctor IS NOT NULL AND referring_doctor != ''").fetchall()
        existing_names = {d['name'] for d in doctors}
        for sd in sess_docs:
            if sd['referring_doctor'] not in existing_names and sd['referring_doctor'] not in excluded_names:
                try:
                    conn.execute("INSERT OR IGNORE INTO doctors (name,created_at) VALUES (?,datetime('now'))",
                                 (sd['referring_doctor'],))
                except Exception: pass
        conn.commit()
        doctors = conn.execute("SELECT * FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()
        doctor_users = conn.execute("SELECT username,display_name,linked_doctor_name FROM users WHERE role='doctor'").fetchall()
        basis = self._get_setting(conn, 'commission_basis', 'total_paid')
        rows = ''
        for d in doctors:
            linked = next((u['username'] for u in doctor_users if u['linked_doctor_name'] == d['name']), '')
            user_opts = '<option value="">— بدون ربط —</option>' + ''.join(
                f'<option value="{u["username"]}" {"selected" if u["username"]==linked else ""}>{u["display_name"] or u["username"]}</option>'
                for u in doctor_users if not u['linked_doctor_name'] or u['linked_doctor_name'] == d['name'])
            photos = self.list_photos('doctor', d['id'])
            gallery = ''.join(self._thumb('doctor', d['id'], p['idx']) for p in photos)
            rows += f"""<div class="card" style="margin-bottom:10px">
              <form method="POST" action="/doctors/save" enctype="multipart/form-data">
                <input type="hidden" name="id" value="{d['id']}">
                <div class="form-row three">
                  <div><label>الاسم</label><input name="name" value="{d['name']}" required></div>
                  <div><label>الهاتف</label><input name="phone" value="{d['phone'] or ''}"></div>
                  <div><label>نسبة الحسم %</label><input type="number" name="commission_percent" value="{_n(d['commission_percent'])}" min="0" max="100" step="0.5"></div>
                  <div><label>الترتيب (الأصغر أولاً)</label><input type="number" name="sort_order" value="{int(d['sort_order'] or 0)}"></div>
                </div>
                <div class="form-row">
                  <div style="flex:2"><label>العنوان</label><input name="address" value="{d['address'] or ''}"></div>
                  <div><label>ربط بحساب دخول</label><select name="linked_username">{user_opts}</select></div>
                </div>
                <div class="form-row">
                  <div><label>إضافة صورة شهادة (تخرج/اختصاص/ترخيص)</label><input type="file" name="photo" accept="image/*" capture="environment"></div>
                </div>
                <div style="margin:8px 0">{gallery}</div>
                <button class="btn btn-blue btn-sm">💾 حفظ</button>
                <button type="button" class="btn btn-red btn-sm" onclick="document.getElementById('delConfirm').dataset.id='{d['id']}';confirmDel('حذف هذا الطبيب من القائمة؟','/api/delete_doctor',true)">حذف</button>
                <a href="/doctors/accounts/{quote(d['name'])}" class="btn btn-gray btn-sm">📋 جلسات الطبيب</a>
              </form></div>"""
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>⚙ طريقة احتساب حصة الأطباء (عامة لكل الأطباء)</h2>
          <form method="POST" action="/settings/commission_basis" class="form-row">
            <select name="commission_basis" onchange="this.form.submit()">
              <option value="total_paid" {'selected' if basis=='total_paid' else ''}>من المبلغ المدفوع (يُحسم عند كل دفعة فعلية)</option>
              <option value="total_cost" {'selected' if basis=='total_cost' else ''}>من تكلفة العلاج الكاملة (تُحسم دفعة واحدة كاملة)</option>
            </select>
          </form>
        </div>
        <div class="card"><h2>إضافة طبيب جديد للقائمة</h2>
          <form method="POST" action="/doctors/save" class="form-row">
            <div><label>اسم الطبيب *</label><input name="name" required placeholder="مثال: د. محمد علي"></div>
            <div><label>نسبة حسم الطبيب %</label><input type="number" name="commission_percent" min="0" max="100" step="0.5" value="0"></div>
            <div><label>الترتيب (الأصغر أولاً)</label><input type="number" name="sort_order" value="0"></div>
            <div style="display:flex;align-items:flex-end"><button class="btn btn-green">إضافة</button></div>
          </form>
        </div>
        <div class="card"><h2>قائمة الأطباء ({len(doctors)}) <a href="/doctors/accounts" class="btn btn-blue btn-sm">💰 حسابات الأطباء</a></h2></div>
        {rows or "<div class='card' style='text-align:center;color:#999;padding:16px'>لا يوجد أطباء في القائمة</div>"}
        <p style="color:#888;font-size:12px">هذه القائمة تتحكم بالخيارات المتاحة في خانة "الطبيب المعالج" عند إنشاء وتعديل الجلسات. نسبة الحسم تُحتسب تلقائياً من هنا فقط عند حفظ أي جلسة، ولا تظهر أو تُعدَّل داخل نموذج الجلسة نفسه.</p>"""
        self.html(self._hp("إدارة قائمة الأطباء", body))

    def _get_setting(self, conn, key, default=''):
        r = conn.execute("SELECT value FROM app_settings WHERE key=?", (key,)).fetchone()
        return r['value'] if r else default

    def _set_setting(self, conn, key, value):
        conn.execute("INSERT OR REPLACE INTO app_settings (key,value) VALUES (?,?)", (key, value))

    def _linked_doctor_name(self, conn):
        r = conn.execute("SELECT linked_doctor_name FROM users WHERE username=?", (self._current_user,)).fetchone()
        return r['linked_doctor_name'] if r and r['linked_doctor_name'] else None

    def _doctor_balance(self, conn, doctor_name):
        """Compute a doctor's commission account: total earned, total withdrawn,
        current balance, and number of distinct sessions that generated a
        commission entry."""
        earned = _n(conn.execute(
            "SELECT COALESCE(SUM(amount),0) FROM doctor_ledger WHERE doctor_name=? AND entry_type='commission'",
            (doctor_name,)).fetchone()[0])
        withdrawn = _n(conn.execute(
            "SELECT COALESCE(SUM(amount),0) FROM doctor_ledger WHERE doctor_name=? AND entry_type='withdrawal'",
            (doctor_name,)).fetchone()[0])
        sess_count = _i(conn.execute(
            "SELECT COUNT(DISTINCT session_id) FROM doctor_ledger WHERE doctor_name=? AND entry_type='commission' AND session_id IS NOT NULL",
            (doctor_name,)).fetchone()[0])
        return {'earned': earned, 'withdrawn': withdrawn, 'balance': round(earned - withdrawn, 2), 'sessions': sess_count}

    def pg_doctor_accounts(self, conn, m, e):
        is_admin = self._role() == 'admin'
        my_doctor = self._linked_doctor_name(conn)
        if not is_admin and not my_doctor:
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن أو للطبيب المرتبط بحسابه فقط</div></div>")); return
        doctors = [my_doctor] if not is_admin else [r['name'] for r in conn.execute("SELECT name FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()]
        rows = ''
        for dname in doctors:
            b = self._doctor_balance(conn, dname)
            withdraw_cell = f"""<form method="POST" action="/doctors/accounts/withdraw" style="display:flex;gap:4px;align-items:center"
                      onsubmit="return confirm('تأكيد سحب رصيد الطبيب {dname}؟')">
                    <input type="hidden" name="doctor_name" value="{dname}">
                    <input type="number" name="amount" placeholder="الكل" min="0" max="{b['balance']}" step="1" style="width:90px">
                    <label style="font-size:11px;display:flex;align-items:center;gap:3px;white-space:nowrap"><input type="checkbox" name="send_doctor_sms" value="1" style="width:auto"> SMS للطبيب</label>
                    <button class="btn btn-blue btn-sm" {'disabled' if b['balance']<=0 else ''}>سحب</button>
                    </form>""" if is_admin else '—'
            rows += f"""<tr>
                <td><a href="/doctors/accounts/{quote(dname)}">{dname}</a></td>
                <td>{b['sessions']}</td>
                <td>{_i(b['earned']):,} ل.س</td>
                <td>{_i(b['withdrawn']):,} ل.س</td>
                <td style="font-weight:bold;color:{'#1a6b3c' if b['balance']>0 else '#888'}">{_i(b['balance']):,} ل.س</td>
                <td>{withdraw_cell}</td>
                </tr>"""
        header_extra = '<a href="/doctors" class="btn btn-gray btn-sm">⚙ إدارة قائمة الأطباء</a>' if is_admin else ''
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>💰 حسابات الأطباء {header_extra}</h2>
        <p style="color:#888;font-size:12px">عند حفظ جلسة بها دفعة، يُضاف مبلغ حصة الطبيب المعالج تلقائياً لحسابه حسب نسبته المحددة من الإدارة، بينما يبقى كامل المبلغ محسوباً في حساب المريض. اضغط اسم الطبيب لعرض تفاصيل جلساته.</p>
        <table><tr><th>الطبيب</th><th>عدد الجلسات المحسوبة</th><th>إجمالي المكتسب</th><th>إجمالي المسحوب</th><th>الرصيد الحالي</th><th>سحب</th></tr>
        {rows or "<tr><td colspan='6' style='text-align:center;color:#999;padding:16px'>لا يوجد أطباء</td></tr>"}
        </table></div>"""
        self.html(self._hp("حسابات الأطباء", body))

    def pg_doctor_sessions(self, conn, doctor_name, m, e):
        is_admin = self._role() == 'admin'
        my_doctor = self._linked_doctor_name(conn)
        if not is_admin and my_doctor != doctor_name:
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>لا يمكنك عرض حسابات طبيب آخر</div></div>")); return
        drow = conn.execute("SELECT * FROM doctors WHERE name=?", (doctor_name,)).fetchone()
        comm_pct = _n(drow['commission_percent']) if drow else 0
        sessions = conn.execute(
            """SELECT id,start_datetime,patient_label,total_cost,total_paid,commission_amount
               FROM sessions WHERE referring_doctor=? ORDER BY start_datetime DESC""", (doctor_name,)).fetchall()
        b = self._doctor_balance(conn, doctor_name)
        rows = ''.join(
            f"<tr><td>{str(s['start_datetime'])[:16]}</td><td>{s['patient_label'] or ''}</td>"
            f"<td>{_i(s['total_cost']):,}</td><td>{_i(s['total_paid']):,}</td>"
            f"<td style='color:#1a6b3c;font-weight:bold'>{_i(s['commission_amount']):,}</td></tr>"
            for s in sessions if s['commission_amount'])
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>📋 جلسات {doctor_name}</h2>
          <p>نسبة الحسم الحالية: <b>{comm_pct}%</b> — إجمالي المكتسب: <b>{_i(b['earned']):,} ل.س</b> — الرصيد الحالي: <b>{_i(b['balance']):,} ل.س</b></p>
          <table><tr><th>التاريخ</th><th>المريض</th><th>تكلفة العلاج</th><th>المدفوع</th><th>حصة الطبيب</th></tr>
          {rows or "<tr><td colspan='5' style='text-align:center;color:#999;padding:16px'>لا توجد جلسات محسوبة بعد</td></tr>"}
          </table>
        </div>
        <a href="/doctors/accounts" class="btn btn-gray">⬅ رجوع لحسابات الأطباء</a>"""
        self.html(self._hp(f"جلسات {doctor_name}", body))

    def pg_staff(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        staff = conn.execute("SELECT * FROM staff_members WHERE active=1 ORDER BY name").fetchall()
        taken_usernames = {s['linked_username'] for s in staff if s['linked_username']}
        all_users = conn.execute("SELECT username,display_name,role FROM users WHERE role IN ('assistant','receptionist')").fetchall()
        rows = ''
        for s in staff:
            user_opts = '<option value="">— بدون ربط —</option>' + ''.join(
                f'<option value="{u["username"]}" {"selected" if u["username"]==s["linked_username"] else ""}>{u["display_name"] or u["username"]} ({u["role"]})</option>'
                for u in all_users if u['username'] not in taken_usernames or u['username'] == s['linked_username'])
            rows += f"""<div class="card" style="margin-bottom:10px">
              <form method="POST" action="/staff/save">
                <input type="hidden" name="id" value="{s['id']}">
                <div class="form-row three">
                  <div><label>الاسم</label><input name="name" value="{s['name']}" required></div>
                  <div><label>الوظيفة</label><input name="position" value="{s['position'] or ''}" placeholder="مساعدة / سكرتيرة"></div>
                  <div><label>الراتب الشهري</label><input type="number" name="monthly_salary" value="{_n(s['monthly_salary'])}" min="0" step="1000"></div>
                </div>
                <div class="form-row">
                  <div><label>الهاتف</label><input name="phone" value="{s['phone'] or ''}"></div>
                  <div><label>ربط بحساب دخول</label><select name="linked_username">{user_opts}</select></div>
                </div>
                <button class="btn btn-blue btn-sm">💾 حفظ</button>
                <button type="button" class="btn btn-red btn-sm" onclick="if(confirm('حذف {s['name']} من الطاقم؟')){{
                  fetch('/staff/deactivate',{{method:'POST',headers:{{'Content-Type':'application/x-www-form-urlencoded'}},body:'id={s['id']}'}}).then(()=>location.reload());
                }}">حذف</button>
              </form></div>"""
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>➕ إضافة عضو طاقم جديد</h2>
          <form method="POST" action="/staff/save" class="form-row">
            <div><label>الاسم *</label><input name="name" required></div>
            <div><label>الوظيفة</label><input name="position" placeholder="مساعدة / سكرتيرة"></div>
            <div><label>الراتب الشهري</label><input type="number" name="monthly_salary" min="0" step="1000" value="0"></div>
            <div style="display:flex;align-items:flex-end"><button class="btn btn-green">إضافة</button></div>
          </form>
        </div>
        <div class="card"><h2>الطاقم ({len(staff)}) <a href="/payroll" class="btn btn-blue btn-sm">📅 مستحقات نهاية الشهر</a></h2></div>
        {rows or "<div class='card' style='text-align:center;color:#999;padding:16px'>لا يوجد طاقم مسجّل بعد</div>"}"""
        self.html(self._hp("إدارة الطاقم والرواتب", body))

    def pg_payroll(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        from datetime import date as _date
        import calendar as _cal
        today = _date.today()
        cur_period = today.strftime('%Y-%m')
        days_in_month = _cal.monthrange(today.year, today.month)[1]
        is_last_days = (days_in_month - today.day) < 2
        # Staff salaries due this period
        staff = conn.execute("SELECT * FROM staff_members WHERE active=1 ORDER BY name").fetchall()
        staff_rows = ''
        staff_due_total = 0
        for s in staff:
            paid = conn.execute(
                "SELECT COALESCE(SUM(amount),0) FROM staff_ledger WHERE staff_id=? AND entry_type='payment' AND period=?",
                (s['id'], cur_period)).fetchone()[0]
            due = max(0, _n(s['monthly_salary']) - _n(paid))
            if due: staff_due_total += due
            staff_rows += f"""<tr><td>{s['name']}</td><td>{s['position'] or ''}</td>
                <td>{_i(s['monthly_salary']):,}</td><td>{_i(paid):,}</td>
                <td style="font-weight:bold;color:{'#c0392b' if due>0 else '#1a6b3c'}">{_i(due):,}</td>
                <td>{f'''<form method="POST" action="/staff/pay" style="display:flex;gap:4px" onsubmit="return confirm('تسجيل دفع راتب {s['name']}؟')">
                    <input type="hidden" name="staff_id" value="{s['id']}"><input type="hidden" name="period" value="{cur_period}">
                    <input type="number" name="amount" value="{_i(due)}" style="width:90px">
                    <button class="btn btn-blue btn-sm">دفع</button></form>''' if due>0 else '✔ مدفوع'}</td></tr>"""
        # Doctors with an outstanding (unpaid) commission balance
        doctors = conn.execute("SELECT name FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()
        doc_rows = ''
        doc_due_total = 0
        for d in doctors:
            b = self._doctor_balance(conn, d['name'])
            if b['balance'] > 0:
                doc_due_total += b['balance']
                doc_rows += f"""<tr><td><a href="/doctors/accounts/{quote(d['name'])}">{d['name']}</a></td>
                    <td>{b['sessions']}</td><td>{_i(b['earned']):,}</td>
                    <td style="font-weight:bold;color:#c0392b">{_i(b['balance']):,}</td>
                    <td><a href="/doctors/accounts" class="btn btn-blue btn-sm">تسوية من حسابات الأطباء</a></td></tr>"""
        banner = (f'<div class="alert alert-error">⏰ نحن ضمن آخر يومين من الشهر — راجع مستحقات نهاية الشهر أدناه.</div>'
                  if is_last_days else '')
        body = f"""{al(m)}{al(e,'error')}{banner}
        <div class="card"><h2>💵 رواتب الطاقم — {cur_period}</h2>
          <table><tr><th>الاسم</th><th>الوظيفة</th><th>الراتب</th><th>المدفوع</th><th>المتبقي</th><th></th></tr>
          {staff_rows or "<tr><td colspan='6' style='text-align:center;color:#999;padding:16px'>لا يوجد طاقم</td></tr>"}
          </table>
          <p style="margin-top:8px"><b>إجمالي رواتب الطاقم المتبقية هذا الشهر: {_i(staff_due_total):,} ل.س</b></p>
        </div>
        <div class="card"><h2>👨‍⚕️ حصص الأطباء غير المسحوبة</h2>
          <table><tr><th>الطبيب</th><th>عدد الجلسات</th><th>إجمالي المكتسب</th><th>الرصيد المستحق</th><th></th></tr>
          {doc_rows or "<tr><td colspan='5' style='text-align:center;color:#999;padding:16px'>لا توجد أرصدة مستحقة</td></tr>"}
          </table>
          <p style="margin-top:8px"><b>إجمالي حصص الأطباء المستحقة: {_i(doc_due_total):,} ل.س</b></p>
        </div>
        <p style="margin-top:8px;font-size:15px"><b>إجمالي كل المستحقات لهذا الشهر: {_i(staff_due_total + doc_due_total):,} ل.س</b></p>"""
        self.html(self._hp("مستحقات نهاية الشهر", body))

    def pg_clinic_hours(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        clinics = conn.execute("SELECT clinic_number, label FROM clinic_numbers ORDER BY clinic_number").fetchall()
        if not clinics: clinics = [{'clinic_number': 1, 'label': 'عيادة 1'}]
        clinic_opts = ''.join(f'<option value="{c["clinic_number"]}">{c["label"]}</option>' for c in clinics)
        ar_days = ['الاثنين', 'الثلاثاء', 'الأربعاء', 'الخميس', 'الجمعة', 'السبت', 'الأحد']
        day_opts = ''.join(f'<option value="{i}">{name}</option>' for i, name in enumerate(ar_days))

        rows_data = conn.execute(
            "SELECT ch.*, COALESCE(cn.label,'عيادة '||ch.clinic_number) AS clinic_label "
            "FROM clinic_hours ch LEFT JOIN clinic_numbers cn ON cn.clinic_number = ch.clinic_number "
            "ORDER BY ch.clinic_number, ch.day_of_week, ch.start_time").fetchall()
        rows = ''.join(
            f"<tr><td>{r['clinic_label']}</td><td>{ar_days[r['day_of_week']]}</td>"
            f"<td>{r['start_time']}</td><td>{r['end_time']}</td>"
            f"<td><button class='btn btn-red btn-sm' onclick=\"document.getElementById('delConfirm').dataset.id='{r['id']}';confirmDel('حذف هذا الدوام؟','/api/delete_clinic_hour',true)\">حذف</button></td></tr>"
            for r in rows_data)

        # Which clinics currently have at least one shift configured, for the notice below
        configured_clinics = {r['clinic_number'] for r in rows_data}
        unconfigured = [c for c in clinics if c['clinic_number'] not in configured_clinics]
        notice = ''
        if unconfigured:
            names = '، '.join(c['label'] for c in unconfigured)
            notice = (f"<div class='alert' style='background:#eef3fb;color:#1a4d7a;border:1px solid #cfe0f5'>"
                      f"ℹ️ لا توجد ساعات دوام محددة بعد لـ: {names} — البحث عن موعد فارغ لهذه العيادة يعتبر كل الأوقات متاحة حالياً "
                      f"(بدون أي قيد) إلى أن تضيف دواماً لها.</div>")

        body = f"""{al(m)}{al(e,'error')}
        {notice}
        <div class="card"><h2>إضافة دوام رسمي</h2>
          <form method="POST" action="/clinic-hours/save" class="form-row three">
            <div><label>العيادة</label><select name="clinic_number">{clinic_opts}</select></div>
            <div><label>اليوم</label><select name="day_of_week">{day_opts}</select></div>
            <div><label>من</label><input type="time" name="start_time" required></div>
            <div><label>إلى</label><input type="time" name="end_time" required></div>
            <div style="display:flex;align-items:flex-end"><button class="btn btn-green">إضافة الدوام</button></div>
          </form>
          <p style="color:#7c8b83;font-size:12px;margin-top:8px">
            يمكن إضافة أكثر من دوام لنفس اليوم (مثلاً دوام صباحي ودوام مسائي).
            هذه الساعات تُستخدم فقط عند البحث عن "أقرب موعد فارغ" (في المساعد الذكي ونافذة اختيار الموعد) —
            ولا تمنع إطلاقاً إدخال جلسة أو موعد يدوياً في أي وقت آخر.
          </p>
        </div>
        <div class="card"><h2>الدوام الحالي ({len(rows_data)})</h2>
          <table><tr><th>العيادة</th><th>اليوم</th><th>من</th><th>إلى</th><th></th></tr>
          {rows or "<tr><td colspan='5' style='text-align:center;color:#999;padding:16px'>لا يوجد دوام محدد لأي عيادة — كل الأوقات مفتوحة للبحث حالياً</td></tr>"}
          </table>
        </div>"""
        self.html(self._hp("ساعات الدوام الرسمية", body))

    def pg_inventory_contacts(self, conn, m, e):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        contacts = conn.execute("SELECT * FROM inventory_contacts ORDER BY name").fetchall()
        tr = ''.join(
            f'<tr><td>{c["name"]}</td><td>{c["phone"]}</td>'
            f'<td><button class="btn btn-red btn-sm" onclick="document.getElementById(\'delConfirm\').dataset.id=\'{c["id"]}\';confirmDel(\'حذف جهة الاتصال؟\',\'/api/delete_contact\',true)">حذف</button></td></tr>'
            for c in contacts)
        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>إضافة جهة اتصال للمستودع</h2>
        <form method="POST" action="/inventory/contacts/save" class="form-row three">
          <div><label>الاسم</label><input name="name" required></div>
          <div><label>رقم الهاتف</label><input name="phone" required></div>
          <div style="display:flex;align-items:flex-end"><button class="btn btn-green">إضافة</button></div>
        </form></div>
        <div class="card"><h2>جهات الاتصال ({len(contacts)})</h2>
        <table><tr><th>الاسم</th><th>الرقم</th><th></th></tr>
        {tr or "<tr><td colspan='3' style='text-align:center;color:#999;padding:20px'>لا توجد جهات اتصال</td></tr>"}
        </table></div>
        <a href="/inventory" class="btn btn-gray">عودة للمستودع</a>"""
        self.html(self._hp("جهات اتصال المستودع", body))

    def pg_inventory_form(self, conn, inv_id=None):
        from urllib.parse import parse_qs, urlparse as _up2
        qs2 = parse_qs(_up2(self.path).query)
        pre_supplier = qs2.get('supplier_id', [''])[0]
        inv = {}
        if inv_id:
            row = conn.execute("SELECT * FROM inventory_entries WHERE id=?", (inv_id,)).fetchone()
            if row: inv = dict(row)
        def lv(k): return str(inv.get(k,'') or '')
        cur_supplier = inv.get('supplier_id') or pre_supplier or ''
        suppliers = conn.execute("SELECT id, name FROM suppliers ORDER BY name").fetchall()
        sup_opts = '<option value="">— بدون مورد —</option>' + ''.join(
            f'<option value="{s["id"]}" {"selected" if str(s["id"])==str(cur_supplier) else ""}>{s["name"]}</option>'
            for s in suppliers)
        title = 'تعديل إدخال مستودع' if inv_id else 'إضافة مشترى جديد للمستودع'
        back = f'/suppliers/{cur_supplier}' if cur_supplier and not inv_id else '/inventory'
        body = f"""<div class="card"><h2>{title}</h2>
        <form id="mainForm" method="POST" action="/inventory/save">
        {f'<input type="hidden" name="id" value="{inv_id}">' if inv_id else ''}
        <input type="hidden" name="return_to" value="{self._referer_path() or back}">
        <div class="form-row">
          <div><label>المورد</label><select name="supplier_id">{sup_opts}</select></div>
          <div><label>اسم المادة / البيان *</label><input name="item_name" value="{lv('item_name')}" required></div>
        </div>
        <div class="form-row">
          <div><label>الكمية</label><input name="quantity" value="{lv('quantity')}"></div>
          <div><label>التاريخ</label><input name="entry_date" type="date" value="{lv('entry_date') or date.today().isoformat()}"></div>
        </div>
        <div class="form-row">
          <div><label>السعر الإجمالي (ل.س)</label><input name="total_price" type="number" step="0.01" value="{lv('total_price')}"></div>
          <div><label>المدفوع (ل.س)</label><input name="paid" type="number" step="0.01" value="{lv('paid')}"></div>
        </div>
        <div><label>ملاحظات</label><textarea name="notes" rows="2">{lv('notes')}</textarea></div>
        <div style="margin-top:14px"><button class="btn btn-green">💾 حفظ</button> <a href="{back}" class="btn btn-gray">إلغاء</a></div>
        </form></div>"""
        self.html(self._hp(title, body))

    # ── TREASURY (الصندوق المالي) ──────────────────────
    def _get_doctors_list(self, conn):
        """Return list of doctor names from managed table, merged with session history."""
        db_docs = [r['name'] for r in conn.execute("SELECT name FROM doctors ORDER BY COALESCE(sort_order,0), name").fetchall()]
        sess_docs = [r['referring_doctor'] for r in conn.execute(
            "SELECT DISTINCT referring_doctor FROM sessions WHERE referring_doctor IS NOT NULL AND referring_doctor!='' ORDER BY referring_doctor").fetchall()]
        return list(dict.fromkeys(db_docs + sess_docs))

    def _eff_paid(self, r):
        """Effective paid for a session row: total_paid if set, else sum of individual paid_* fields.
        Mirrors the logic used on the /sessions totals so figures match across the app."""
        def _ns(v):
            try: return float(v) if v is not None and str(v).strip() not in ('', 'None') else 0.0
            except: return 0.0
        tp = _ns(r['total_paid'])
        if tp: return tp
        return sum(_ns(r[k]) for k in ('paid_endo','paid_resto','paid_prosthetic','paid_extraction',
                                        'paid_child','paid_surgery','paid_perio','paid_exam') if k in r.keys())

    def _eff_duration(self, r):
        """Effective session duration in minutes: use session_duration if it's a sane value
        (1–480 min), otherwise fall back to session_period (the scheduled slot length)."""
        def _ns(v):
            try: return float(v) if v is not None and str(v).strip() not in ('', 'None') else 0.0
            except: return 0.0
        dur = _ns(r['session_duration']) if 'session_duration' in r.keys() else 0.0
        if 0 < dur <= 480:
            return dur, False  # (minutes, was_invalid)
        period = _ns(r['session_period']) if 'session_period' in r.keys() else 0.0
        if 0 < period <= 480:
            return period, True
        return 0.0, True

    def _treasury_balance(self, conn):
        """Compute OVERALL (unfiltered) treasury totals — used for withdrawals / dev fund control.
        SYP-based; lab payments are USD and shown separately."""
        sessions_rows = conn.execute("SELECT * FROM sessions").fetchall()
        income = sum(self._eff_paid(r) for r in sessions_rows)
        inv_paid = _n(conn.execute("SELECT COALESCE(SUM(paid),0) FROM inventory_entries").fetchone()[0])
        lab_paid_usd = _n(conn.execute("SELECT COALESCE(SUM(paid),0) FROM lab_orders").fetchone()[0])

        def t_sum(etype):
            return _n(conn.execute("SELECT COALESCE(SUM(amount),0) FROM treasury_entries WHERE entry_type=?", (etype,)).fetchone()[0])

        salary = t_sum('salary')
        maintenance = t_sum('maintenance')
        other = t_sum('other_expense')
        withdrawals = t_sum('withdrawal')
        dev_contrib = t_sum('dev_contribution')
        dev_withdraw = t_sum('dev_withdrawal')

        total_expenses_syp = inv_paid + salary + maintenance + other
        profit = income - total_expenses_syp
        main_balance = profit - withdrawals - dev_contrib
        if main_balance < 0: main_balance = 0
        dev_balance = dev_contrib - dev_withdraw
        if dev_balance < 0: dev_balance = 0
        return dict(income=income, inv_paid=inv_paid, lab_paid_usd=lab_paid_usd, salary=salary,
                    maintenance=maintenance, other=other, total_expenses_syp=total_expenses_syp,
                    profit=profit, withdrawals=withdrawals, dev_contrib=dev_contrib,
                    dev_withdraw=dev_withdraw, main_balance=main_balance, dev_balance=dev_balance)

    def _treasury_period_summary(self, conn, date_from, date_to, doctor):
        """Filtered summary (income/expenses) over a period and/or by referring doctor.
        Used for display only — does NOT affect the running balance used for withdrawals."""
        conditions, values = [], []
        if date_from:
            conditions.append("start_datetime >= ?"); values.append(date_from + ' 00:00:00')
        if date_to:
            conditions.append("start_datetime <= ?"); values.append(date_to + ' 23:59:59')
        if doctor:
            conditions.append("referring_doctor LIKE ?"); values.append(f'%{doctor}%')
        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''
        sess_rows = conn.execute(f"SELECT * FROM sessions {where}", values).fetchall()
        income = sum(self._eff_paid(r) for r in sess_rows)
        sum_cost = sum(_n(r['total_cost']) for r in sess_rows)

        # Expense-side date filtering uses entry_date on inventory/treasury tables
        econd, evals = [], []
        if date_from: econd.append("entry_date >= ?"); evals.append(date_from)
        if date_to: econd.append("entry_date <= ?"); evals.append(date_to)
        ewhere = ('WHERE ' + ' AND '.join(econd)) if econd else ''
        inv_paid = _n(conn.execute(f"SELECT COALESCE(SUM(paid),0) FROM inventory_entries {ewhere}", evals).fetchone()[0])

        def t_sum_period(etype):
            cond = econd + ["entry_type=?"]; vals = evals + [etype]
            w = 'WHERE ' + ' AND '.join(cond)
            return _n(conn.execute(f"SELECT COALESCE(SUM(amount),0) FROM treasury_entries {w}", vals).fetchone()[0])

        salary = t_sum_period('salary')
        maintenance = t_sum_period('maintenance')
        other = t_sum_period('other_expense')
        expenses = inv_paid + salary + maintenance + other
        return dict(income=income, sum_cost=sum_cost, inv_paid=inv_paid, salary=salary,
                    maintenance=maintenance, other=other, expenses=expenses, profit=income - expenses,
                    count=len(sess_rows))

    def pg_treasury(self, conn, m, e):
        if not self._can('access_treasury'):
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للأدمن فقط</div></div>")); return
        from urllib.parse import parse_qs, urlparse as _up
        qs2 = parse_qs(_up(self.path).query)
        qg = lambda k: unquote(qs2.get(k, [''])[0])
        date_from = qg('date_from'); date_to = qg('date_to'); f_doctor = qg('doctor')
        filter_active = bool(date_from or date_to or f_doctor)

        b = self._treasury_balance(conn)
        rows = conn.execute("SELECT * FROM treasury_entries ORDER BY id DESC LIMIT 100").fetchall()
        type_labels = {'salary':'راتب','maintenance':'صيانة','other_expense':'مصروف إضافي',
                       'withdrawal':'سحب رئيسي','dev_contribution':'تحويل لصندوق التطوير','dev_withdrawal':'سحب من صندوق التطوير'}
        tr = ''.join([
            '<tr><td>'+(r['entry_date'] or '')+'</td>'
            '<td>'+type_labels.get(r['entry_type'], r['entry_type'])+'</td>'
            '<td>'+str(round(_n(r['amount']),2))+'</td>'
            '<td>'+(('<span class="badge badge-green">للتطوير</span> ' if r['is_dev_purpose'] else '')+(r['description'] or ''))+'</td>'
            '<td>'+(r['created_by'] or '')+'</td></tr>' for r in rows])

        # Filtered period summary block
        filter_html = ''
        if True:
            p = self._treasury_period_summary(conn, date_from, date_to, f_doctor)
            filter_html = f"""
        <div class="card"><h2>مجموع الواردات حسب الفترة / الطبيب
          <small style="font-size:11px;color:#888">({'نتائج مصفاة' if filter_active else 'كل الفترات'})</small></h2>
          <form method="GET" action="/treasury" class="form-row three">
            <div><label>من تاريخ</label><input type="date" name="date_from" value="{date_from}"></div>
            <div><label>إلى تاريخ</label><input type="date" name="date_to" value="{date_to}"></div>
            <div><label>الطبيب المعالج</label><select name="doctor" style="width:100%%">
              <option value="">كل الأطباء</option>
              {''.join(f'<option value="{d}" {"selected" if f_doctor==d else ""}>{d}</option>' for d in self._get_doctors_list(conn))}
            </select></div>
          </form>
          <div style="display:flex;gap:8px;margin:8px 0 14px">
            <button class="btn btn-green btn-sm" onclick="location.href='/treasury?date_from='+document.querySelector('[name=date_from]').value+'&date_to='+document.querySelector('[name=date_to]').value+'&doctor='+encodeURIComponent(document.querySelector('[name=doctor]').value)">فلتر</button>
            <a href="/treasury" class="btn btn-gray btn-sm">إعادة</a>
          </div>
          <div class="fin-row">
            <div class="fin-item"><div class="val" style="color:green">{p['income']:,.0f}</div><div class="lbl">الوارد ({p['count']} جلسة)</div></div>
            <div class="fin-item"><div class="val" style="color:red">{p['expenses']:,.0f}</div><div class="lbl">الصادر للفترة</div></div>
            <div class="fin-item"><div class="val">{p['profit']:,.0f}</div><div class="lbl">صافي الفترة</div></div>
          </div>
        </div>"""

        body = f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>ملخص الصندوق المالي (ل.س) <small style="font-size:11px;color:#888">(إجمالي عام — كل الفترات)</small></h2>
          <div class="fin-row">
            <div class="fin-item"><div class="val" style="color:green">{b['income']:,.0f}</div><div class="lbl">الوارد (مدفوعات المرضى)</div></div>
            <div class="fin-item"><div class="val" style="color:red">{b['total_expenses_syp']:,.0f}</div><div class="lbl">الصادر (مستودع+رواتب+صيانة+أخرى)</div></div>
            <div class="fin-item"><div class="val">{b['profit']:,.0f}</div><div class="lbl">الربح</div></div>
          </div>
          <div class="fin-row">
            <div class="fin-item"><div class="val" style="color:#2980b9">{b['main_balance']:,.0f}</div><div class="lbl">الرصيد المتاح للسحب</div></div>
            <div class="fin-item"><div class="val" style="color:#e67e22">{b['dev_balance']:,.0f}</div><div class="lbl">رصيد صندوق التطوير (20%)</div></div>
            <div class="fin-item"><div class="val">{b['lab_paid_usd']:,.2f}$</div><div class="lbl">مدفوع للمخبر (دولار، منفصل)</div></div>
          </div>
          <div style="font-size:12px;color:#888;margin-top:8px">تفصيل الصادر: مستودع {b['inv_paid']:,.0f} | رواتب {b['salary']:,.0f} | صيانة {b['maintenance']:,.0f} | أخرى {b['other']:,.0f}</div>
        </div>
        {filter_html}

        <div class="card"><h2>مسؤول الحسابات ورسائل السحب</h2>
          <form method="POST" action="/treasury/accounting_phone/save" class="form-row two">
            <div><label>رقم هاتف مسؤول الحسابات</label><input name="accounting_phone" value="{_html.escape(self._get_setting(conn,'accounting_phone',''))}" placeholder="مثال: 09xxxxxxxx" dir="ltr"></div>
            <div style="display:flex;align-items:end"><button class="btn btn-green">حفظ رقم مسؤول الحسابات</button></div>
          </form>
          <small style="color:#777">سيُرسل إشعار تلقائي إلى هذا الرقم عند سحب مبلغ من حساب حصة طبيب.</small>
        </div>
        <div class="card"><h2>عمليات السحب</h2>
          <div style="display:flex;gap:10px;flex-wrap:wrap;margin-bottom:10px">
            <form method="POST" action="/treasury/withdraw_main" onsubmit="return confirm('سيتم سحب الرصيد بالكامل ما عدا 20% (تحوّل تلقائياً لصندوق التطوير). متابعة؟')">
              <button class="btn btn-blue">سحب الرصيد الرئيسي بالكامل</button>
            </form>
          </div>
          <form method="POST" action="/treasury/withdraw_dev">
            <div class="form-row three">
              <div><label>المبلغ (من صندوق التطوير)</label><input name="amount" type="number" step="0.01" required></div>
              <div><label>السبب</label><input name="reason" required></div>
              <div><label>سحب لغرض التطوير؟</label>
                <select name="is_dev_purpose"><option value="1">نعم — تطوير البرنامج</option><option value="">لا — غرض آخر</option></select>
              </div>
            </div>
            <button class="btn btn-orange">سحب من صندوق التطوير</button>
          </form>
        </div>

        <div class="card"><h2>إضافة مصروف</h2>
          <form method="POST" action="/treasury/add_expense">
            <div class="form-row three">
              <div><label>النوع</label>
                <select name="entry_type">
                  <option value="salary">راتب</option>
                  <option value="maintenance">صيانة</option>
                  <option value="other_expense">مصروف إضافي</option>
                </select>
              </div>
              <div><label>المبلغ</label><input name="amount" type="number" step="0.01" required></div>
              <div><label>الوصف</label><input name="description"></div>
            </div>
            <button class="btn btn-green">إضافة</button>
          </form>
        </div>

        <div class="card"><h2>سجل حركات الصندوق (آخر 100)</h2>
        <table><tr><th>التاريخ</th><th>النوع</th><th>المبلغ</th><th>الوصف</th><th>بواسطة</th></tr>
        {tr or "<tr><td colspan='5' style='text-align:center;color:#999;padding:20px'>لا توجد حركات</td></tr>"}
        </table></div>"""
        self.html(self._hp("الصندوق المالي", body))

    def pg_users(self, conn, m='', e=''):
        if self._role() != 'admin':
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>هذه الصفحة للمدير فقط</div></div>"))
            return
        users = conn.execute("SELECT * FROM users ORDER BY id").fetchall()
        # Clinic numbers management
        clinics = conn.execute("SELECT * FROM clinic_numbers ORDER BY clinic_number").fetchall()
        # SMS appointment-sync settings
        _sms_sync_on = sms_sync_enabled(conn)
        _outbox_general_on = _outbox_enabled(conn, 'general')
        _outbox_sync_on = _outbox_enabled(conn, 'sync')
        _local_phone_row = conn.execute("SELECT value FROM app_settings WHERE key='local_phone_number'").fetchone()
        _local_phone = _local_phone_row['value'] if _local_phone_row else ''
        _local_sim = device_has_sim()
        _email_on = conn.execute("SELECT value FROM app_settings WHERE key='email_sync_enabled'").fetchone()
        _email_on = bool(_email_on and _email_on['value'] == '1')
        _email_addr = conn.execute("SELECT value FROM app_settings WHERE key='email_sync_address'").fetchone()
        _email_addr = _email_addr['value'] if _email_addr else ''
        _email_pass = conn.execute("SELECT value FROM app_settings WHERE key='email_sync_password'").fetchone()
        _email_pass = _email_pass['value'] if _email_pass else ''
        _email_imap_host = conn.execute("SELECT value FROM app_settings WHERE key='email_sync_imap_host'").fetchone()
        _email_imap_host = _email_imap_host['value'] if _email_imap_host else 'imap.gmail.com'
        _email_smtp_host = conn.execute("SELECT value FROM app_settings WHERE key='email_sync_smtp_host'").fetchone()
        _email_smtp_host = _email_smtp_host['value'] if _email_smtp_host else 'smtp.gmail.com'
        sms_devices = conn.execute("SELECT * FROM sms_sync_devices ORDER BY id").fetchall()
        _sms_dev_rows = []
        for d in sms_devices:
            _sel_checked = 'checked' if d['selected'] else ''
            _on_lan = sms_sync_device_is_on_lan(conn, d['phone_number'])
            _status_html = ('<span style="color:#1a8f3c">● متصل الآن (واي فاي)</span>' if _on_lan
                             else '<span style="color:#999">○ غير متصل حالياً</span>')
            _sms_dev_rows.append(
                '<tr><td>' + _html.escape(str(d['phone_number'])) + '</td><td>' + _html.escape(str(d['label'] or '')) + '</td>'
                '<td style="font-size:12px">' + _status_html + '</td>'
                '<td style="text-align:center"><input type="checkbox" ' + _sel_checked +
                ' onchange="toggleSmsDevice(' + str(d['id']) + ',this.checked)"></td>'
                '<td><button onclick="delSmsDevice(' + str(d['id']) + ')" class="btn btn-red btn-sm">حذف</button></td></tr>')
        sms_dev_rows_html = ''.join(_sms_dev_rows)
        _ch = []
        for c in clinics:
            _ch.append('<tr><td>' + str(c["clinic_number"]) + '</td><td>' + (c["label"] or "") + '</td>'
                       '<td><button onclick="delClinic(' + str(c["id"]) + ',' + str(c["clinic_number"]) + ')" class="btn btn-red btn-sm">حذف</button></td></tr>')
        clinic_rows_html = ''.join(_ch)
        rows_html = ''
        role_labels = {'admin':'مدير','doctor':'طبيب','assistant':'مساعد','receptionist':'موظف استقبال'}
        for u in users:
            uid = u['id']
            uname = u['username']
            dname = (u['display_name'] or '').replace("'", "")
            urole = u['role'] or 'assistant'
            active = u['active']
            created = (u['created_at'] or '')[:10]
            badge = 'badge-green' if active else 'badge-red'
            status = 'نشط' if active else 'معطل'
            rlabel = role_labels.get(urole, urole)
            rows_html += (
                '<tr>'
                f'<td>{uname}</td>'
                f'<td>{u["display_name"] or "—"}</td>'
                f'<td><span class="badge" style="background:#e8f0fe;color:#1a73e8">{rlabel}</span></td>'
                f'<td><span class="badge {badge}">{status}</span></td>'
                f'<td>{created}</td>'
                '<td>'
                f'<button onclick="editUser({uid},\'{uname}\',\'{dname}\',\'{urole}\',{active})" class="btn btn-gray btn-sm">تعديل</button> '
                f'<button onclick="delUser({uid},\'{uname}\')" class="btn btn-red btn-sm">حذف</button>'
                '</td></tr>'
            )
        self.html(self._hp("المستخدمون", f"""{al(m)}{al(e,'error')}
        <div class="card"><h2>إدارة المستخدمين
          <button onclick="editUser(0,'','','assistant',1)" class="btn btn-green btn-sm">+ مستخدم جديد</button>
        </h2>
        <p style="font-size:12px;color:#888;margin-bottom:12px">كلمة مرور المدير الافتراضية: <code>admin123</code> — يُرجى تغييرها فور تسجيل الدخول.</p>
        <table><tr><th>اسم المستخدم</th><th>الاسم الكامل</th><th>الدور</th><th>الحالة</th><th>تاريخ الإنشاء</th><th></th></tr>
        {rows_html or "<tr><td colspan='6' style='text-align:center;color:#999;padding:20px'>لا يوجد مستخدمون</td></tr>"}
        </table></div>
        <div class="card"><h2>أرقام العيادات
          <button onclick="document.getElementById('addClinicBox').style.display=''" class="btn btn-green btn-sm">+ إضافة عيادة</button>
        </h2>
        <div id="addClinicBox" style="display:none;margin-bottom:12px;display:flex;gap:8px">
          <input type="number" id="newClinicNum" placeholder="رقم العيادة" style="width:120px">
          <input type="text" id="newClinicLabel" placeholder="اسم العيادة (اختياري)" style="width:180px">
          <button class="btn btn-green btn-sm" onclick="addClinic()">إضافة</button>
        </div>
        <table><tr><th>رقم العيادة</th><th>الاسم</th><th></th></tr>
        {clinic_rows_html or "<tr><td colspan='3' style='text-align:center;color:#999;padding:12px'>لا توجد عيادات</td></tr>"}
        </table></div>

        <div class="card"><h2>📱 مزامنة المواعيد بين الأجهزة عبر SMS</h2>
        <p style="font-size:12px;color:#888;margin-bottom:10px">
          عند إضافة موعد مستقبلي على هذا الجهاز، تُرسل رسالة نصية تلقائياً للأجهزة المحدَّدة أدناه
          فتُضيف الموعد لديها أيضاً — حتى لو لم تكن على نفس شبكة الواي فاي. يعمل هذا بالتوازي مع
          مزامنة الشبكة المحلية الحالية، وهو اختياري بالكامل.</p>
        <div style="margin-bottom:14px;display:flex;align-items:center;gap:8px">
          <input type="checkbox" id="smsSyncEnabled" {'checked' if _sms_sync_on else ''}
            onchange="toggleSmsSync(this.checked)" style="width:auto">
          <label for="smsSyncEnabled" style="margin:0;font-weight:bold">تفعيل مزامنة المواعيد عبر SMS</label>
        </div>
        <div style="margin-bottom:10px;display:flex;gap:8px;flex-wrap:wrap">
          <input type="text" id="newSmsNumber" placeholder="رقم هاتف الجهاز الآخر (مثال: 0999xxxxxx)" style="width:220px">
          <input type="text" id="newSmsLabel" placeholder="تسمية (اختياري، مثال: جهاز الاستقبال)" style="width:200px">
          <button class="btn btn-green btn-sm" onclick="addSmsDevice()">+ إضافة رقم</button>
        </div>
        <p style="font-size:12px;color:#888;margin-bottom:6px">حدِّد الأرقام التي تريد إرسال مواعيد جديدة إليها (checkbox خاص بكل رقم):</p>
        <table><tr><th>الرقم</th><th>التسمية</th><th>حالة الشبكة</th><th>إرسال المواعيد إليه</th><th></th></tr>
        {sms_dev_rows_html or "<tr><td colspan='5' style='text-align:center;color:#999;padding:12px'>لا توجد أرقام مسجَّلة بعد</td></tr>"}
        </table></div>

        <div class="card"><h2>📡 صندوق الإرسال — للأجهزة بلا شريحة SIM</h2>
        <p style="font-size:12px;color:#888;margin-bottom:10px">
          هذا الجهاز {'<b style="color:#1a8f3c">يملك شريحة SIM جاهزة</b>' if _local_sim else '<b style="color:#c0392b">لا يملك شريحة SIM حالياً</b>'} (يُفحص تلقائياً).
          إن لم يوجد SIM، ولم يكن الإرسال المباشر ممكناً، تُفعِّل الخيارات أدناه إرسال الرسالة عبر
          جهاز آخر على نفس الواي فاي يملك SIM، أو تخزينها لإعادة المحاولة عند توفر الواي فاي.</p>
        <div style="margin-bottom:10px;display:flex;align-items:center;gap:8px">
          <input type="checkbox" id="outboxGeneral" {'checked' if _outbox_general_on else ''}
            onchange="toggleOutbox('general', this.checked)" style="width:auto">
          <label for="outboxGeneral" style="margin:0">تفعيل صندوق الإرسال لرسائل المرضى/الموردين العادية</label>
        </div>
        <div style="margin-bottom:14px;display:flex;align-items:center;gap:8px">
          <input type="checkbox" id="outboxSync" {'checked' if _outbox_sync_on else ''}
            onchange="toggleOutbox('sync', this.checked)" style="width:auto">
          <label for="outboxSync" style="margin:0">تفعيل صندوق الإرسال لرسائل مزامنة المواعيد</label>
        </div>
        <div style="display:flex;align-items:center;gap:8px">
          <input type="text" id="localPhoneNumber" value="{_html.escape(_local_phone)}"
            placeholder="رقم شريحة هذا الجهاز (إن وُجدت) — لإتاحته كجهاز ترحيل لغيره" style="width:260px">
          <button class="btn btn-green btn-sm" onclick="saveLocalPhone()">حفظ</button>
        </div></div>

        <div class="card"><h2>📧 مزامنة كاملة عبر البريد الإلكتروني (بلا شبكة محلية)</h2>
        <p style="font-size:12px;color:#888;margin-bottom:10px">
          بديل يعمل حتى لو لم تكن الأجهزة على نفس الواي فاي إطلاقاً — يكفي اتصال إنترنت لكل جهاز
          بشكل منفصل. تُزامَن كل البيانات (وليس فقط المواعيد) والصور أيضاً، عبر صندوق بريد واحد
          مشترك تُدخِل بياناته على كل الأجهزة المشارِكة. استخدم "كلمة مرور تطبيق" وليس كلمة مرور
          الحساب العادية (Gmail مثلاً يتطلب ذلك). المزامنة أبطأ من الشبكة المحلية (كل دقيقة تقريباً).</p>
        <div style="margin-bottom:14px;display:flex;align-items:center;gap:8px">
          <input type="checkbox" id="emailSyncEnabled" {'checked' if _email_on else ''}
            onchange="toggleEmailSync(this.checked)" style="width:auto">
          <label for="emailSyncEnabled" style="margin:0;font-weight:bold">تفعيل المزامنة عبر البريد الإلكتروني</label>
        </div>
        <div class="form-row three" style="margin-bottom:8px">
          <div><label>عنوان البريد المشترك</label><input type="text" id="emailAddr" value="{_html.escape(_email_addr)}" placeholder="clinic.sync@gmail.com"></div>
          <div><label>كلمة مرور التطبيق</label><input type="password" id="emailPass" value="{_html.escape(_email_pass)}" placeholder="App Password"></div>
          <div><label>خادم IMAP (للاستقبال)</label><input type="text" id="emailImapHost" value="{_html.escape(_email_imap_host)}"></div>
        </div>
        <div class="form-row three" style="margin-bottom:10px">
          <div><label>خادم SMTP (للإرسال)</label><input type="text" id="emailSmtpHost" value="{_html.escape(_email_smtp_host)}"></div>
        </div>
        <button class="btn btn-green btn-sm" onclick="saveEmailSync()">حفظ إعدادات البريد</button>
        </div>

        <div class="modal" id="userModal">
          <div class="modal-box" style="max-width:420px">
            <h3 id="userModalTitle">إضافة مستخدم</h3>
            <form method="POST" action="/users/save">
            <input type="hidden" name="id" id="u_id">
            <div style="margin-bottom:10px"><label>اسم المستخدم *</label>
              <input name="username" id="u_uname" required autocomplete="off"></div>
            <div style="margin-bottom:10px"><label>الاسم الكامل (للعرض)</label>
              <input name="display_name" id="u_dname" autocomplete="off"></div>
            <div style="margin-bottom:10px"><label>الدور</label>
              <select name="role" id="u_role">
                <option value="admin">مدير</option>
                <option value="doctor">طبيب</option>
                <option value="assistant">مساعد</option>
                <option value="receptionist">موظف استقبال</option>
              </select></div>
            <div style="margin-bottom:10px"><label>كلمة المرور
              <span id="u_pw_hint" style="color:#888;font-size:11px">(فارغة = لا تغيير)</span></label>
              <input name="password" id="u_pw" type="password" autocomplete="new-password"></div>
            <div style="margin-bottom:14px;display:flex;align-items:center;gap:8px">
              <input type="checkbox" name="active" id="u_active" value="1" style="width:auto">
              <label for="u_active" style="margin:0;font-weight:normal">مستخدم نشط</label>
            </div>
            <div class="modal-btns">
              <button type="submit" class="btn btn-green">💾 حفظ</button>
              <button type="button" class="btn btn-gray"
                onclick="document.getElementById('userModal').style.display='none'">إلغاء</button>
            </div>
            </form>
          </div>
        </div>
        <script>
        function editUser(id, uname, dname, role, active) {{
          document.getElementById('u_id').value = id || '';
          document.getElementById('u_uname').value = uname || '';
          document.getElementById('u_dname').value = dname || '';
          document.getElementById('u_role').value = role || 'assistant';
          document.getElementById('u_pw').value = '';
          document.getElementById('u_active').checked = !!active;
          document.getElementById('u_pw_hint').style.display = id ? '' : 'none';
          document.getElementById('userModalTitle').textContent =
            id ? 'تعديل المستخدم' : 'إضافة مستخدم جديد';
          document.getElementById('userModal').style.display = 'flex';
        }}
        function delUser(id, uname) {{
          document.getElementById('delMsg').textContent = 'حذف المستخدم ' + uname + '؟';
          document.getElementById('delModal').style.display = 'flex';
          document.getElementById('delConfirm').onclick = function() {{
            fetch('/api/delete_user', {{method:'POST',
              headers:{{'Content-Type':'application/json'}},
              body:JSON.stringify({{id:id}})}})
              .then(r=>r.json()).then(d=>{{
                document.getElementById('delModal').style.display='none';
                if(d.ok) location.reload(); else alert(d.error||'خطأ');
              }});
          }};
        }}
        function addClinic() {{
          var num = document.getElementById('newClinicNum').value.trim();
          var lbl = document.getElementById('newClinicLabel').value.trim();
          if(!num) {{ alert('أدخل رقم العيادة'); return; }}
          fetch('/api/add_clinic', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{clinic_number:parseInt(num), label:lbl}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'خطأ'); }});
        }}
        function delClinic(id, num) {{
          if(!confirm('حذف العيادة رقم ' + num + '؟')) return;
          fetch('/api/delete_clinic', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{id:id}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'خطأ'); }});
        }}
        function toggleSmsSync(checked) {{
          fetch('/api/sms_sync_toggle', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{enabled: checked ? '1' : '0'}})}})
            .then(r=>r.json()).then(d=>{{ if(!d.ok) alert(d.error||'خطأ'); }});
        }}
        function addSmsDevice() {{
          var num = document.getElementById('newSmsNumber').value.trim();
          var lbl = document.getElementById('newSmsLabel').value.trim();
          if(!num) {{ alert('أدخل رقم الهاتف'); return; }}
          fetch('/api/sms_sync_add_device', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{phone_number:num, label:lbl}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'خطأ'); }});
        }}
        function toggleSmsDevice(id, checked) {{
          fetch('/api/sms_sync_toggle_device', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{id:id, selected: checked ? '1' : '0'}})}})
            .then(r=>r.json()).then(d=>{{ if(!d.ok) alert(d.error||'خطأ'); }});
        }}
        function delSmsDevice(id) {{
          if(!confirm('حذف هذا الرقم من قائمة مزامنة SMS؟')) return;
          fetch('/api/sms_sync_delete_device', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{id:id}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) location.reload(); else alert(d.error||'خطأ'); }});
        }}
        function toggleOutbox(feature, checked) {{
          fetch('/api/sms_outbox_toggle', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{feature:feature, enabled: checked ? '1' : '0'}})}})
            .then(r=>r.json()).then(d=>{{ if(!d.ok) alert(d.error||'خطأ'); }});
        }}
        function saveLocalPhone() {{
          var num = document.getElementById('localPhoneNumber').value.trim();
          fetch('/api/save_local_phone', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{phone_number:num}})}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) alert('تم الحفظ'); else alert(d.error||'خطأ'); }});
        }}
        function toggleEmailSync(checked) {{
          fetch('/api/email_sync_toggle', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify({{enabled: checked ? '1' : '0'}})}})
            .then(r=>r.json()).then(d=>{{ if(!d.ok) alert(d.error||'خطأ'); }});
        }}
        function saveEmailSync() {{
          var payload = {{
            address: document.getElementById('emailAddr').value.trim(),
            password: document.getElementById('emailPass').value,
            imap_host: document.getElementById('emailImapHost').value.trim(),
            smtp_host: document.getElementById('emailSmtpHost').value.trim()
          }};
          fetch('/api/email_sync_save', {{method:'POST', headers:{{'Content-Type':'application/json'}},
            body:JSON.stringify(payload)}})
            .then(r=>r.json()).then(d=>{{ if(d.ok) alert('تم الحفظ'); else alert(d.error||'خطأ'); }});
        }}
        </script>"""))

    def pg_audit(self, conn, f_table='', date_from='', date_to=''):
        if not self._can('view_logs'):
            self.html(self._hp("غير مصرح", "<div class='card'><div class='alert alert-error'>سجل النشاط للمدير فقط</div></div>")); return
        conditions = []
        values = []
        if f_table:
            conditions.append("table_name = ?")
            values.append(f_table)
        if date_from:
            conditions.append("ts >= ?")
            values.append(date_from + ' 00:00:00')
        if date_to:
            conditions.append("ts <= ?")
            values.append(date_to + ' 23:59:59')
        where = ('WHERE ' + ' AND '.join(conditions)) if conditions else ''
        try:
            rows = conn.execute(f"SELECT * FROM audit_log {where} ORDER BY ts DESC LIMIT 500", values).fetchall()
        except Exception:
            rows = []
        action_colors = {
            'CREATE': '#d4edda', 'EDIT': '#fff3cd', 'DELETE': '#f8d7da',
            'IMPORT': '#cce5ff', 'IMPORT_SUMMARY': '#e2d9f3'
        }
        table_opts = '<option value="">— كل الجداول —</option>' + ''.join(
            f'<option value="{t}" {"selected" if f_table==t else ""}'
            f'>{t}</option>'
            for t in ['sessions', 'patients', 'lab_orders', 'lab_pricelist'])
        tr = ''.join([
            '<tr style="background:' + action_colors.get(str(r['action']), 'white') + '">'
            '<td style="font-size:12px;white-space:nowrap">' + str(r['ts'] or '')[:16] + '</td>'
            '<td><span class="badge" style="background:' + action_colors.get(str(r['action']), '#eee') + '">' + str(r['action'] or '') + '</span></td>'
            '<td>' + str(r['table_name'] or '') + '</td>'
            '<td style="font-size:12px">' + str(r['record_id'] or '') + '</td>'
            '<td>' + str(r['user_name'] or '') + '</td>'
            '<td style="font-size:12px;max-width:300px;overflow:hidden">' + str(r['details'] or '') + '</td>'
            '</tr>'
            for r in rows
        ])
        self.html(self._hp("سجل النشاط", f"""
        <div class="card"><h2>سجل النشاط ({len(rows)} سجل)</h2>
        <form method="GET" action="/audit" style="display:flex;gap:10px;flex-wrap:wrap;margin-bottom:14px;align-items:flex-end">
          <div><label style="font-size:11px;display:block;margin-bottom:3px">\u0627\u0644\u062c\u062f\u0648\u0644</label>
            <select name="table" style="padding:6px;border:1px solid #ccc;border-radius:4px">{table_opts}</select></div>
          <div><label style="font-size:11px;display:block;margin-bottom:3px">\u0645\u0646 \u062a\u0627\u0631\u064a\u062e</label>
            <input type="date" name="date_from" value="{date_from}" style="padding:6px;border:1px solid #ccc;border-radius:4px"></div>
          <div><label style="font-size:11px;display:block;margin-bottom:3px">\u0625\u0644\u0649 \u062a\u0627\u0631\u064a\u062e</label>
            <input type="date" name="date_to" value="{date_to}" style="padding:6px;border:1px solid #ccc;border-radius:4px"></div>
          <button type="submit" class="btn btn-green">\u0628\u062d\u062b</button>
          <a href="/audit" class="btn btn-gray">\u0625\u0639\u0627\u062f\u0629 \u062a\u0639\u064a\u064a\u0646</a>
        </form>
        <table><tr><th>\u0627\u0644\u062a\u0627\u0631\u064a\u062e</th><th>\u0627\u0644\u0625\u062c\u0631\u0627\u0621</th><th>\u0627\u0644\u062c\u062f\u0648\u0644</th><th>ID</th><th>\u0627\u0644\u0645\u0633\u062a\u062e\u062f\u0645</th><th>\u0627\u0644\u062a\u0641\u0627\u0635\u064a\u0644</th></tr>
        {tr or "<tr><td colspan='6' style='text-align:center;color:#999;padding:20px'>\u0644\u0627 \u062a\u0648\u062c\u062f \u0633\u062c\u0644\u0627\u062a</td></tr>"}
        </table></div>"""))

    def pg_export(self, conn):
        self.html(self._hp("تصدير البيانات", """
        <div class="card"><h2>تصدير البيانات</h2>
        <p style="margin-bottom:16px;color:#555">اختر الجدول الذي تريد تصديره كملف CSV:</p>
        <div style="display:flex;gap:10px;flex-wrap:wrap">
          <a href="/export/patients" class="btn btn-green">📥 تصدير المرضى</a>
          <a href="/export/sessions" class="btn btn-blue">📥 تصدير الجلسات</a>
          <a href="/export/lab_orders" class="btn btn-orange">📥 تصدير أعمال المخبر</a>
          <a href="/export/lab_pricelist" class="btn btn-gray">📥 تصدير نشرة الأسعار</a>
          <a href="/export/all_sql" class="btn btn-red">📥 تصدير قاعدة البيانات كاملة (SQL)</a>
        </div></div>
        <div class="card"><h2>استيراد البيانات</h2>
        <p style="margin-bottom:12px;color:#555">استيراد من ملف CSV. لن يتم تكرار الإدخالات الموجودة.</p>
        <form id="importForm">
        <div class="form-row">
          <div><label>نوع البيانات</label>
            <select id="importTable">
              <option value="patients">المرضى</option>
              <option value="sessions">الجلسات</option>
              <option value="lab_orders">أعمال المخبر</option>
              <option value="lab_pricelist">نشرة الأسعار</option>
            </select>
          </div>
          <div><label>ملف CSV</label><input type="file" id="importFile" accept=".csv"></div>
        </div>
        <button type="button" class="btn btn-green" onclick="doImport()">📤 استيراد</button>
        </form>
        <div id="importResult" style="margin-top:12px;font-size:13px"></div>
        </div>
        <script>
        async function doImport(){
          var file=document.getElementById('importFile').files[0];
          var table=document.getElementById('importTable').value;
          if(!file){alert('اختر ملفاً أولاً');return;}
          var text=await file.text();
          document.getElementById('importResult').textContent='جاري الاستيراد...';
          fetch('/import/upload',{method:'POST',headers:{'Content-Type':'application/json'},
            body:JSON.stringify({table:table,csv:text,mode:'upsert'})})
            .then(r=>r.json()).then(d=>{
              if(d.ok){
                var msg='✅ تم الاستيراد: '+d.imported+' سجل جديد';
                if(d.updated) msg+=', '+d.updated+' محدَّث';
                if(d.skipped) msg+=', '+d.skipped+' فشل';
                document.getElementById('importResult').textContent=msg;
              } else {
                document.getElementById('importResult').textContent='❌ '+d.error;
              }
            }).catch(e=>document.getElementById('importResult').textContent='خطأ: '+e);
        }
        </script>"""))

    def do_export(self, conn, table):
        import csv, io
        allowed = {'patients','sessions','lab_orders','lab_pricelist'}
        if table == 'all_sql':
            # Export full SQL dump
            lines = []
            for t in allowed:
                rows = conn.execute(f"SELECT * FROM {t}").fetchall()
                if not rows: continue
                cols = rows[0].keys()
                lines.append(f"-- Table: {t}")
                for row in rows:
                    vals = ','.join(["'"+str(v).replace("'","''")+"'" if v is not None else 'NULL' for v in row])
                    lines.append(f"INSERT OR IGNORE INTO {t} VALUES ({vals});")
            data = chr(10).join(lines).encode('utf-8')
            self.send_response(200)
            self.send_header('Content-Type', 'text/plain; charset=utf-8')
            self.send_header('Content-Disposition', f'attachment; filename="clinic_backup.sql"')
            self.send_header('Content-Length', len(data))
            self.end_headers(); self.wfile.write(data); return
        if table not in allowed:
            self.html(self._hp("خطأ", "<div class='card'>جدول غير موجود</div>")); return
        rows = conn.execute(f"SELECT * FROM {table}").fetchall()
        out = io.StringIO()
        if rows:
            writer = csv.DictWriter(out, fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows([dict(r) for r in rows])
        data = out.getvalue().encode('utf-8-sig')
        self.send_response(200)
        self.send_header('Content-Type', 'text/csv; charset=utf-8')
        self.send_header('Content-Disposition', f'attachment; filename="{table}.csv"')
        self.send_header('Content-Length', len(data))
        self.end_headers(); self.wfile.write(data)

    def pg_import(self):
        self.redir('/export')

    def do_import(self, conn, data):
        import csv, io, hashlib
        # Memento Database exports Arabic column names — map them to DB English names
        COL_MAP = {
            # patients
            'رقم المريض':'patient_number','الاسم':'first_name','اسم الأب':'father_name',
            'اسم الأم':'mother_name','الكنية':'family_name','رقم الهاتف':'phone',
            'معلومات الاتصال':'contact_info','تاريخ الميلاد':'dob',
            # sessions (Memento export columns)
            'العيادة':'patient_label','Start':'start_datetime',
            'الطبيب المحول':'referring_doctor','رقم السن المعالج':'tooth_number',
            'عدد الأسنان المعالجة':'teeth_count','المعالجة':'treatment_type',
            'نوع المعالجة اللبية':'endo_type','مرحلة المعالجة اللبية':'endo_stage',
            'عدد الأقنية':'canal_count','الأقنية الموجودة':'canals_present',
            'نوع المعالجة الترميمية':'resto_type','نوع المادة الترميمية':'resto_material',
            'حجم الحفرة الترميمية':'cavity_size','مرحلة التعويض':'prosthetic_stage',
            'التعويض':'prosthetic_work','اللون':'color','نوع القلع':'extraction_type',
            'نوع الجراحة':'surgery_type','نوع معالجة الطفل':'child_treatment_type',
            'مرحلة معالجة الطفل':'child_treatment_stage','سمات':'features',
            'مدة الجلسة':'session_duration','التكلفة اليدوية':'manual_cost',
            'تكاليف إضافية':'extra_costs','حسم':'discount',
            'المدفوع للمعالجة اللبية':'paid_endo',
            'المدفوع للمعالجة الترميمية':'paid_resto',
            'المدفوع للمعالجة التعويضية':'paid_prosthetic',
            'المدفوع للقلع':'paid_extraction','المدفوع للمعالجة للطفل':'paid_child',
            'المدفوع للمعالجة الجراحية':'paid_surgery',
            'المدفوع للمعالجة حول السنية':'paid_perio','المدفوع للفحص':'paid_exam',
            'التكاليف':'total_cost','الباقي':'remaining',
            'Description':'description',
            # lab_orders (Memento export)
            'رقم الطلب':'id','المخبر':'lab_name','العمل مخبر ياسر':'work_type',
            'عدد القطع':'pieces_count','رقم السن':'tooth_number',
            'تاريخ الإرسال':'send_date','السعر ياسر':'price_yasser',
            'المدفوع لمخبر ياسر':'paid_yasser','السعر مجموع':'total_price',
            # lab_pricelist
            'العمل':'work_name','التكلفة':'cost_usd',
            # generic fallbacks
            'اسم المخبر':'lab_name','نوع العمل':'work_type','تاريخ الطلب':'order_date',
            'تاريخ التسليم':'delivery_date','السعر الإجمالي':'total_price',
            'المدفوع للمخبر':'paid','العملة':'currency','السعر':'price','الوحدة':'unit',
            'المريض':'patient_label','نوع العلاج':'treatment_type',
            'رقم السن (lab)':'tooth_number',
        }
        # Columns to skip entirely
        IGNORE_COLS = {
            '18','17','16','15','14','13','12','11','10',
            'تكلفة المعالجة اللبية المؤتمتة','تكلفة المعالجة الترميمية المؤتمتة',
            'تكلفة المعالجة الترميميةالتيجانية المؤتمتة','تكلفة المعالجة الجراحية المؤتمتة',
            'تكلفة معالجة القلع المؤتمتة','تكلفة معالجة الأطفال المؤتمتة',
            'تكلفة المعالجة حول السنية المؤتمتة',
            'طول B','النقطة المرجعية B','طول L','النقطة المرجعية L',
            'طول P','النقطة المرجعية P','طول M','النقطة المرجعية M',
            'طول D','النقطة المرجعية D','طول MB','النقطة المرجعية MB',
            'طول ML','النقطة المرجعية ML','طول DB','النقطة المرجعية DB',
            'طول DL','النقطة المرجعية DL','طول MB2','النقطة المرجعية MB2',
            'طول MM','النقطة المرجعية MM','طول MD','طول DB2','طول P2',
            'صورة','الجلسات 2026',
            # 'المدفوع' maps to total_paid for sessions — handled via COL_MAP
        }
        # DATE_COLS: these must be parsed with parse_memento_date
        DATE_COLS = {'start_datetime', 'dob', 'send_date', 'order_date', 'delivery_date'}

        table = data.get('table','')
        csv_text = data.get('csv','')
        mode = data.get('mode', 'upsert')
        allowed = {'patients','sessions','lab_orders','lab_pricelist'}
        if table not in allowed:
            self.jsn({'ok':False,'error':'جدول غير مسموح'}); return

        now_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        source_name = 'web_import'

        # Load existing import hashes to avoid re-importing
        try:
            existing_hashes = {r[0] for r in conn.execute("SELECT hash FROM import_hashes")}
        except Exception:
            existing_hashes = set()

        try:
            reader = csv.DictReader(io.StringIO(csv_text))
            rows = list(reader)
            imported = updated = skipped = 0
            for row in rows:
                # Remap Arabic Memento column names to English DB names
                remapped = {}
                for k, v in row.items():
                    k_stripped = k.strip()
                    if k_stripped in IGNORE_COLS:
                        continue
                    db_col = COL_MAP.get(k_stripped, k_stripped)
                    # Fix dates: parse Memento DD/MM/YYYY format
                    if db_col in DATE_COLS and v and str(v).strip():
                        v = parse_memento_date(v) or v
                    remapped[db_col] = v

                # Remove empty string values
                clean = {k: v for k, v in remapped.items() if v is not None and str(v).strip() != ''}
                if not clean: continue

                # ── Compute stable import hash for dedup ──
                if table == 'sessions':
                    pl = clean.get('patient_label', '')
                    dt = clean.get('start_datetime', '')
                    tn = clean.get('tooth_number', '')
                    tt = clean.get('treatment_type', '')
                    cost = clean.get('manual_cost', '')
                    if dt:
                        dedup_key = f"{pl}||{dt}||{tn}||{tt}"
                    else:
                        dedup_key = f"{pl}||{tn}||{tt}||{cost}"
                    import_hash = hashlib.sha256(dedup_key.encode('utf-8')).hexdigest()

                    if import_hash in existing_hashes and mode != 'upsert':
                        skipped += 1
                        try:
                            conn.execute("""INSERT INTO import_conflicts
                                (table_name,row_data_json,import_hash,reason,source_file,created_at)
                                VALUES (?,?,?,?,?,?)""",
                                (table, json.dumps(clean, ensure_ascii=False), import_hash,
                                 'duplicate_hash', source_name, now_str))
                        except Exception: pass
                        continue

                    # Also generate row_hash for session identity inside DB
                    if 'row_hash' not in clean:
                        clean['row_hash'] = hashlib.md5(dedup_key.encode()).hexdigest()
                    clean['import_hash'] = import_hash
                    clean['created_by'] = 'import'
                    clean['created_at'] = now_str

                    # ── Resolve patient_number from patient_label string ──
                    # Memento stores "997 اسم المريض" — extract the leading number
                    if 'patient_label' in clean and not clean.get('patient_number'):
                        try:
                            pnum_from_label = int(str(clean['patient_label']).strip().split()[0])
                            clean['patient_number'] = pnum_from_label
                        except Exception:
                            pass

                    # ── Sanity-check session_duration: source data sometimes has garbage
                    # values (e.g. from old Memento exports). Don't let them poison the DB —
                    # null the field, keep the session, and log the original value so the
                    # admin can review/correct it from "جودة البيانات".
                    if clean.get('session_duration') not in (None, ''):
                        try:
                            _dv = float(str(clean['session_duration']).replace(',', '').strip())
                        except Exception:
                            _dv = None
                        if _dv is None or not (0 < _dv <= 480):
                            try:
                                conn.execute("""INSERT INTO import_conflicts
                                    (table_name,row_data_json,import_hash,reason,source_file,created_at)
                                    VALUES (?,?,?,?,?,?)""",
                                    (table, json.dumps({'patient_label': clean.get('patient_label',''),
                                                         'start_datetime': clean.get('start_datetime',''),
                                                         'original_session_duration': clean.get('session_duration')},
                                                        ensure_ascii=False),
                                     import_hash, 'invalid_session_duration_sanitized', source_name, now_str))
                            except Exception: pass
                            clean['session_duration'] = None

                elif table == 'lab_orders':
                    dedup_key = f"{clean.get('patient_label','')}{clean.get('lab_name','')}{clean.get('work_type','')}{clean.get('send_date','')}"
                    import_hash = hashlib.sha256(dedup_key.encode('utf-8')).hexdigest()
                    if import_hash in existing_hashes and mode != 'upsert':
                        skipped += 1
                        try:
                            conn.execute("""INSERT INTO import_conflicts
                                (table_name,row_data_json,import_hash,reason,source_file,created_at)
                                VALUES (?,?,?,?,?,?)""",
                                (table, json.dumps(clean, ensure_ascii=False), import_hash,
                                 'duplicate_hash', source_name, now_str))
                        except Exception: pass
                        continue
                    if 'row_hash' not in clean:
                        clean['row_hash'] = hashlib.md5(dedup_key.encode()).hexdigest()
                    clean['created_by'] = 'import'
                    clean['created_at'] = now_str

                elif table == 'patients':
                    pnum = str(clean.get('patient_number', '')).strip()
                    import_hash = hashlib.sha256(f"patient||{pnum}".encode()).hexdigest()
                    # For patients: always allow upsert by patient_number (don't skip)
                else:
                    import_hash = None

                # Assign imported laboratory rows/prices to an explicit laboratory account.
                if table == 'lab_orders' and not clean.get('lab_id'):
                    _ln = str(clean.get('lab_name') or 'مخبر غير محدد').strip()
                    conn.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES(?)", (_ln,))
                    _lr = conn.execute("SELECT id FROM lab_accounts WHERE name=?", (_ln,)).fetchone()
                    if _lr: clean['lab_id'] = _lr[0]
                    clean['lab_name'] = _ln
                if table == 'lab_pricelist' and not clean.get('lab_id'):
                    conn.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES('مخبر غير محدد')")
                    _lr = conn.execute("SELECT id FROM lab_accounts WHERE name='مخبر غير محدد'").fetchone()
                    if _lr: clean['lab_id'] = _lr[0]

                # Remove 'المدفوع' leftover key if it slipped through (maps ambiguously)
                clean.pop('المدفوع', None)

                # Only keep columns that actually exist in the DB table
                try:
                    db_cols_info = conn.execute(f"PRAGMA table_info({table})").fetchall()
                    valid_cols = {r[1] for r in db_cols_info}
                    clean = {k: v for k, v in clean.items() if k in valid_cols}
                except Exception:
                    pass

                if not clean: skipped += 1; continue

                cols = ', '.join(clean.keys())
                vals = ', '.join(['?' for _ in clean])

                try:
                    if mode == 'skip' or (table == 'sessions' and mode != 'upsert'):
                        conn.execute(f"INSERT OR IGNORE INTO {table} ({cols}) VALUES ({vals})", list(clean.values()))
                        ch = conn.execute("SELECT changes()").fetchone()[0]
                        if ch:
                            imported += 1
                            # Record hash so re-running file won't re-import
                            if import_hash:
                                try:
                                    conn.execute(
                                        "INSERT OR IGNORE INTO import_hashes (hash,imported_at,source_file) VALUES (?,?,?)",
                                        (import_hash, now_str, source_name))
                                    existing_hashes.add(import_hash)
                                except Exception:
                                    pass
                            audit(conn, 'IMPORT', table, clean.get('row_hash','')[:12] if 'row_hash' in clean else '', 'import',
                                  f'from {source_name}: {clean.get("patient_label","") or clean.get("first_name","")}')
                        else:
                            skipped += 1
                    elif table in ('sessions', 'lab_orders') and mode == 'upsert':
                        # No UNIQUE constraint on row_hash, so "INSERT OR REPLACE" wouldn't actually
                        # match existing rows — update explicitly by row_hash instead. This is what
                        # lets the admin fix already-imported bad data by re-importing a corrected CSV.
                        existing_row = None
                        if 'row_hash' in clean:
                            existing_row = conn.execute(f"SELECT id FROM {table} WHERE row_hash=?", (clean['row_hash'],)).fetchone()
                        if existing_row:
                            set_cols = ', '.join(f"{k}=?" for k in clean.keys() if k != 'id')
                            set_vals = [v for k, v in clean.items() if k != 'id']
                            conn.execute(f"UPDATE {table} SET {set_cols} WHERE id=?", set_vals + [existing_row[0]])
                            updated += 1
                            audit(conn, 'IMPORT_UPDATE', table, existing_row[0], 'import',
                                  f'corrected via re-import: {clean.get("patient_label","")}')
                        else:
                            conn.execute(f"INSERT OR IGNORE INTO {table} ({cols}) VALUES ({vals})", list(clean.values()))
                            ch = conn.execute("SELECT changes()").fetchone()[0]
                            if ch:
                                imported += 1
                                if import_hash:
                                    try:
                                        conn.execute(
                                            "INSERT OR IGNORE INTO import_hashes (hash,imported_at,source_file) VALUES (?,?,?)",
                                            (import_hash, now_str, source_name))
                                        existing_hashes.add(import_hash)
                                    except Exception:
                                        pass
                                audit(conn, 'IMPORT', table, '', 'import',
                                      f'from {source_name}: {clean.get("patient_label","")}')
                            else:
                                skipped += 1
                    else:
                        # upsert mode for patients / lab_pricelist
                        exists = False
                        if table == 'patients' and 'patient_number' in clean:
                            exists = bool(conn.execute("SELECT 1 FROM patients WHERE patient_number=?", (clean['patient_number'],)).fetchone())
                        elif table in ('sessions','lab_orders') and 'row_hash' in clean:
                            exists = bool(conn.execute(f"SELECT 1 FROM {table} WHERE row_hash=?", (clean['row_hash'],)).fetchone())
                        elif table == 'lab_pricelist' and 'work_name' in clean:
                            exists = bool(conn.execute("SELECT 1 FROM lab_pricelist WHERE lab_id=? AND work_name=?", (clean.get('lab_id'), clean['work_name'])).fetchone())
                        conn.execute(f"INSERT OR REPLACE INTO {table} ({cols}) VALUES ({vals})", list(clean.values()))
                        ch = conn.execute("SELECT changes()").fetchone()[0]
                        if ch:
                            if exists: updated += 1
                            else: imported += 1
                            if import_hash and not exists:
                                try:
                                    conn.execute(
                                        "INSERT OR IGNORE INTO import_hashes (hash,imported_at,source_file) VALUES (?,?,?)",
                                        (import_hash, now_str, source_name))
                                    existing_hashes.add(import_hash)
                                except Exception:
                                    pass
                            audit(conn, 'IMPORT', table, '', 'import',
                                  f'{"updated" if exists else "new"}: {clean.get("patient_label","") or clean.get("first_name","")}')
                        else:
                            skipped += 1
                except Exception as imp_ex:
                    skipped += 1
                    try:
                        _ih = import_hash
                    except NameError:
                        _ih = None
                    try:
                        conn.execute("""INSERT INTO import_conflicts
                            (table_name,row_data_json,import_hash,reason,source_file,created_at)
                            VALUES (?,?,?,?,?,?)""",
                            (table, json.dumps(clean, ensure_ascii=False), _ih,
                             f'error: {imp_ex}', source_name, now_str))
                    except Exception: pass

            conn.commit()
            audit(conn, 'IMPORT_SUMMARY', table, None, 'import',
                  f'imported={imported} updated={updated} skipped={skipped}')
            conn.commit()
            self.jsn({'ok':True,'imported':imported,'updated':updated,'skipped':skipped})
        except Exception as ex:
            self.jsn({'ok':False,'error':str(ex)})

    def pg_choicelists(self, conn, msg=''):
        import json as _jj
        LISTS = [
            ('treatment_types',   'نوع المعالجة',         ['لبية','ترميمي','تيجان','قلع','جراحة','حول سنية','فحص','أطفال','متحركة']),
            ('endo_types',        'نوع المعالجة اللبية',   ['معالجة أولية','معالجة جذرية','إعادة معالجة','حيوية مباشرة','حيوية غير مباشرة']),
            ('endo_stages',       'مرحلة المعالجة اللبية', ['جلسة أولى','جلسة ثانية','جلسة ثالثة','إغلاق','متابعة']),
            ('resto_types',       'نوع الترميم',           ['ترميم أمامي','ترميم خلفي','ترميم class I','ترميم class II','ترميم class III','ترميم class IV','ترميم class V']),
            ('resto_cats',        'صنف الترميم',           ['مركب','أملغم','زجاجي','كومبوزيت','سيراميك','ذهبي']),
            ('prosthetic_stages', 'مرحلة التعويض',         ['بصمة أولى','بصمة نهائية','تجربة هيكل','تجربة خزفي','تثبيت مؤقت','تسليم','متابعة']),
            ('canal_refs',        'النقطة المرجعية للقناة', ['النقطة الموافقة','حافة القاطع','حافة الضاحك']),
            ('canal_states',      'حالة القناة',            ['سليم','مفتوح','علاج أولي','معاد علاجه','كسر آلة','تكلس','انحناء']),
            ('canal_preps',       'قياس تحضير القناة',      ['15','20','25','30','35','40','45','50','55','60','70','80']),
            ('doctors',           'الطبيب المعالج',        ['د ماهر السحلي']),
        ]
        saved = {}
        try:
            rows = conn.execute("SELECT list_key, items_json FROM choice_lists").fetchall()
            for r in rows: saved[r['list_key']] = _jj.loads(r['items_json'])
        except Exception: pass
        blocks = []
        for key, label, defaults in LISTS:
            items = saved.get(key, defaults)
            items_val = '\n'.join(items)
            blocks.append(
                '<div class="card" style="margin-bottom:16px">'
                f'<h3 style="margin-bottom:8px">{label}</h3>'
                f'<textarea name="{key}" rows="{max(3,len(items))}" style="width:100%;font-size:14px;direction:rtl;padding:6px;border:1px solid #ccc;border-radius:6px">{items_val}</textarea>'
                '</div>'
            )
        # ── اقتراحات التشخيص (المخطط السني) — للأدمن فقط: نص ولونان لكل اقتراح ──
        is_admin = self._role() == 'admin'
        diagopts_html = ''
        if is_admin:
            diag_opts = self._dental_diag_options(conn)
            rows_html = []
            for o in diag_opts:
                key = o[0] if len(o) > 0 else ''
                label = o[1] if len(o) > 1 else ''
                color = o[2] if len(o) > 2 else '#fdfcf8'
                stroke = o[3] if len(o) > 3 else '#c9d9d8'
                rows_html.append(
                    '<div class="diagopt-row" data-key="' + key.replace('"', '&quot;') + '" '
                    'style="display:flex;gap:10px;align-items:center;margin-bottom:6px;flex-wrap:wrap">'
                    '<input class="diagopt-label" value="' + label.replace('"', '&quot;') + '" '
                    'placeholder="نص الاقتراح" style="flex:1;min-width:160px">'
                    '<label style="font-size:11px;color:#888;display:flex;align-items:center;gap:4px">لون التعبئة '
                    '<input type="color" class="diagopt-color" value="' + color + '"></label>'
                    '<label style="font-size:11px;color:#888;display:flex;align-items:center;gap:4px">لون الحد/القناة '
                    '<input type="color" class="diagopt-stroke" value="' + stroke + '"></label>'
                    '<button type="button" onclick="this.parentElement.remove()" '
                    'class="btn btn-red btn-sm">حذف</button>'
                    '</div>'
                )
            diagopts_html = (
                '<div class="card" style="margin-bottom:16px" id="diagopts">'
                '<h3 style="margin-bottom:8px">🦷 اقتراحات التشخيص (المخطط السني)</h3>'
                '<p style="color:#666;font-size:13px;margin-bottom:10px">عدّل نص أو لون أي اقتراح موجود، '
                'أو أضف اقتراحات جديدة. لون "التعبئة" يظهر على جسم السن، ولون "الحد/القناة" يُستخدم للحدود '
                'وخط القناة عند اختيار هذا الاقتراح.</p>'
                '<div id="diagopts_rows">' + ''.join(rows_html) + '</div>'
                '<button type="button" onclick="addDiagOptRow()" class="btn btn-gray btn-sm">+ إضافة اقتراح</button>'
                '<input type="hidden" name="diagopts_json" id="diagopts_json_field">'
                '</div>'
                '<script>'
                'function addDiagOptRow(){'
                '  var wrap=document.getElementById("diagopts_rows");'
                '  var row=document.createElement("div");'
                '  row.className="diagopt-row"; row.dataset.key="";'
                '  row.style.cssText="display:flex;gap:10px;align-items:center;margin-bottom:6px;flex-wrap:wrap";'
                '  row.innerHTML=\'<input class="diagopt-label" placeholder="نص الاقتراح" style="flex:1;min-width:160px">'
                '<label style="font-size:11px;color:#888;display:flex;align-items:center;gap:4px">لون التعبئة '
                '<input type="color" class="diagopt-color" value="#cccccc"></label>'
                '<label style="font-size:11px;color:#888;display:flex;align-items:center;gap:4px">لون الحد/القناة '
                '<input type="color" class="diagopt-stroke" value="#888888"></label>'
                '<button type="button" onclick="this.parentElement.remove()" class="btn btn-red btn-sm">حذف</button>\';'
                '  wrap.appendChild(row);'
                '}'
                'function slugifyDiagKey(label, idx, used){'
                '  var s = "custom_" + idx;'
                '  return s;'
                '}'
                'document.querySelector("form[action=\\"/choicelists/save\\"]").addEventListener("submit", function(){'
                '  var rows=document.querySelectorAll("#diagopts_rows .diagopt-row");'
                '  var out=[]; var used={};'
                '  rows.forEach(function(r, i){'
                '    var label=r.querySelector(".diagopt-label").value.trim();'
                '    if(!label) return;'
                '    var key=r.dataset.key;'
                '    if(!key){ key="custom_"+i+"_"+Date.now(); }'
                '    var color=r.querySelector(".diagopt-color").value;'
                '    var stroke=r.querySelector(".diagopt-stroke").value;'
                '    out.push([key,label,color,stroke]);'
                '  });'
                '  document.getElementById("diagopts_json_field").value=JSON.stringify(out);'
                '});'
                '</script>'
            )

        # ── مؤشرات انتهاء المعالجة (المخطط السني) — للأدمن فقط: لكل نوع معالجة،
        # أي قيم لمرحلته تعني الانتهاء أو مرحلة وسيطة ──
        compmarkers_html = ''
        if is_admin:
            tt_list = saved.get('treatment_types', ['لبية','ترميمي','تيجان','قلع','جراحة','حول سنية','فحص','أطفال','متحركة'])
            tt_opts_html = ''.join('<option value="{0}">{0}</option>'.format(t.replace('"', '&quot;')) for t in tt_list)
            field_labels = [('prosthetic_stage', 'مرحلة التعويض'), ('endo_stage', 'مرحلة المعالجة اللبية'),
                             ('resto_category', 'صنف الترميم')]
            field_opts_html = ''.join('<option value="{}">{}</option>'.format(f, lbl) for f, lbl in field_labels)
            stage_suggestions = (saved.get('prosthetic_stages', []) + saved.get('endo_stages', []) +
                                 saved.get('resto_cats', []))
            stage_dl_html = ''.join('<option value="{}">'.format(s.replace('"', '&quot;')) for s in stage_suggestions)
            comp_markers = self._dental_completion_markers(conn)
            cm_rows_html = []
            for m in comp_markers:
                tt_v = (m.get('tt') or '')
                field_v = (m.get('field') or 'prosthetic_stage')
                complete_v = ', '.join(m.get('complete') or [])
                interim_v = ', '.join(m.get('interim') or [])
                tt_sel = tt_opts_html.replace(
                    'value="{0}">'.format(tt_v.replace('"', '&quot;')),
                    'value="{0}" selected>'.format(tt_v.replace('"', '&quot;'))) if tt_v else tt_opts_html
                field_sel = field_opts_html.replace(
                    'value="{}">'.format(field_v), 'value="{}" selected>'.format(field_v))
                cm_rows_html.append(
                    '<div class="cm-row" style="display:flex;gap:10px;align-items:center;margin-bottom:6px;flex-wrap:wrap">'
                    '<select class="cm-tt" style="min-width:110px">' + tt_sel + '</select>'
                    '<select class="cm-field" style="min-width:150px">' + field_sel + '</select>'
                    '<input class="cm-complete" list="dl_stage_vals" value="' + complete_v.replace('"', '&quot;') + '" '
                    'placeholder="قيم تعني الانتهاء (مفصولة بفاصلة)" style="flex:1;min-width:180px">'
                    '<input class="cm-interim" list="dl_stage_vals" value="' + interim_v.replace('"', '&quot;') + '" '
                    'placeholder="قيم وسيطة — اختياري (أصفر)" style="flex:1;min-width:180px">'
                    '<button type="button" onclick="this.parentElement.remove()" class="btn btn-red btn-sm">حذف</button>'
                    '</div>'
                )
            compmarkers_html = (
                '<div class="card" style="margin-bottom:16px" id="compmarkers">'
                '<h3 style="margin-bottom:8px">✅ مؤشرات انتهاء المعالجة (المخطط السني)</h3>'
                '<p style="color:#666;font-size:13px;margin-bottom:10px">لكل نوع معالجة، حدد المرحلة (أو المراحل) '
                'التي تعني أن المعالجة انتهت فلا تظهر نقطة تنبيه على السن — مثلاً: التيجان تنتهي عند مرحلة '
                '"تسليم"، والمعالجة اللبية تنتهي عند "إغلاق" أو "متابعة". يمكن أيضاً تحديد مرحلة وسيطة تظهر '
                'كنقطة صفراء (مثل "تثبيت مؤقت" للتيجان)؛ أي مرحلة أخرى غير هذه تظهر كنقطة حمراء (غير منتهية).</p>'
                '<div id="compmarkers_rows">' + ''.join(cm_rows_html) + '</div>'
                '<button type="button" onclick="addCompMarkerRow()" class="btn btn-gray btn-sm">+ إضافة مؤشر</button>'
                '<input type="hidden" name="compmarkers_json" id="compmarkers_json_field">'
                '<datalist id="dl_stage_vals">' + stage_dl_html + '</datalist>'
                '</div>'
                '<script>'
                'function addCompMarkerRow(){'
                '  var wrap=document.getElementById("compmarkers_rows");'
                '  var row=document.createElement("div");'
                '  row.className="cm-row";'
                '  row.style.cssText="display:flex;gap:10px;align-items:center;margin-bottom:6px;flex-wrap:wrap";'
                '  row.innerHTML=\'<select class="cm-tt" style="min-width:110px">' + tt_opts_html.replace("'", "\\'") + '</select>'
                '<select class="cm-field" style="min-width:150px">' + field_opts_html.replace("'", "\\'") + '</select>'
                '<input class="cm-complete" list="dl_stage_vals" placeholder="قيم تعني الانتهاء (مفصولة بفاصلة)" style="flex:1;min-width:180px">'
                '<input class="cm-interim" list="dl_stage_vals" placeholder="قيم وسيطة — اختياري (أصفر)" style="flex:1;min-width:180px">'
                '<button type="button" onclick="this.parentElement.remove()" class="btn btn-red btn-sm">حذف</button>\';'
                '  wrap.appendChild(row);'
                '}'
                'document.querySelector("form[action=\\"/choicelists/save\\"]").addEventListener("submit", function(){'
                '  var rows=document.querySelectorAll("#compmarkers_rows .cm-row");'
                '  var out=[];'
                '  rows.forEach(function(r){'
                '    var tt=r.querySelector(".cm-tt").value;'
                '    var field=r.querySelector(".cm-field").value;'
                '    var comp=r.querySelector(".cm-complete").value.split(",").map(function(s){return s.trim();}).filter(Boolean);'
                '    var interim=r.querySelector(".cm-interim").value.split(",").map(function(s){return s.trim();}).filter(Boolean);'
                '    if(!tt || !comp.length) return;'
                '    out.push({tt:tt, field:field, complete:comp, interim:interim});'
                '  });'
                '  document.getElementById("compmarkers_json_field").value=JSON.stringify(out);'
                '});'
                '</script>'
            )

        msg_html = f'<div class="alert">{msg}</div>' if msg else ''
        self.html(self._hp('قوائم الاختيار',
            msg_html +
            '<div class="card"><h2>تعديل قوائم الاختيار</h2>'
            '<p style="color:#666;font-size:13px;margin-bottom:16px">كل سطر = خيار واحد. أضف أو احذف أو رتّب الخيارات.</p>'
            '<form method="POST" action="/choicelists/save">'
            + ''.join(blocks) + diagopts_html + compmarkers_html +
            '<button type="submit" class="btn btn-green">💾 حفظ التغييرات</button>'
            '<a href="/" class="btn btn-gray" style="margin-right:8px">إلغاء</a>'
            '</form></div>'))

    def do_choicelist_save(self, conn, data):
        import json as _jj
        KEYS = ['treatment_types','endo_types','endo_stages','resto_types',
                'resto_cats','prosthetic_stages','canal_refs','canal_states','canal_preps','doctors']
        with _lock:
            for key in KEYS:
                raw = data.get(key, '')
                items = [x.strip() for x in raw.splitlines() if x.strip()]
                if items:
                    conn.execute(
                        "INSERT OR REPLACE INTO choice_lists (list_key, items_json) VALUES (?,?)",
                        (key, _jj.dumps(items, ensure_ascii=False)))
            # اقتراحات التشخيص — تصل كـ JSON جاهز من الحقل المخفي diagopts_json
            diagopts_raw = data.get('diagopts_json', '')
            if diagopts_raw:
                try:
                    diag_items = _jj.loads(diagopts_raw)
                    if isinstance(diag_items, list) and diag_items:
                        conn.execute(
                            "INSERT OR REPLACE INTO choice_lists (list_key, items_json) VALUES (?,?)",
                            ('diag_options', _jj.dumps(diag_items, ensure_ascii=False)))
                except Exception:
                    pass
            # مؤشرات انتهاء المعالجة — تصل كـ JSON جاهز من الحقل المخفي compmarkers_json
            compmarkers_raw = data.get('compmarkers_json', '')
            if compmarkers_raw:
                try:
                    cm_items = _jj.loads(compmarkers_raw)
                    if isinstance(cm_items, list):
                        conn.execute(
                            "INSERT OR REPLACE INTO choice_lists (list_key, items_json) VALUES (?,?)",
                            ('completion_markers', _jj.dumps(cm_items, ensure_ascii=False)))
                except Exception:
                    pass
            conn.commit()
        self.redir('/choicelists?msg=' + 'تم الحفظ بنجاح')



# ══════════════════════════════════════════════════════════════════
# REPORT GENERATOR (merged from clinic_report.py — runs on REPORT_PORT
# as a background thread inside this same process, started from main())
# ══════════════════════════════════════════════════════════════════
# ══════════════════════════════════════════════════════════════════
# Arabic font, embedded as base64 (merged from NotoNaskhArabic-Regular.ttf)
# so no separate font file needs to ship alongside this script.
# ══════════════════════════════════════════════════════════════════
_NOTO_NASKH_ARABIC_B64 = """AAEAAAASAQAABAAgRFNJRwAAAAEAArjMAAAACEdERUaf1ZtLAAJYUAAAAn5HUE9TYXwG9wACWtAAAENoR1NVQiavOP4AAp44AAAakk9TLzKnOVn4AAABqAAAAGBjbWFwq5T0AQAAG0AAAAl0Y3Z0IAMfAx8AADN0AAAAKGZwZ22eNhHKAAAktAAADhVnYXNwAAAAEAACWEgAAAAIZ2x5ZvB8d7UAAEA8AAHJ5mhlYWQwhL9dAAABLAAAADZoaGVhGxQV8gAAAWQAAAAkaG10eJxMo18AAAIIAAAZOGxvY2EhwrYWAAAznAAADJ5tYXhwCbscMwAAAYgAAAAgbmFtZZN+sUYAAgokAAAF7nBvc3TdM+l2AAIQFAAASDRwcmVwZUCunAAAMswAAACnAAEAAAACAxL9ltqeXw889QAHA+gAAAAA3N2jwgAAAADdptXo/xj9nhfMBCAAAAAGAAIAAAAAAAAAAQAABC39hgAAF/n/GPokF8wAAQAAAAAAAAAAAAAAAAAABk4AAQAABk4CWAAQBBgAKwACAHQAxgCNAAACHxT3ABEABAAEAuMBkAAFAAACigJYAAAASwKKAlgAAAFeADIA3AAAAgsFAgQFBAICBIAAIAOAACAAAAAACAAAAABHT09HAMAAAP7/BC39hgAABC0CegAAAEAAAAAAAAAAAAAAACAABQKGAFEBtQA2AH///wDuAEkA/QBMASUATAAAACIA7gAxAP0ALQAA//cBAABGAP0ATAAAACIA7gAMAP3/9wAA/8YBAAAPAP0ANgAAACIA7v/zAP3/7wAA/9cA7gAOAAD/4QD9AAoA7gBJAAD/7wD9AEwBUQBJASUATAAAACIDBABGAzEARgEk//gBE//4AwQARgMxAEYBJP/4ARP/+AMEAEYDMQBGAWj/+AFX//gDBABGAzEARgEk//gBE//4AwQARgMxAEYBaP/4AVf/+AEk//gBE//4AwQARgMxAEYBaP/4ARP/+AMEAEYDMQBGAWj/+AET//gDBABGAzEARgFo//gBV//4AwQARgMxAEYBaP/4ARP/+AMEAEYDMQBGAWj/+AET//gDBABGAzEARgFo//gBV//4AwQARgMxAEYBaP/4AVf/+AMEAEYDMQBGAej/+AHh//gDBABGAzEARgEk//gBE//4AwQARgMxAEYBaP/4AVf/+AMEAEYDMQBGAWj/+AFX//gDBABGAzEARgFo//gBV//4AwQARgMxAEYBaP/4AVf/+AMEAEYDMQBGAWj/+AFX//gDBABGAzEARgFo//gBV//5AnwARAKaAEQCmv/4Anz/+AJ8AEQCmgBEApr/+AJ8//gCfABEApoARAKa//gCfP/4AnwARAKaAEQCmv/4Anz/+AJ8AEQCmgBEApr/+AJ8//gCfABEApoARAKa//gCfP/4AnwARAKaAEQCmv/4Anz/+AJ8AEQCmgBEApr/+AJ8//gCfABEApoARAKa//gCfP/4AnwARAKaAEQCmv/4Anz/+AJ8AEQCmgBEApr/+AJ8//gCfABEApoARAKa//gCfP/4AnwARAKaAEQCmv/4Anz/+AJ8AEQCmgBEApr/+AJ8//gCfABEApoARAKa//gCfP/4AnwARAKaAEQCmv/4Anz/+AJ8AEQCfABEAnz/+AJ8//gBngAiAdoAIgGeACIB2gAiAZ4AIgHaACIBoQAlAdoAIgGeACIB2gAiAZ4AIgHaACIBngAiAdoAIgGeACIB2gAiAZ4AIgHaACIBngAiAdoAIgGeACIB2gAiAZ4AIgHaACIBngAiAdoAIgGhACUB2gAiAZ4AIgHaACIBgv/sAZT/7AGC/+wBlP/sAXT/7AGG/+wBdP/sAYb/7AF0/+wBhv/sAYL/7AGU/+wBdP/sAYb/7AGC/+wBlP/sAYL/7AGU/+wBgv/sAZT/7AGC/+wBlP/sAXT/7AGG/+wBpv/sAZT/7AGC/+wBlP/sAYL/7AGU/+wBdP/sAYb/7AF0/+wBlP/sAagABQG6AAUD9QBEA/kARAKX//gCkv/4A/UARAP5AEQCl//4ApL/+AP1AEQD+QBEApf/+AKS//gD9QBEA/kARAKX//gCkv/4A/UARAP5AEQCl//4ApL/+AP1AEQD+QBEApf/+AKS//gESABEBEsARAMK//gDEv/4BEgARARLAEQDCv/4AxL/+ARIAEQESwBEAwr/+AMS//gESABEBEsARAMK//gDEv/4BEgARARLAEQDCv/4AxL/+AMBACoDBwAqAnX/+AKU//gDAQAqAwcAKgJ1//gClP/4AwEAKgMHACoCdf/4ApT/+AMBACoDBwAqAnX/+AKU//gCXABJAd0ARAGe//gB+f/4AlwASQHdAEQBnv/4Afn/+AJcAEkB3QBEAZ7/+AH5//gCXABJAd0ARAGe//gB+f/4A1AARAMxAEQBg//4AaT/+ANQAEQDMQBEAYP/+AGk//gDUABEAzEARAGD//gBpP/4A1AARAMxAEQBg//4AaT/+ANQAEQDMQBEAYP/+AGk//gDUABEAzEARAGD//gBpP/4A1AARAMxAEQBg//4AaT/+ANQAEQDMQBEAYP/+AGk//gChwBEAYP/+AGk//gCggBEAocARAKCAEQBg//4AaT/+AKHAEQCggBEAocARAKCAEQChwBEAoIARAGD//gBpP/4Ai4AEQLgAEQBy//4AZ//+ALSAEQDCABDAcv/+AGf//gC0gBEAwgAQwHL//UBn//4AtIARAMIAEMBy//4AZ//+ALSAEQDCABDAcv/+AGf//gC0gBEAwgAQwHL//gBn//4AtIARAMIAEMBy//4AZ//+ALSAEQDCABDAcv/1QGf/+cC0gBEAwgAQwHL/9UBn//pAtIARAMIAEMBy//VAZ//5wP3AAoEKQAJA6r/+AN3//gCrwBEAwgAQwHL//gBn//4Ai4AEQLgAEQBy//4AZ//+AIuABEC4ABEAcv/9QGf//gCLgARAuAARALSAEQDCABDAcv/1QGf/+cCLgARAuAARAHL//gBn//4AtIARAMIAEMBy//VAZ//5wLSAEQDCABDAcv/1QGf/+kCUwBEAgYApAJPAEQA9f/4APX/+AJiADUA1P/2ANT/9gIGAKQCUwBEAlMARAJPAEQA9f/2ANT/7AIGAKQCUwBEAlMARAJPAEQA9f/4AmIANQDU//YCBgCkAlMARAJTAEQCTwBEAPX/2gJiADUA1P/kAgYApAJTAEQCTwBEAPX/+AJiADUBYP/4AgYApAJTAEQCTwBEAPX/+ADU//YCBgCkAekARAIQAEQBnf/4Acj/+AHpAEQCEABEAZ3/+AHI//gCSgBEAkkARAEk//gBE//4AkoARAJJAEQBJP/4ARP/+AJKAEQBJP/4ARP/+AJJAEQCSgBEAkkARAJKAEQCSQBEAST/+AET//gCSgBEAkkARAEk//gBE//4AZgARAHEAEQBff/4Afz/+AGYAEQBxABEAZgARAGpAEQBi//4ARP/+AGYAEQBqQBEAYv/+AET//gCdwARAnoAEQIB//gB/P/4AncAEQJ6ABECAf/4Afz/+AH8//gBmAAuAdMAUwGnAD0BqQBEAdQAIgHUACIB1AAiAdQAIgHUACIB1AAiAdQAIgHUACIB1AAiAdQAIgHU//8B1P//AdQAAAHUAAAB1AAUAdQAFAHUAHgB1AAiAdQAIgHUACIB1AAiAdQAIgHUACIB1AAiAdQAIgHUACIB1AAiAdQAIgHUACICagBEAq8ARAJqAEQCrwBEAO7/1wD9/88AAP+5AO7/1gD9/84AAP+5AmoARAKvAEQBaP/4AVf/+AJqAEMCrwBDAST/+AET//gCagBEAq8ARAFo//gBV//4AmoAQwKvAEMBaP/4AVf/+AJqAEQCrwBDAWj/+AFX//gCagBEAq8ARAFo//gBV//4AmoARAKvAEQBaP/4AVf/+AJqAAICrwA/AWj/+AET//gCagAUAq8APQFo//gBE//4AmoARAKvAEQBaP/4ARP/+AJqAEQCrwBEAWj/+AET//gCagBEAq8ARAFo//gBR//4AvEARAM2AEMCagBEAq8ARAEk//gBE//4AmoARAKvAEQBaP/4AVf/+AJqAEQCrwBEAwUARAIwAB8DBQBEAiEAEAMdAFICHwAOAWj/+AET//gDHQBSAh8ADgFo//gBE//sAjgAPwHUACIB1AAiAdQAIgHUACIC6wBEAq8ARAFM//gBYP/4AZgARAP1AEQD+QBEApf/+AKS//gCXABJAd0ARAGe//gB+f/4AlwASQHdAEQBpgAAAfn/+AJcAEkB3QBEAaYAAAH5//gDUABEAzEARAGD//gBpP/4A1AARAMxAEQBg//4AaT/+AHpAEQCEABEAZ3/+AHI//gB6QBEAhAARAGd//gByP/4AkoARAJJAEQBaP/4AVf/+AJKAEQCSQBEARz/8gET//gCSgBEAkkARAEk//gBE//4AlMARAJPAEQA9f/4ANT/9gIGAKQD9QBEA/UARAKX//gCkv/4A/UARAP5AEQCl//4ApL/+AJ8AEQCmABEApr/+AJ8//gD9QBEA/kARAKX//gCkv/4A/UARAP5AEQCl//4ApL/+AS2AB8A0v/4AVkARADS//gA0v/4ANL/+ADS//gA0v/4ANL/+ADS//gA0v/4ANL/+AIGACMCYgAiAmIAIgJi/7kCYv+5AmIAIgIGACMCYgAiAgYAIwJiACICBv/3AmIAEAIGACMCYgAiAgb/1wJi/9wCBv/hAmL/+gOtAEQDrf/4A60ARAOt//gGbQBEA60ARAOt//gGbQBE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AAAAAAbSAAAAAAAABuAAAQAAAAAAQAAAAAAAAAAAAAAAAAAAADQAPABmAigAAAKEAAAAAAAAAAAAAAAAAAACigNsBkQGwgcsAAAHLgcwBzgAAAAABV4FIQVGBUkFTgVQBXIFbAVtBWUFbgVvBWYFQwVSBVMFVAV2BXcFcwV0BXgFeQV6BXsFfAV9BX4FRAU2BUUCdwABABMABwImAAoCSQADACMCGgA1AEEAcQCJAKEAtQC3ANMA1QD3AQMBDwEbASMBKwEzATsBewF/AlkCYQJlAuABQwFnAXMBvQHlAe0CAwIeAjsCRQWGBYoFjgWSBZYFmgWdBaYFqAWDBYUFggWqBakFqwWsBa0FrgWvBbAFgATuBPAE8gTzBPUE9gT4BPkE+wT9BWsE6gTsBUgAHwFjBYEAFgANABAAAgAcAo4CkAKSAEUASQArADkAPQAnAE0ALwCNAJEAgQCFAJkAdQB5ALsAwQDDAMUAvQC/AMcAyQDLANcA2QDbAN0A3wDhAOMA5QDnAPsA/wELARMBFwEnATcBSwFPAVMBRwFXAV8BawFtAXcBmwGfAaMBsQGrAY8BkwG1Aa0BuQGXAcYBzAHTAdoB8QH1AfkB+wH/AhEAfQIHAgkCDQIcAiACLwIxAjMCNQI3AiICOQJdAnUCTQIkAnsCfwKBAoMFQgKWBbEFsgWzBbUFtgW3BbgFVgVBBbkFugW7BbQFvAW9BNQE1QW+Bb8FaQXABcEFwgXDAM0A6QT+BP8FAAUBBQIFBAUGBQgFCQUKAQcBHwE/BVUFagIVAFEAVQBZAF0AYQBlAGkAlQCdAM8A0QDrApcCmwKfAqMCpwKrAYMBhwGLAq8CswK3ArsCvwLDAO0A7wLIAKUAqQLMAPEC0AI/AkICaQJtAnECKAIqAoUCiQCtAtQC2AGnALEBLwFbAW8B4AHpAlECVQD1AiwCjQAWABgAKwAsAC4ALQAnACgAKgApAC8AMAAyADEASQBKAEwASwBNAE4AUABPAEUARgBIAEcBRwFIAUoBSQFfAWABYgFhAIUAhgCIAIcAgQCCAIQAgwB1AHYAeAB3AHkAegB8AHsAvwDAAL0AvgDHAMgAuwC8AOUA5gDXANgBdwF4AXoBeQGPAZABkgGRAa0BugG8AbsBtQG2AbgBtwH1AfgB+QH6AEgARwIHAggCCQIKAgwCCwIRAhICFAITAoECggKDAoQFLQUvBTMFNAU5BTsFNwU4BTwFPQVdBTAFMQVABeAFLAGxAbIBtAGzAjMCNAIxAjICNQI2ApACOQI6Ai8CMAI3AjgCewJ8An4CfQA0ADMEnwSgBL4EvwSvBLAEswS0BLEEsgS1BLYEuwS8BL0EwATBBMICXQJeAmACXwShBKMEqAS3BLkC+gL8Av8DBAMLAw0DDwMUAxkDIAMsAy4DMAMzAzkDOwM9A0EDSwNOA1gDWgNbA2EDZgNqA3EDoAOpA7EDswO3A70DwwPFA9ED1APYA+ID5APtA+8D8QP1A/gD+gP8A/4EBAQGBAgECgQMBA4EEAQUBBsEHQQfBCYELAQxBDkEOwRLBFEEVgRbBF8EYARhBGkEbgRyBHsEfQR/BIEEhQSGBIcEigSNBJEEmwSdALkA8wI9BaAFoQWiBaMFpAWlBKYEpwSpBKwEuAS6AwIDAwMFAwgDDAMOAx4DHwMhAykDLQMvAzEDMgM0AzcDOgM8A/kD+wQFBAcECQQRBBUEHAQeBDIEOgQ8BEoEXARwBHEEcwR4BHwEfgI+BI8EkASSBJgEnASeBKIEpASlBKsErgL7Av0DAAMHAwoDEAMVAxoDIwMrAzYDPgNCA0wDTwNZA1wDYwNoA2wDcwOhA6UDqgOyA7QDuAO+A8QD0wPVA9kD4wPlA+4D8APyA/YD/QP/BAsEDQQPBBMEFwQgBCcELQQ0BDgETARSBFcEXQRiBGoEbwR1BHoEgASCAhkEiASLBI4ElASaBKoErQMGAwkDIgMqAzUDOANyA3kDlAOaBBIEFgQzBHQEeQSTBJkC5ALlAuYDzAPOA94D4APpA+sDewN9A5wDngNSA1QDRwNJA10DXwOtA68DvwPBA4ADhQOMA5IDkANvA6YDuwPNA88D3wPhA+oD7AN8A34DnQOfA1MDVQNIA0oDXgNgA64DsAPAA8IDgQOGA40DkwORA3ADpwO8A4MDiAOPA5UDegObA8cDYgNnA2sDggOHA44DxgPSABsAGQVbBVwDEQMWAxcDGAMbAyQDJQMmA0MDRANRA1ADaQNkA2UDdQN2A3QDdwN4A6IDowOrA4kDigOEA5YDlwOYA5kDtQO5A7oDyAPJA8oDywPWA9oD2wPcA+YD6APnA/MD9AQABAIEKAQrBCoEIgQhBC4ELwQ1BDYEUwRUBFUETQRPBFgEWQRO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Dg4OIg40DkYOWA5qDnoOig6aDqoOug7KDtoO6g78Dw4PIA8yD0QPVg9mD3YPiA+aD6wPvg/QD+IP9BAGEBgQKhA8EE4QZhB+EJYQrhDsETARQhFUEW4RiBGaEawRvBHMEdwR7BH+EhASIhI0Ek4SaBJ4EogSmBKoEroSzBLcEuwTBhMgEzATQBOIE+YT9hQGFBgUKhQ6FEoUXBRuFIAUkhSkFLYUzBTiFPIVAhUSFSIVMhVCFVIVYhV0FdwV7BX8Fg4WIBYwFkAWUhZkFvIXlBgyGQYZzhpYGnIajBqmGsAa0hrkGvQbBBsWGygbOhtMG2YbgBuaG7QbzhvoHAIcHByeHTQdvh40HkYeWB5qHnwejh6gHrIexB7WHuge+h8MHyYfQB9aH3Qf6CB8IPohaCF6IYwhniGwIcIh1CHmIfgiCiIcIi4iQCKyI0YjsiQQJCIkMiRCJFIkZCR0JIQklCSuJMYk3iT2JQglGiUqJTwlTiVgJXAlgiWKJgYmDiYWJigmOiZMJl4meCaSJqomxCbWJugm+CcIJyInPCdUJ24ngCeSJ6IntCguKJQo+il2KYgpmimqKbwpzingKfIqBCoeKjgqUCpqKxQr1Cw0LJAs9i1sLXQtfC2OLaAtsi3ELdYt6C34LgguGi4sLj4uUC5iLnQuhi6YLqouvC7OLuAu8i8ELxYvKC9CL1wvdi+QL6ovxC/eL/gwaDFiMiIykDKiMrQyxjLYMuoy/DMOMyAzMjNEM1YzaDN4M4ozpDO+M9gz8jQENBY0KDQ6NFQ0bjSINKI0vDTWNPA1CjVcNZA1+DZCNow2+Dc4N3g3rDe+N9A34jf0OAY4GDgqODw4TjhgOHI4hDiWOKg4ujjMON448DkCORQ5Jjk4OUg5WjnMOd456jn8Og46IDosOoI6/DteO7Y7xjvWO+Y79jwIPBo8LDw8PFY8cDyIPKA86DzwPPg9UD1iPXQ9jj2oPcI93D3uPgA+ED4gPmo+zD9WP74/0D/kP+xAKkB8QNJA5ED4QQxBIEGGQlhDJEMsQz5DUENiQ3RDhkOYQ6pDvEPORDxEskTERNZE5kT2RQZFFkUqRT5FUEViRXRFhkWSRZ5F+EaERxpHKkc6R0xHXkdwR4JHlEemR7ZHxkg8SKBIskjESNZI6Ej6SQxJHkkwSUJJVElmSXhJjEmgSbRJyEnaSexKBEocSjhKVEpuSohKokq+SthK8ksGSxpLMktKS1JLWktsS35LkEuiS7pL0kvkS/ZMDkwmTDhMSkxkTH5MkEyiTLxM1kzoTPpNDE0eTahOHE4uTkBOUk5kTnZOiE6YTqhOuk7MTyJPck+GT5pPrE++T9hP8lAEUBZQMFBKUFxQblCAUJpQtFDIUNxQ8lEEUQxRHlEwUUJRVFFmUXZRhlGWUahRuFHIUdhR6lH8Ug5SIFIyUkRSVlJoUnpSjFKeUrBSwFLQUuBS8FMCUxRTJlM4U1JTbFOEU5xTrlPAU9JT4lP0VAZUGFQoVDpUTFReVHBUglSUVKZUuFTKVNxU7lUAVRJVJFU2VUhVWlVsVX5VkFWiVbRVxlXYVepWBFYQVkRWVlZ6VoZWklaeVq5WvlbOVtpXVlfMV95X8FgCWBRYJlg4WEpYXFhsWHxYjligWLBYwFjQWOBY7Fj4WQRZEFkgWSxZOFlIWVRZYFlsWXhZhFmQWZxZqFm0WcBZzFnYWeRZ8Fn8WgxaHFosWjhaRFpUWmRadFqAWoxanFqsWrxayFrUWuBa7Fr4WwRbFFskWzRbRFtUW2BbbFt4W4RbkFucW6hbtFvAW8xb2FvkW/Bb/FwIXBRcIFwsXDhcRFxQXFxcbFx8XIhclFykXLRcxFzUXOBc7Fz4XQRdEF0cXSxdOF1EXVRdZF1wXXxdiF2UXaZdvl3KXdZd4l3uXfpeBl4SXh5eKl42XkJeTl5eXm5eel6GXpJeol6uXrpexl7WXuZe8l7+XwpfFl8iXzJfQl9SX2Jfcl9+X4pfll+iX65ful/UX+Bf7F/4YARgFGAgYCxgOGBEYFRgZGB0YIBgjGCYYKRgsGC8YMhg1GDgYOxg/GEMYRxhLGE4YURhUGFcYWhhdGGAYYxhnGGsYbxhyGHUYeBh8GH8YghiGGIoYjRiQGJMYlhiZGJwYnxiiGKYYqhitGLAYtBi4GLsYvhjBGMQYxxjKGM0Y0BjTGNYY2RjcGN8Y4xjnGOsY7xjyGPUY+Bj7GP+ZApkFmQiZC5kOmRKZFpkZmRyZIJkkmSiZLJkvmTKZNZk4mTuZPplBmUSZSJlMmVCZU5lWmVmZXJlfmWKZZZlomWuZbplymXaZeZl8mYCZg5mGmYmZjJmPmZKZlZmYmZyZoJmkmaiZq5mumbGZtJm3mbqZvZnAmcOZxpnJmcyZz5nSmdWZ2Jnbmd6Z4ZnkmeiZ7JnwmfOZ9pn5mfyZ/5oCmgaaCpoOmhKaFpoZmhyaIJokmiiaLJovmjKaNpo6ml8aYhplGmgaaxpvGnMadxp6Gn0agBqDGoYajJqTGpmanhqkmqsasZq4Gr6axRrLmtIa2Jrbmt6a4Zrlmuma7ZrxmvSa95r7mv+bA5sGmwmbDZsRmxWbGJsbmx6bIpslmyibK5sumzKbNps6mz6bQptGm0mbTJtQm1SbWJtbm16bYZtkm2ebapttm3CbdJt4m3ubfpuBm4Sbh5uKm42bkJuTm5abmZudm6GbpJunm6qbrZuxm7Sbt5u7m76bwZvEm8ebypvNm9Cb05vXm9ub35vim+Wb6Jvrm+6b8Zv0m/eb+pv9nACcA5wGnAmcDJwPnBKcFZwYnBucHpwhnCScJ5wqnC2cMJwznDacOZw8nD+cQpxFnEicS5xOnFGcVJxXnFqcXZxgnGWcaJxtnHscgByFHIocjxyTIASiAyIHogwiEKIVIhmiHiI5oksiXCJnInoikiKioraiz6LZovMjDKMcoyijOiNQI16jc6OKI5OjqyPBI9Uj2SPlo+wj9CP2I/8kASQSJCykLqRFpFkkWyRrJHckeSSEpIakmaSbpJ2kn6ShpLqkvKTUpNak7CTuJPAk8iT0JPulBKUWpTklUCViJXElfyWNpaElvSXTpeil/yYQpiImN6ZIJlwmYyZsJnimhSaUpp4mqaa6psEmx6bYpugm+icMJySnJqcqpyynLqcwpzKnNKc2pzinPac/p0GnQ6dFp0mnS6dNp0+nUadnJ5QnnCenJ7cnzqfjp+Wn8CgpqCuoLagvqDGoUChSKHcoeSiAqJmov6jEKS+puym9Kb8pwSnnKgsqFqoWqhaqHKooKjSqQSpBKmyqcyq1qvyrKCssq0ErRatIq2KrgyuoK6or6SwILC6sMKxGLF+seKyPLKqswazIrOSs6yzurRstIq0qLSwtT61hLWuthK2jLaatya3/LkOuRy5Rrm2ujK6OrpUury7Irswu4a8CLykvLK8zL0uvZi98r5cvmq+eL6Ivpi+pr62vsS/Gr8iv1i/jr/ywB7AVsBewIjA6sEowc7CisLqw0LDssQuxGLE/MU8xXbFxsZgxpbG4Mc6x1LHaseUx+zINMisyLzIzMjgyPjJFMkkyYzJnMmsybzJzMniygDKEMqCyo7KpsreyxDLIMswy0LLWstsy37LfsuOzDTMRsyYzODNFs0uzVrNls3mzhTOjs7KzwrPOM+Iz7bP9tAO0EzQyNDs0RzRZtGk0f7SUtKw0tjTGNNO04bT7tP+1A7UINQy1FzUhNTs1SLVKtV01bTWGNY81mLWnNba12TXstfQ2A7YZNi02PzZGNlC2V7ZiNn02hjactp62oLaitqS2praotqq2rLautru2wDbENsg2zLbQttS22TbjtwU3JjdEN063VLdat1q3YrdvN3M3dTeKN6M3pze+t8C32DfvuBI4NLg2uDs4P7hEOEi4sri5uTk5PMAAAACAFH+8QI0BCAAAwAHACpAJwAAAAMCAANnAAIBAQJXAAICAV8EAQECAU8AAAcGBQQAAwADEQUGFysTESERJSERIVEB4/5lAVP+rf7xBS/60UgEnwABADb/2wGjARUAOQAiQB8lIBoYFQQBBwFJAAABAQBZAAAAAWEAAQABUSsvAgcYKxcnNjY3JicmJjU0NjY3NjYzMhYVFAcmJic2NyYmIyIGBxYXFhYXNjY3NjY3NjY3FhUUBgcGBgcOAkQOEyseDQYNERsuHQsWDCMsDAoMCAcBBhoJHT8VESALIQ4GDgcYMxYMEwcPHBMkThsSKTolKggQCggGDiARHDwzDAUFJSUYFQMFBAoPBgYkHCYSBgwEAgQBBwkEAgIBEBMWGAIECAUDCAwA/////wIYAH8CzAEGBYMGIgAIsQABsCKwNSsAAAABAEkAAACyAp8ADgAGswYAATIrMyYCJyY2NxYWFwcWFgYHaAMNCwQfJwQTDBsEAwMFsAEjcykpBxNBIxdKnLRvAAAAAAEATAAAAQ4CnwAWACFAHhUUAgABAUwQCwgDAUoAAQEAYQAAAA8AThIREAIHFyshIiYnLgMnNjY3HgIXFxYzMhUVFAEGO04FBAkKDQgOIhQDBAMBAy85CC8oJFl6p3IOHQ1OmKlnQxoIPAgAAAEATAAAATYCnwAZACFAHhgXAgABAUwRDAkDAUoAAQEAYQAAAA8AThUUEAIHFyshIiYmJy4DJzY2Nx4CFxceAjMyFRUUAS4nUjoDBAkKDQgOIhQDAwMDAhA1OBMIFScbJFl6p3IOHQ1OmKlnQwgMBgg8CAAAAQAiAAAB0gIfAC8AJUAiIwwCAAEBTBkBAUoAAQABhQAAAAJhAAICDwJOLyoYVQMHGCszJjU0NjYzMjY3NjY3JiYnJiYnByYmNTQ2NxYXFhYXHgMVFAYGBw4CByIGBiKJAwUIAh1CJCRLJBRBKSheLyUSHw0WLEAtXSIOJyYaCg4GDz5CFwklLCMDCAoeGQICAggGJlUpKksbAhEsFhEeCx43JlkpEDtCNgsHIBsBAgcFAQEBAAAA//8AMQAAALIDdgImAAMAAAEHBYMAOADMAAixAQGwzLA1KwAA//8ALQAAAQ4DdgImAAQAAAEHBYMANADMAAixAQGwzLA1KwAA////9wAAAdIC9gImAAYAAAEGBYP+TAAIsQEBsEywNSv//wBG/xQAxgKfACYAAwAAAQYFhS+pAAmxAQG4/6mwNSsAAAD//wBM/xQBDgKfAiYABAAAAQYFhUOpAAmxAQG4/6mwNSsAAAD//wAi/twB0gIfAiYABgAAAQcFhQBG/3EACbEBAbj/cbA1KwD//wAMAAAAzwN8AiYAAwAAAQcGAABWANYACLEBAbDWsDUrAAD////3AAABDgOBAiYABAAAAQcGAABBANsACLEBAbDbsDUrAAD////GAAAB0gMBAiYABgAAAQYGABBbAAixAQGwW7A1K///AA//EgDSAp8AJgADAAABBgWAOaMACbEBAbj/o7A1KwAAAP//ADb/EgEOAp8CJgAEAAABBgWAYKMACbEBAbj/o7A1KwAAAP//ACL/FgHSAh8CJgAGAAABBgWAXacACbEBAbj/p7A1KwAAAP////MAAADyAx4CJgADAAABBwWoADcAqAAIsQEBsKiwNSsAAP///+8AAAEOAx4CJgAEAAABBwWoADMAqAAIsQEBsKiwNSsAAP///9cAAAHSAp4CJgAGAAABBgWoGygACLEBAbAosDUr//8ADgAAANMDRgImAAMAAAEHBfoAQQC7AAixAQKwu7A1KwAA////4QAAAdICyQImAAYAAAEGBfoUPgAIsQECsD6wNSv//wAKAAABDgNGAiYABAAAAQcF+gA9ALsACLEBArC7sDUrAAD//wBJAAABmQKfAiYAAwAAAAcFhgDuAAD////vAGQBTQL6AiYGKAAAAQcFhgAEAIIACLEBArCCsDUrAAD//wBMAAABgAKfAiYABAAAAAcFhgDVAAD//wBJAAABTwLMACYAAwAAAQcFgwDWACIACLEBAbAisDUrAAD//wBMAAABNwLMAiYABQAAAQcFgwC+ACIACLEBAbAisDUrAAD//wAiAAAB0gLiAiYABgAAAQcFgwCUADgACLEBAbA4sDUrAAAAAQBGAAAC0wGYACAAK0AoEQECAQFMGQEBSgABAgGFAAICAGEDAQAADwBOAQAPDQYFACABIAQHFishIiY1NDczBgYVFBYXFjMyNjcmJicmNTQ2NxYWFRQHBgYBOnZ+DSQBAiwwMU5dskUFEg0TIiAQFSNCvVVVQC4EIQw6PxERJiEVNyIyERUtEkprJCJEKi8AAQBGAAADQwEYACkAYUANHRoCAgMnIyIDAAICTEuwCVBYQBkAAQMBhQADAgIDcAQBAgIAYgUGAgAADwBOG0AYAAEDAYUAAwIDhQQBAgIAYgUGAgAADwBOWUATAQAmJSAfGRcPDQYFACkBKQcHFishIiY1NDczBgYVFBYXFjMyPgI3NjY3NjMyFwYGBxYWMzIVFRQjIicGBgE6dn4NJAECLDAxTipdVkANEREQCRYQCA0VCCI8JQgIZEc9sVVVQC4EIQw6PxERChETCQ0dHA8HIS4MFhQIPAhHISYAAAH/+AAAATUA5AAgAFNADxEOAgABGxcWAwIFAwACTEuwCVBYQBQAAQAAAXACAQAAA2IFBAIDAw8DThtAEwABAAGFAgEAAANiBQQCAwMPA05ZQA0AAAAgACAVFiUVBgcaKzEiNTU0MzI3NjY3NjMyFwYGBxYWMzIVFRQjIicGBgcGBggISR8JHBsJFgwNCxgOIzkiCAhdQQQIBQpLCDwIHAgwMxEIGjYaFREIPAg7BgsFDRgAAAH/+AAAAOEBdgAZACVAIgMCAgEAAUwQCAIASgAAAAFhAgEBAQ8BTgAAABkAGRUDBxcrMSI1NTQzMjY3JiYnJjU0NjcWFhcWFRQGBwYICC5fJAcSCxMjHgIMCQ8TEVsIPAgVEBc3IDIRFi4QDjksQiQPNyA3AAAA//8ARv8xAtMBmAImAB8AAAEHBS8AxP/zAAmxAQG4//OwNSsA//8ARv8xA0MBGAImACAAAAEHBS8A4v/zAAmxAQG4//OwNSsA////+P8xATUA5AImACEAAAEGBS/q8wAJsQEBuP/zsDUrAAAA////+P8xAOEBdgImACIAAAEGBS/W8wAJsQEBuP/zsDUrAAAA//8ARv8LAtMBmAImAB8AAAEHBTgAqgARAAixAQOwEbA1KwAA//8ARv8LA0MBGAImACAAAAEHBTgAyAARAAixAQOwEbA1KwAA////+P8LAXkA5AImBfkAAAEGBTjuEQAIsQEDsBGwNSv////4/wsBMAF2AiYF+AAAAQYFONcRAAixAQOwEbA1K///AEb+5gLTAZgCJgAfAAABBwUxAQUADwAIsQECsA+wNSsAAP//AEb+5gNDARgCJgAgAAABBwUxASMADwAIsQECsA+wNSsAAP////j+5gE1AOQCJgAhAAABBgUxKw8ACLEBArAPsDUr////+P7mAOEBdgImACIAAAEGBTEXDwAIsQECsA+wNSv//wBG/xMC0wGYAiYAHwAAAQcFPQDNAA8ACLEBBLAPsDUrAAD//wBG/xMDQwEYAiYAIAAAAQcFPQDrAA8ACLEBBLAPsDUrAAD////4/xMBeQDkAiYF+QAAAQYFPREPAAixAQSwD7A1K/////j/EwEkAXYCJgX4AAABBgU9+g8ACLEBBLAPsDUr////+AAAATUA5AIGACEAAP////gAAADhAXYCBgAiAAD//wBGAAAC0wHJAiYAHwAAAQcFMwCS//YACbEBArj/9rA1KwD//wBGAAADQwHJAiYAIAAAAQcFMwCc//YACbEBArj/9rA1KwD////4AAABeQG/AiYF+QAAAQYFM+zsAAmxAQK4/+ywNSsAAAD////4AAABDgI3AiYAIgAAAQYFM7BkAAixAQKwZLA1K///AEb/pgLTAckCJgAfAAAAJwXzATP94QEHBTMAkv/2ABKxAQK4/eGwNSuxAwK4//awNSv//wBG/6YDQwHJAiYAIAAAACcFMwCc//YBBwXzATP94QASsQECuP/2sDUrsQMCuP3hsDUr////+P+wAXkBvwImBfkAAAAmBTPs7AEHBfMARP3rABKxAQK4/+ywNSuxAwK4/euwNSsAAP////j/uQEOAjcCJgAiAAAAJgUzsGQBBwXzAD/99AARsQECsGSwNSuxAwK4/fSwNSsAAAD//wBGAAAC0wH5AiYAHwAAAQcFNwCI/98ACbEBA7j/37A1KwD//wBGAAADQwH5AiYAIAAAAQcFNwCS/98ACbEBA7j/37A1KwD////4AAABeQHvAiYF+QAAAQYFN+LVAAmxAQO4/9WwNSsAAAD////4AAABPQJnAiYF+AAAAQYFN95NAAixAQOwTbA1K///AEYAAALTAgICJgAfAAABBwU5AJL/9gAJsQEDuP/2sDUrAP//AEYAAANDAgICJgAgAAABBwU5AJz/9gAJsQEDuP/2sDUrAP////gAAAF5AfgCJgX5AAABBgU57OwACbEBA7j/7LA1KwAAAP////gAAAELAnACJgAiAAABBgU5sGQACLEBA7BksDUr//8ARgAAAtMCDgImAB8AAAEHBeAAzv5gAAmxAQK4/mCwNSsA//8ARgAAA0MCDgImACAAAAEHBeAA2P5gAAmxAQK4/mCwNSsA////+AAAAXkCBAImBfkAAAEHBeAAKP5WAAmxAQK4/lawNSsA////+AAAAP8CfAImACIAAAEHBeD/7P7OAAmxAQK4/s6wNSsA//8ARgAAAtMCJwImAB8AAAEHBTAA8QAiAAixAQKwIrA1KwAA//8ARgAAA0MCJwImACAAAAEHBTAA+wAiAAixAQKwIrA1KwAA////+AAAAXkCHQImBfkAAAEGBTBLGAAIsQECsBiwNSv////4AAABJAKVAiYF+AAAAQcFMABHAJAACLEBArCQsDUrAAD//wBGAAAC0wH7AiYAHwAAAQcFPACyAA4ACLEBBLAOsDUrAAD//wBGAAADQwH7AiYAIAAAAQcFPAC8AA4ACLEBBLAOsDUrAAD////4AAABeQHxAiYF+QAAAQYFPAwEAAixAQSwBLA1K/////gAAAEkAmkCJgX4AAABBgU8CHwACLEBBLB8sDUr//8ARv86AtMBmAImAB8AAAEHBf0AggAEAAixAQOwBLA1KwAA//8ARv8rA0MBGAImACAAAAEHBf0AoP/1AAmxAQO4//WwNSsA////+P8rAfkA5AImBhUAAAEGBf0W9QAJsQEDuP/1sDUrAAAA////+P8rAcABdgImBhQAAAEGBf309QAJsQEDuP/1sDUrAAAA//8ARv8xAtMCAgImAB8AAAAnBS8AxP/zAQcFOQCS//YAErEBAbj/87A1K7ECA7j/9rA1K///AEb/MQNDAgICJgAgAAAAJwUvAOL/8wEHBTkAnP/2ABKxAQG4//OwNSuxAgO4//awNSv////4/zEBNQH4AiYAIQAAACYFL+rzAQYFOcTsABKxAQG4//OwNSuxAgO4/+ywNSv////4/zEBCwJwAiYAIgAAACYFL9bzAQYFObBkABGxAQG4//OwNSuxAgOwZLA1KwD//wBG/wMC0wGYAiYAHwAAAQcFOwCl//0ACbEBA7j//bA1KwD//wBG/wMDQwEYAiYAIAAAAQcFOwDD//0ACbEBA7j//bA1KwD////4/wMBeQDkAiYF+QAAAQYFO+n9AAmxAQO4//2wNSsAAAD////4/wMBLwF2AiYF+AAAAQYFO9L9AAmxAQO4//2wNSsAAAD//wBG/wMC0wHJAiYAHwAAACcFMwCS//YBBwU7AKX//QASsQECuP/2sDUrsQMDuP/9sDUr//8ARv8DA0MByQImACAAAAAnBTMAnP/2AQcFOwDD//0AErEBArj/9rA1K7EDA7j//bA1K/////j/AwF5Ab8CJgX5AAAAJgUz7OwBBgU76f0AErEBArj/7LA1K7EDA7j//bA1K/////j/AwFGAjcCJgX4AAAAJgUz6GQBBgU70v0AEbEBArBksDUrsQMDuP/9sDUrAP//AEb/OwLTAdYCJgAfAAAAJwU0AMT//QEHBS0AogAJABGxAQK4//2wNSuxAwGwCbA1KwD//wBG/zsDQwHWAiYAIAAAACcFLQCsAAkBBwU0AOL//QARsQEBsAmwNSuxAgK4//2wNSsA////+P87AXkBzAImBfkAAAAmBTQI/QEGBS38/wASsQECuP/9sDUrsQMBuP//sDUr////+P87ATQCRAImBfgAAAAmBTTx/QEGBS34dwARsQECuP/9sDUrsQMBsHewNSsA//8ARv8XAtMBmAImAB8AAAEHBjoBDAATAAixAQGwE7A1KwAA//8ARv8XA0MBGAImACAAAAEHBjoBKgATAAixAQGwE7A1KwAA////+P8XAXkA5AImBfkAAAEGBjpQEwAIsQEBsBOwNSv////4/xcBJAF2AiYF+AAAAQYGOjkTAAixAQGwE7A1K///AEYAAALTAfoCJgAfAAABBwX+ANH/wAAJsQEBuP/AsDUrAP//AEYAAANDAfoCJgAgAAABBwX+ANv/wAAJsQEBuP/AsDUrAP////gAAAF5AfACJgX5AAABBgX+K7YACbEBAbj/trA1KwAAAP////gAAAEkAmgCJgX4AAABBgX+Jy4ACLEBAbAusDUr//8ARv8XAtMBmAImAB8AAAEHBjkA+QAxAAixAQGwMbA1KwAA//8ARv8XA0MBGAImACAAAAEHBjkBFwAxAAixAQGwMbA1KwAA////+P8XAXkA5AImBfkAAAEGBjk9MQAIsQEBsDGwNSv////5/xcBJQF2ACYF+AEAAQYGOScxAAixAQGwMbA1K///AET+4QJrAX0CJgCJAAABBwZAAMAAdwAIsQEBsHewNSsAAP//AET+4gKrAWcCJgCKAAABBwZAAJgAWQAIsQEBsFmwNSsAAP////j/SAKrAVQCJgCLAAABBwUvAKsACgAIsQEBsAqwNSsAAP////j/SAJaAVQCJgCMAAABBwUvAKsACgAIsQEBsAqwNSsAAP//AET+4QJrAX0CJgCJAAABBwV/AKIAmAAIsQEDsJiwNSsAAP//AET+4gKrAWcCJgCKAAABBgV/enoACLEBA7B6sDUr////+P8iAqsBVAImAIsAAAEHBTgAkQAoAAixAQOwKLA1KwAA////+P8iAloBVAImAIwAAAEHBTgAkQAoAAixAQOwKLA1KwAA//8ARP7hAmsBfQImAIkAAAEHBT8AxgCUAAixAQSwlLA1KwAA//8ARP7iAqsBZwImAIoAAAEHBT8AngB2AAixAQSwdrA1KwAA////+P8qAqsBVAImAIsAAAEHBT0AtAAmAAixAQSwJrA1KwAA////+P8qAloBVAImAIwAAAEHBT0AtAAmAAixAQSwJrA1KwAA//8ARP7hAmsCRwImAIkAAAAnBS0AiwB6AQcFfwCiAJgAELEBAbB6sDUrsQIDsJiwNSsAAP//AET+4gKrAikCJgCKAAAAJwUtAIsAXAEGBX96egAQsQEBsFywNSuxAgOwerA1K/////j/IgKrAi4CJgCLAAAAJgUtX2EBBwU4AJEAKAAQsQEBsGGwNSuxAgOwKLA1K/////j/IgJaAi4CJgCMAAAAJgUtX2EBBwU4AJEAKAAQsQEBsGGwNSuxAgOwKLA1K///AET+4QJrAX0CJgCJAAABBwU1ALQAcwAIsQECsHOwNSsAAP//AET+4gKrAWcCJgCKAAABBwU1AIwAVQAIsQECsFWwNSsAAP////j/UgKrAVQCJgCLAAABBwU0AKsAFAAIsQECsBSwNSsAAP////j/UgJaAVQCJgCMAAABBwU0AKsAFAAIsQECsBSwNSsAAP//AET+4QJrAX0CJgCJAAABBwUyAPkApwAIsQECsKewNSsAAP//AET+4gKrAWcCJgCKAAABBwUyANEAiQAIsQECsImwNSsAAP////j+/QKrAVQCJgCLAAABBwUxAOwAJgAIsQECsCawNSsAAP////j+/QJaAVQCJgCMAAABBwUxAOwAJgAIsQECsCawNSsAAAABAET+4QJrAX0AMABGQEMPCAIEAS0BBQQuAQAFA0wAAgABBAIBaQADAAQFAwRpAAUAAAVZAAUFAGEGAQAFAFEBACspIB8cGhYUDQsAMAEwBwcWKwEiJjU0Njc2Ny4CIyIGByYmNTQ2MzIWFxYWMzcHBgYjDgIHBgYVFBYzMjY3FwYGAWh8hz02Nz4MMzgWHiskBglDNitTKipWLkIdDhwOKV5ZJTc8cHM+ejwMSX/+4X53PnsvLxgFEQ4PFwUVDCYuFg0NFgJNAgIDGSgaJlwyT1QPDSEoJQABAET+4gKrAWcAQgBTQFASCgIEAzUkAgUELi0CBgVBQAIHBgRMAAIAAQMCAWkAAwAEBQMEaQAHCAEABwBlAAUFBmEABgYPBk4BAD89MTArKSIfHRsYFhAOAEIBQgkHFisBIiYmNTQ2NzY2NyYmJyYjIgYHJjU0NjMyFhcWMzcHBgYHIgYHHgIXFhYzMhUVFCMiJicmJwYGBwYGFRQWMzI3FwYBQUNjNzMuH08uKjMRGxgfKiQPQzYdRDtoUkIdDh4PDRkOEBYfGhY8KQgIWVwdHhJbgyANDm5kVn4Ohv7iNmFAOGcqHC4QExUGChAXDxgmLRUaMAJNAQIBAgIjJhIGBAQIPAghJSVDFUwyFCwXRkwkIVMAAAAAAf/4AAACqwFUADwARkBDEwEDASUKAgQDNQEABC0DAgMGAARMAAIAAQMCAWkAAwAEAAMEaQUBAAAGYQgHAgYGDwZOAAAAPAA7FCYSFiYpFQkHHSsxIjU1NDMyNjc2NyYmJyYmIyIGByY1NDYzMhYXFhYXFjMHLgInFhYXFjMyFRUUIyYmJyYmJwYGBw4DCAheijdBIxMnEyc0Gh8qJQ5CNiBBKzRJJSZJJwgjJAwLGRQkbgkJSlsdDhsMGzYbJT9FWAg8CBUZHQcJFw4dFxAXEBcmLhkeIyUICUoBAgQBEhYFCQg8CAEVFwwlGQofDhMZDgYAAAH/+AAAAloBVAAsAEdARBMBAwELAQQDIQEABAMCAgUABEwAAwEEAQMEgAAEAAEEAH4AAgABAwIBaQAAAAVhBgEFBQ8FTgAAACwAKyMWJikVBwcbKzEiNTU0MzI2NzY2NyYnJiYjIgYHJjU0NjMyFhcWFhcWMwcmJiMiBgYHDgMICEpzKkNBGCcmKDMaHyolDkI2IEErNUklJkgnECkXFyk3LSU/RVgIPAgNDRcVBBMfIBgQFxAXJi4bICYnCAlJAgMIGBcTGQ4GAAAA//8ARP7hAmsCXgImAIkAAAEPBYMBDf9wRmYACbEBAbj/cLA1KwAAAP//AET+4gKrAkACJgCKAAABDwWDAQ3/UkZmAAmxAQG4/1KwNSsAAAD////4AAACqwJFAiYAiwAAAQ8FgwDh/1dGZgAJsQEBuP9XsDUrAAAA////+AAAAloCRQImAIwAAAEPBYMA4f9XRmYACbEBAbj/V7A1KwAAAP//AET+4QJrApgCJgCJAAABBwUwANoAkwAIsQECsJOwNSsAAP//AET+4gKrAnoCJgCKAAABBwUwANoAdQAIsQECsHWwNSsAAP////gAAAKrAn8CJgCLAAABBwUwAK4AegAIsQECsHqwNSsAAP////gAAAJaAn8CJgCMAAABBwUwAK4AegAIsQECsHqwNSsAAP//AET+4QJrAjoCJgCJAAABBgUze2cACLEBArBnsDUr//8ARP7iAqsCHAImAIoAAAEGBTN7SQAIsQECsEmwNSv////4AAACqwIhAiYAiwAAAQYFM09OAAixAQKwTrA1K/////gAAAJaAiECJgCMAAABBgUzT04ACLEBArBOsDUr//8ARP7hAmsCcwImAIkAAAEGBTl7ZwAIsQEDsGewNSv//wBE/uICqwJVAiYAigAAAQYFOXtJAAixAQOwSbA1K/////gAAAKrAloCJgCLAAABBgU5T04ACLEBA7BOsDUr////+AAAAloCWgImAIwAAAEGBTlPTgAIsQEDsE6wNSv//wBE/uECawF9AiYAiQAAAQcFOgCc/mQACbEBA7j+ZLA1KwD//wBE/uICqwFnAiYAigAAAQcFOgB0/kYACbEBA7j+RrA1KwD////4/xoCqwFUAiYAiwAAAQcFOwCMABQACLEBA7AUsDUrAAD////4/xoCWgFUAiYAjAAAAQcFOwCMABQACLEBA7AUsDUrAAD//wBE/uECawJHAiYAiQAAAQcFLQCLAHoACLEBAbB6sDUrAAD//wBE/uICqwIpAiYAigAAAQcFLQCLAFwACLEBAbBcsDUrAAD////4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AAmxAQG4/3ywNSsA////7P5RAaUBVQAmANQAAAEHBjn/6f9rAAmxAQG4/2uwNSsA////7P58AU8BVQImANMAAAAnBS//vv8+AQYGTQAAAAmxAQG4/z6wNSsAAAD////s/nwBpQFVAiYA1AAAACcFL/++/z4BBgZNAAAACbEBAbj/PrA1KwAAAP///+z/NAFQAg0CJgDTAAABBgUz8joACLEBArA6sDUr////7P80AaUCDQImANQAAAEGBTPyOgAIsQECsDqwNSv////s/zQBTwJGAiYA0wAAAQYFOfI6AAixAQOwOrA1K////+z/NAGlAkYCJgDUAAABBgU58joACLEBA7A6sDUr////7P80AU8CPwImANMAAAEGBTwSUgAIsQEEsFKwNSv////s/zQBpQI/AiYA1AAAAQYFPBJSAAixAQSwUrA1K////+z/NAFPAikAJgDTAAABBgWtZTEACLEBAbAxsDUr////7P80AaUCKQAmANQAAAEGBa1lMQAIsQEBsDGwNSv////s/zQBcgFVACYA0wAAAQcGGgBY/pEACbEBAbj+kbA1KwAAAf/s/zQBpQFVACwASEBFKSUkEQQFBAUBAQIEAQABA0waAQRKAAEGAQABAGUABAQFYQAFBQ9NAAICA18AAwMQAk4BACgnIiEODQwLCQcALAEsBwcWKxciJiYnNxYWMzI2NyM1MzY2NyYmJyYmNTQ2NxYWFxYWFxYzMhUVFCMiJw4CbxAxMhANHC8UMlEcka8GCwQHDwkiIB4cBAkHFCAEIiwICC8jCz5czBIaDCEFBiglMAwZDRAfED1JGRofDQ0fETRhIxQIPAgYRWc4AAAA////7P80AU8CawImANMAAAEGBTBRZgAIsQECsGawNSv////s/zQBpQJrAiYA1AAAAQYFMFFmAAixAQKwZrA1K////+z/NAFPAh4CJgDTAAABBwWDAIv/dAAJsQEBuP90sDUrAP///+z/NAGlAh4CJgDUAAABBwWDAIv/dAAJsQEBuP90sDUrAP///+z/NAFPAqgAJgDTAAABBgZFQTsACLEBBLA7sDUr////7P80AaUCqAAmANQAAAEGBkVBOwAIsQEEsDuwNSv////s/zQBTwL5ACYA0wAAAQcFgQC+AG0ACLEBAbBtsDUrAAD////s/zQBpQL5AiYA1AAAAQcFgQC+AG0ACLEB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JAQuL25VikALKiAZPSYrKhQIPDUbLDdSQAgIAxEXValVSIUoKgY8TgkJMFcjSkdGIh4RGDATFRgjIDwbFCcSFSUaJRMIIhoNExchGwcVChYbCSNHIxNSNDYuFBQwCDwIIyZJAP////gAAAHcAo4CBgF1AAD////4AAABjQKOAgYBdgAA//8ARAAAAsACpQImAXcAAAEHBg4Bdf+5AAmxAQK4/7mwNSsA//8AQwAAAw8CpQImAXgAAAEHBg4Bdf+5AAmxAQK4/7mwNSsA////9QAAAdwCpQImAXUAAAEGBg5JuQAJsQECuP+5sDUrAAAA////+AAAAY0CpQImAXYAAAEGBg5TuQAJsQECuP+5sDUrAAAA//8ARP8LAsACjgImAXcAAAEHBTgA8gARAAixAQOwEbA1KwAA//8AQ/8LAw8CjgImAXgAAAEHBTgA8gARAAixAQOwEbA1KwAA////+P8LAdwCjgImAXUAAAEGBTj1EQAIsQEDsBGwNSv////4/wsBjQKOAiYBdgAAAQYFOPURAAixAQOwEbA1K///AEQAAALAApUCJgF3AAABBwYTAPgAkAAIsQEBsJCwNSsAAP//AEMAAAMPApUCJgF4AAABBwYTAPgAkAAIsQEBsJCwNSsAAP////gAAAHcApUCJgF1AAABBwYT/8wAkAAIsQEBsJCwNSsAAP////gAAAGNApUCJgF2AAABBwYT/8wAkAAIsQEBsJCwNSsAAP//AEQAAALAAtECJgF3AAABBwYPASz/ggAJsQEDuP+CsDUrAP//AEMAAAMPAtECJgF4AAABBwYPASz/ggAJsQEDuP+CsDUrAP////gAAAHcAtECJgF1AAABBgYPAIIACbEBA7j/grA1KwAAAP////gAAAGNAtECJgF2AAABBgYPAIIACbEBA7j/grA1KwAAAP//AET/AwLAAo4CJgF3AAABBwU7AO3//QAJsQEDuP/9sDUrAP//AEP/AwMPAo4CJgF4AAABBwU7AO3//QAJsQEDuP/9sDUrAP////j/AwHcAo4CJgF1AAABBgU78P0ACbEBA7j//bA1KwAAAP////j/AwGNAo4CJgF2AAABBgU78P0ACbEBA7j//bA1KwAAAP//AEQAAALAAvACJgF3AAABBwYFAdv/rgAJsQEBuP+usDUrAP//AEMAAAMPAvECJgF4AAABBwYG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/z0BeQHbAiYF+QAAACYFNPz/AQYFrV/jABKxAQK4//+wNSuxAwG4/+OwNSv////4/zsBNAJTAiYF+AAAACYFNPH9AQYFrVtbABGxAQK4//2wNSuxAwGwW7A1KwD//wBE/voCSAFUAgYCOwAA//8ARP77AsAAXQIGAjwAAP////j/OwF5AOQCJgX5AAABBgU0CP0ACbEBArj//bA1KwAAAP////j/OwE0AXYCJgX4AAABBgU08f0ACbEBArj//bA1KwAAAP//AAL++gJIAVQCJgI7AAABBwUz/7n/KwAJsQECuP8rsDUrAP//AD/++wLAAQYCJgI8AAABBwXu//b/MwAJsQECuP8zsDUrAP////j/OwF5Ab8CJgX5AAAAJgUz7OwBBgU0CP0AErEBArj/7LA1K7EDArj//bA1K/////j/OwEZAjcCJgAiAAAAJgUzsGQBBgU01v0AEbEBArBksDUrsQMCuP/9sDUrAP//ABT++gJIAVQCJgI7AAABBwU5/7n/KwAJsQEDuP8rsDUrAP//AD3++wLAATcCJgI8AAABBwXs/+L/KwAJsQEDuP8rsDUrAP////j/OwF5AfgCJgX5AAAAJgU57OwBBgU0CP0AErEBA7j/7LA1K7EEArj//bA1K/////j/OwEZAnACJgAiAAAAJgU5sGQBBgU01v0AEbEBA7BksDUrsQQCuP/9sDUrAP//AET++gJIAaYCJgI7AAABBwYLAED+zwAJsQEBuP7PsDUrAP//AET++wLAAR0CJgI8AAABBwYLAH7+RgAJsQEBuP5GsDUrAP////j/OwF5AckCJgX5AAAAJgU0CP0BBwYLAAD+8gASsQECuP/9sDUrsQMBuP7ysDUrAAD////4/zsBGQIjAiYAIgAAACYFNNb9AQcGC//f/0wAErEBArj//bA1K7EDAbj/TLA1KwAA//8ARP76AkgBpQImAjsAAAEHBgwAU/7OAAmxAQG4/s6wNSsA//8ARP77AsABJwImAjwAAAEHBgwAkf5QAAmxAQG4/lCwNSsA////+P87AXkByQImBfkAAAAmBTQI/QEHBgwAAP7yABKxAQK4//2wNSuxAwG4/vKwNSsAAP////j/OwEZAiMCJgAiAAAAJgU01v0BBwYM/+z/TAASsQECuP/9sDUrsQMBuP9MsDUrAAD//wBE/Z4CSAFUAiYCOwAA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AeECJgX0AAABBwU0AdIAEQAIsQICsBGwNSsAAP//AET/OwNCAYcCJgFMAAABBwU0Ab7//QAJsQICuP/9sDUrAP////j/OwGUAXYCJgFkAAABBgU0D/0ACbECArj//bA1KwAAAP////j/OwFxAdACJgFlAAABBgU0Lf0ACbECArj//bA1KwAAAP//AET/FwMdAeECJgX0AAABBwU7AbMAEQAIsQIDsBGwNSsAAP//AET/AwNCAYcCJgFMAAABBwU7AZ///QAJsQIDuP/9sDUrAP////j/AwGUAXYCJgFkAAABBgU78P0ACbECA7j//bA1KwAAAP////j/AwFxAdACJgFlAAABBgU7Dv0ACbECA7j//bA1KwAAAP//AET+zwHCAioCJgHlAAABBgUtIl0ACLEBAbBdsDUr//8ARP7PAiMCKgImAeYAAAEGBS1NXQAIsQIBsF2wNSv////4AAABrgIqAiYB5wAAAQYFLQddAAixAgGwXbA1K/////gAAAGZAioCJgHoAAABBgUtNl0ACLECAbBdsDUr//8ARP7PAcIBXQImAeUAAAEGBS9v8wAJsQEBuP/zsDUrAAAA//8ARP7PAiMBVAImAeYAAAEHBS8Anf/zAAmxAgG4//OwNSsA////+P8xAa4BVAImAecAAAEGBS8e8wAJsQIBuP/zsDUrAAAA////+P8xAZkBVAImAegAAAEGBS8y8wAJsQIBuP/zsDUrAAAA//8ARP5JAhcBdQImAfUAAAAmBS1LqAEHBTQAVv8LABKxAQG4/6iwNSuxAgK4/wuwNSsAAP//AET+SQJbAXUCJgH4AAAAJwU0AFb/CwEGBS1LqAASsQECuP8LsDUrsQMBuP+osDUrAAD////4/zsBeQHMAiYF+QAAACYFLfz/AQYFNAj9ABKxAQG4//+wNSuxAgK4//2wNSv////4/zsBNAJEAiYF+AAAACYFNPH9AQYFLfh3ABGxAQK4//2wNSuxAwGwd7A1KwD//wBE/voCFwJiAiYB9QAAAQYF4kuoAAmxAQO4/6iwNSsAAAD//wBE/voCWwJiAiYB+AAAAQYF4kuoAAmxAQO4/6iwNSsAAAD////yAAABLwK5ACYAIfoAAQYF4s7/AAmxAQO4//+wNSsAAAD////4AAABCQLUAiYGCAAAAQYF4tYaAAixAQOwGrA1K///AET++gIXAkwCJgH1AAABBgUuS6gACbEBArj/qLA1KwAAAP//AET++gJbAkwCJgH4AAABBgUuS6gACbEBArj/qLA1KwAAAP////gAAAE1AqMCJgAhAAABBgUu1P8ACbEBArj//7A1KwAAAP////gAAADwAr4CJgYIAAABBgUu1hoACLEBArAasDUr//8ARP76AkcCnwImAb0AAAEHBhoBLf/sAAmxAQG4/+ywNSsA//8ARP76AmACnwImAb8AAAEHBhoBI//vAAmxAQG4/++wNSsA////+AAAAQYCnwImAcAAAAEGBhgA2AAJsQEBuP/YsDUrAAAA////9gAAAOICnwImAcMAAAEGBhgA2AAJsQEBuP/YsDUrAAAA//8ApABCAfMCsAImAcUAAAEHBhgBEQBOAAixAQGwTrA1KwAA//8ARP76A8ICJQImAPcAAAEHBTACUwAgAAixAQKwILA1KwAA//8ARP76BAkCJQAmAPgAAAEHBTACUwAgAAixAQKwILA1KwAA////+AAAAqgCJQImAPkAAAEHBTAA6wAgAAixAQKwILA1KwAA////+AAAAl8CJQImAPoAAAEHBTAA6wAgAAixAQKwILA1KwAA//8ARP76A8ICYgImAPcAAAEHBkUCQ//1AAmxAQS4//WwNSsA//8ARP76BAkCYgImAPgAAAEHBkUCQ//1AAmxAQS4//WwNSsA////+AAAAqgCYgImAPkAAAEHBkUA2//1AAmxAQS4//WwNSsA////+AAAAl8CYgImAPoAAAEHBkUA2//1AAmxAQS4//WwNSsA//8ARP7hAmsCfwImAIkAAAEHBeAAt/7RAAmxAQK4/tGwNSsA//8ARP7iAqsCYQAmAIoAAAEHBeAAt/6zAAmxAQK4/rOwNSsA////+AAAAqsCZgImAIsAAAEHBeAAi/64AAmxAQK4/riwNSsA////+AAAAloCZgImAIwAAAEHBeAAi/64AAmxAQK4/riwNSsA//8ARP76A8ICUgImAPcAAAEHBhICP/9xAAmxAQG4/3GwNSsA//8ARP76BAkCUgImAPgAAAEHBhICVP9xAAmxAQG4/3GwNSsA////+AAAAqgCUgImAPkAAAEHBhIA4v9xAAmxAQG4/3GwNSsA////+AAAAl8CUgImAPoAAAEHBhIA4v9xAAmxAQG4/3GwNSsA//8ARP76A8IB4wIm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////+P8xA3sCLgAnACYCmgAAAAYAowAA//8ARP5OBn4CLgAnACUFSQAAACcAowKvAAAABgJGAAD////s/zECyQFVACcAJQGUAAAABgDUAAD////s/zECyQIaACcAJQGUAAAABgDWAAD//wBE/s8C8QF2ACcAJgIQAAAABgHmAAD//wBE/s8DRQFUACcAJQIQAAAABgHmAAD////4/zEC0gFUACcAJQGdAAAABgHnAAD////4/zECfgF2ACcAJgGdAAAABgHnAAD//wBE/voDfgF1ACcAJQJJAAAABgHuAAD////4/zECsgGnACcAJQF9AAAABgIFAAD////4/zECXgGnACcAJgF9AAAABgIFAAD//wBE/vsDkAF2ACcAJgKvAAAABgI8AAD//wBE/vsD5ADkACcAJQKvAAAABgI8AAD//wBE/k4DkAF2ACcAJgKvAAAABgJGAAD//wBE/k4D5ADkACcAJQKvAAAABgJGAAD//wBE/uIDqAI3ACcAOAKaAAAABgByAAD////4/0gDqAI3ACcAOAKaAAAABgBzAAD////4/0gFRQI3ACcAOAQ3AAAAJwBzAZ0AAAAGAecAAP//AET++wbCAb8AJwA3BUkAAAAnAHMCrwAAAAYCPAAA//8ARP5OBsIBvwAnADcFSQAAACcAcwKvAAAABgJGAAD//wBE/uIDqAI3ACcAOAKaAAAABgCKAAD////4AAADqAI3ACcAOAKaAAAABgCLAAD//wBE/uIGrQG/ACcANwU0AAAAJwCLApoAAAAGAHIAAP////j/SAZCAjcAJwA4BTQAAAAnAIsCmgAAAAYAcwAA////+AAABUUCNwAnADgENwAAACcAiwGdAAAABgHnAAD//wBE/uIDqAI3ACcAOAKaAAAABgCiAAD////4AAADqAI3ACcAOAKaAAAABgCjAAD////4AAAFRQI3ACcAOAQ3AAAAJwCjAZ0AAAAGAecAAP//AET++wbCAi4AJwA3BUkAAAAnAKMCrwAAAAYCPAAA//8ARP5OBsICLgAnADcFSQAAACcAowKvAAAABgJGAAD////s/zQDDQG/ACcANwGUAAAABgDUAAD////s/zQDDQIaACcANwGUAAAABgDWAAD//wBE/s8DHgI3ACcAOAIQAAAABgHmAAD//wBE/s8DiQG/ACcANwIQAAAABgHmAAD////4AAADFgG/ACcANwGdAAAABgHnAAD////4AAACqwI3ACcAOAGdAAAABgHnAAD////4/0gFRQI3ACcAOAQ3AAAAJwHnApoAAAAGAHMAAP////gAAAVFAjcAJwA4BDcAAAAnAecCmgAAAAYAiwAA////+AAABUUCNwAnADgENwAAACcB5wKaAAAABgCjAAD//wBE/vsFxQG/ACcANwRMAAAAJwHnAq8AAAAGAjwAAP//AET+TgXFAb8AJwA3BEwAAAAnAecCrwAAAAYCRgAA//8ARP76A8IBvwAnADcCSQAAAAYB7gAA////+P80AvYBvwAnADcBfQAAAAYCBQAA////+P80AosCNwAnADgBfQAAAAYCBQAA//8ARP77A70CNwAnADgCrwAAAAYCPAAA//8ARP77BCgBvwAnADcCrwAAAAYCPAAA//8ARP5OA70CNwAnADgCrwAAAAYCRgAA//8ARP5OBCgBvwAnADcCrwAAAAYCRgAA//8ARP7iA6UCcAAnAEQCmgAAAAYAcgAA////7P80Aw0B+AAnAEMBlAAAAAYA1AAA////7P80Aw0CGgAnAEMBlAAAAAYA1gAA//8ARP7PAxsCcAAnAEQCEAAAAAYB5gAA//8ARP7PA4kB+AAnAEMCEAAAAAYB5gAA////+AAAAxYB+AAnAEMBnQAAAAYB5wAA////+AAAAqgCcAAnAEQBnQAAAAYB5wAA//8ARP76A8IB+AAnAEMCSQAAAAYB7gAA////+P80AvYB+AAnAEMBfQAAAAYCBQAA//8ARP77A7oCcAAnAEQCrwAAAAYCPAAA//8ARP77BCgB+AAnAEMCrwAAAAYCPAAA//8ARP5OA7oCcAAnAEQCrwAAAAYCRgAA//8ARP5OBCgB+AAnAEMCrwAAAAYCRgAA//8ARP7iBPQBZwAnAHQCmgAAAAYAigAA////+P9IBPQBVAAnAHQCmgAAAAYAiwAA//8ARP77B6MBVAAnAHQFSQAAACcAiwKvAAAABgI8AAD//wBE/k4H9AFUACcAcwVJAAAAJwCLAq8AAAAGAkYAAP//AET+zwRqAVQAJwB0AhAAAAAGAeYAAP////j/SAP3AVQAJwB0AZ0AAAAGAecAAP//AET+4gbiAWcAJwBzBDcAAAAnAecCmgAAAAYAigAA////+P9IBpEBVAAnAHQENwAAACcB5wKaAAAABgCLAAD//wBE/vsG9wFUACcAcwRMAAAAJwHnAq8AAAAGAjwAAP//AET+Tgb3AVQAJwBzBEwAAAAnAecCrwAAAAYCRgAA//8ARP77BQkBVAAnAHQCrwAAAAYCPAAA//8ARP77BVoBVAAnAHMCrwAAAAYCPAAA//8ARP5OBQkBVAAnAHQCrwAAAAYCRgAA//8ARP5OBVoBVAAnAHMCrwAAAAYCRgAA//8ARP7iBPQBZwAnAIwCmgAAAAYAcgAA////+P9IBPQBVAAnAIwCmgAAAAYAcwAA//8ARP5OB/QBVAAnAIsFSQAAACcAcwKvAAAABgJGAAD//wBE/s8EagFUACcAjAIQAAAABgHmAAD////4AAAD9wFUACcAjAGdAAAABgHnAAD//wBE/vsG9wFUACcAiwRMAAAAJwHnAq8AAAAGAjwAAP//AET+Tgb3AVQAJwCLBEwAAAAnAecCrwAAAAYCRgAA//8ARP77BQkBVAAnAIwCrwAAAAYCPAAA//8ARP77BVoBVAAnAIsCrwAAAAYCPAAA//8ARP5OBQkBVAAnAIwCrwAAAAYCRgAA//8ARP5OBVoBVAAnAIsCrwAAAAYCRgAA////+AAAAqsCfwImAIsAAAEHBTAArgB6AAixAQKwerA1KwAA////+P9IAqsCIQImAIsAAAAmBTNPTgEHBS8AqwAKABCxAQKwTrA1K7EDAbAKsDUr//8ARP7iBPQCLgAnAKQCmgAAAAYAcgAA////+P9IBPQCLgAnAKQCmgAAAAYAcwAA//8ARP7iBPQCLgAnAKQCmgAAAAYAigAA//8ARP7PBGoCLgAnAKQCEAAAAAYB5gAA////+AAAA/cCLgAnAKQBnQAAAAYB5wAA//8ARP77BQkCLgAnAKQCrwAAAAYCPAAA//8ARP77BVoCLgAnAKMCrwAAAAYCPAAA//8ARP5OBQkCLgAnAKQCrwAAAAYCRgAA//8ARP5OBVoCLgAnAKMCrwAAAAYCRgAA//8ARP7iBPkBZwAnAPoCmgAAAAYAcgAA////+P9IBUIBVAAnAPkCmgAAAAYAcwAA////+P9IBPkBVAAnAPoCmgAAAAYAcwAA////+P9IB5MBVAAnAPoFNAAAACcAcwKaAAAABgCLAAD//wBE/vsH8QFUACcA+QVJAAAAJwBzAq8AAAAGAjwAAP//AET+4gT5AWcAJwD6ApoAAAAGAIoAAP////gAAAVCAVQAJwD5ApoAAAAGAIsAAP////gAAAT5AVQAJwD6ApoAAAAGAIsAAP////j/SAeTAVQAJwD6BTQAAAAnAIsCmgAAAAYAcwAA//8ARP7iBPkCKQAnAPoCmgAAAAYAogAA////+AAABUICLgAnAPkCmgAAAAYAowAA////+AAABPkCLgAnAPoCmgAAAAYAowAA//8ARP77B/ECLgAnAPkFSQAAACcAowKvAAAABgI8AAD//wBE/k4H8QIuACcA+QVJAAAAJwCjAq8AAAAGAkYAAP///+z/NAPzAVUAJwD6AZQAAAAGANQAAP///+z/NAQ8AVUAJwD5AZQAAAAGANQAAP//AET+zwRvAVQAJwD6AhAAAAAGAeYAAP////gAAARFAVQAJwD5AZ0AAAAGAecAAP////gAAAP8AVQAJwD6AZ0AAAAGAecAAP////j/SAaWAVQAJwD6BDcAAAAnAecCmgAAAAYAcwAA//8ARP7iBt8BZwAnAPkENwAAACcB5wKaAAAABgCKAAD////4AAAGlgFUACcA+gQ3AAAAJwHnApoAAAAGAIsAAP//AET+zwZVAVQAJwD5A60AAAAnAecCEAAAAAYB5gAA////+AAABZkBVAAnAPoDOgAAACcB5wGdAAAABgHnAAD////4/zQEJQGnACcA+QF9AAAABgIFAAD////4/zQD3AGnACcA+gF9AAAABgIFAAD//wBE/vsFDgFUACcA+gKvAAAABgI8AAD//wBE/vsFVwEEACcA+QKvAAAABgI8AAD//wBE/k4FDgFUACcA+gKvAAAABgJGAAD//wBE/k4FVwEEACcA+QKvAAAABgJGAAD////4/wMCXwIAAiYA+gAAACcFOQCM//QBBgU7d/0AErEBA7j/9LA1K7EEA7j//bA1KwAA//8ARP7iBPkCAAAnAQYCmgAAAAYAcgAA//8ARP7iBUICAAAnAQUCmgAAAAYAcgAA////+P9IBUICAAAnAQUCmgAAAAYAcwAA////+P9IBPkCAAAnAQYCmgAAAAYAcwAA//8ARP5OB/ECAAAnAQUFSQAAACcAcwKvAAAABgJGAAD//wBE/uIE+QIAACcBBgKaAAAABgCKAAD//wBE/uIFQgIAACcBBQKaAAAABgCKAAD////4AAAFQgIAACcBBQKaAAAABgCLAAD////4AAAE+QIAACcBBgKaAAAABgCLAAD//wBE/s8HUgIAACcBBQSqAAAAJwCLAhAAAAAGAeYAAP////gAAAaWAgAAJwEGBDcAAAAnAIsBnQAAAAYB5wAA//8ARP5OB/ECAAAnAQUFSQAAACcAiwKvAAAABgJGAAD//wBE/uIE+QIpACcBBgKaAAAABgCiAAD//wBE/uIFQgIpACcBBQKaAAAABgCiAAD////4AAAFQgIuACcBBQKaAAAABgCjAAD////4AAAE+QIuACcBBgKaAAAABgCjAAD////s/zQD8wIAACcBBgGUAAAABgDUAAD////s/zQEPAIAACcBBQGUAAAABgDUAAD//wBE/s8EbwIAACcBBgIQAAAABgHmAAD//wBE/s8EuAIAACcBBQIQAAAABgHmAAD////4AAAERQIAACcBBQGdAAAABgHnAAD////4AAAD/AIAACcBBgGdAAAABgHnAAD//wBE/uIG3wIpACcBBQQ3AAAAJwHnApoAAAAGAKIAAP////gAAAaWAi4AJwEGBDcAAAAnAecCmgAAAAYAowAA//8ARP7PBlUCAAAnAQUDrQAAACcB5wIQAAAABgHmAAD////4AAAFmQIAACcBBgM6AAAAJwHnAZ0AAAAGAecAAP////j/NAQlAgAAJwEFAX0AAAAGAgUAAP////j/NAPcAgAAJwEGAX0AAAAGAgUAAP//AET++wUOAgAAJwEGAq8AAAAGAjwAAP//AET++wVXAgAAJwEFAq8AAAAGAjwAAP//AET+TgUOAgAAJwEGAq8AAAAGAkYAAP//AET+TgVXAgAAJwEFAq8AAAAGAkYAAP//AET+4gVoAWcAJwESApoAAAAGAIoAAP////gAAAVoAWUAJwESApoAAAAGAIsAAP//AET+4ghPAWcAJwERBTQAAAAnAIsCmgAAAAYAigAA////+AAACAIBZQAnARIFNAAAACcAiwKaAAAABgCLAAD//wBE/k4IZAFlACcBEQVJAAAAJwCLAq8AAAAGAkYAAP////gAAAVoAi4AJwESApoAAAAGAKMAAP///+z/NARiAWUAJwESAZQAAAAGANQAAP///+z/NASvAWUAJwERAZQAAAAGANQAAP//AB//NAXhAp8AJwHAAh4AAAAnARIDEwAAAAYCggAA//8ARP7PBN4BZQAnARICEAAAAAYB5gAA////+AAABGsBZQAnARIBnQAAAAYB5wAA//8ARP7PBsgBZQAnAREDrQAAACcB5wIQAAAABgHmAAD////4AAAGCAFlACcBEgM6AAAAJwHnAZ0AAAAGAecAAP//AET++wV9AWUAJwESAq8AAAAGAjwAAP//AET++wXKAWUAJwERAq8AAAAGAjwAAP//AET+TgV9AWUAJwESAq8AAAAGAkYAAP//AET+TgXKAWUAJwERAq8AAAAGAkYAAP//AET+4gVoAkwAJwEeApoAAAAGAHIAAP////j/SAVoAkwAJwEeApoAAAAGAHMAAP//AET+4gVoAkwAJwEeApoAAAAGAIoAAP////gAAAVoAkwAJwEeApoAAAAGAIsAAP//AET++whkAkwAJwEdBUkAAAAnAIsCrwAAAAYCPAAA//8ARP5OCGQCTAAnAR0FSQAAACcAiwKvAAAABgJGAAD//wBE/uIFaAJMACcBHgKaAAAABgCiAAD////4AAAFaAJMACcBHgKaAAAABgCjAAD//wBE/s8HxQJMACcBHQSqAAAAJwCjAhAAAAAGAeYAAP////gAAAcFAkwAJwEeBDcAAAAnAKMBnQAAAAYB5wAA////7P80BGICTAAnAR4BlAAAAAYA1AAA////7P80BK8CTAAnAR0BlAAAAAYA1AAA//8ARP7PBN4CTAAnAR4CEAAAAAYB5gAA////+AAABGsCTAAnAR4BnQAAAAYB5wAA//8ARP77BX0CTAAnAR4CrwAAAAYCPAAA//8ARP77BcoCTAAnAR0CrwAAAAYCPAAA//8ARP5OBX0CTAAnAR4CrwAAAAYCRgAA//8ARP5OBcoCTAAnAR0CrwAAAAYCRgAA//8ARP7iBPsCnwAnASYCmgAAAAYAigAA////+AAABPsCnwAnASYCmgAAAAYAiwAA//8ARP7PBHECnwAnASYCEAAAAAYB5gAA////+AAABCMCnwAnASUBnQAAAAYB5wAA////+AAAA/4CnwAnASYBnQAAAAYB5wAA//8ARP7iBr0CnwAnASUENwAAACcB5wKaAAAABgCKAAD////4AAAGmAKfACcBJgQ3AAAAJwHnApoAAAAGAIsAAP////gAAAWbAp8AJwEmAzoAAAAnAecBnQAAAAYB5wAA//8ARP5OBtICnwAnASUETAAAACcB5wKvAAAABgJGAAD//wBE/vsFEAKfACcBJgKvAAAABgI8AAD//wBE/vsFNQKfACcBJQKvAAAABgI8AAD//wBE/k4FEAKfACcBJgKvAAAABgJGAAD//wBE/k4FNQKfACcBJQKvAAAABgJGAAD////4AAAChgKfAiYBJQAAAQcFMwDOAHYACLECArB2sDUrAAD//wBE/s8EcQKfACcBLgIQAAAABgHmAAD////4AAAEIwKfACcBLQGdAAAABgHnAAD////4AAAD/gKfACcBLgGdAAAABgHnAAD//wBE/uIEeQF2ACcBNgKaAAAABgByAAD////4/0gEeQF2ACcBNgKaAAAABgBzAAD//wBE/s8GWQF2ACcBNQSqAAAAJwBzAhAAAAAGAeYAAP////j/SAYWAXYAJwE2BDcAAAAnAHMBnQAAAAYB5wAA//8ARP7PA+8BdgAnATYCEAAAAAYB5gAA////+AAAA3wBdgAnATYBnQAAAAYB5wAA//8ARP7PBVwBdgAnATUDrQAAACcB5wIQAAAABgHmAAD////4AAAFGQF2ACcBNgM6AAAAJwHnAZ0AAAAGAecAAP//AET++wX7AXYAJwE1BEwAAAAnAecCrwAAAAYCPAAA//8ARP5OBfsBdgAnATUETAAAACcB5wKvAAAABgJGAAD//wBE/vsEjgF2ACcBNgKvAAAABgI8AAD//wBE/vsEXgF2ACcBNQKvAAAABgI8AAD//wBE/k4EjgF2ACcBNgKvAAAABgJGAAD//wBE/k4EXgF2ACcBNQKvAAAABgJGAAD//wBE/uIEeQJDACcBPgKaAAAABgByAAD////4/0gEeQJDACcBPgKaAAAABgBzAAD//wBE/s8D7wJDACcBPgIQAAAABgHmAAD////4AAADfAJDACcBPgGdAAAABgHnAAD//wBE/s8FXAJDACcBPQOtAAAAJwHnAhAAAAAGAeYAAP//AET++wX7AkMAJwE9BEwAAAAnAecCrwAAAAYCPAAA//8ARP5OBfsCQwAnAT0ETAAAACcB5wKvAAAABgJGAAD//wBE/vsEjgJDACcBPgKvAAAABgI8AAD//wBE/vsEXgJDACcBPQKvAAAABgI8AAD//wBE/k4EjgJDACcBPgKvAAAABgJGAAD//wBE/k4EXgJDACcBPQKvAAAABgJGAAD//wBE/uIECwKVACcBRgKaAAAABgByAAD////4/0gECwKVACcBRgKaAAAABgBzAAD//wBE/uIECwKVACcBRgKaAAAABgCKAAD////4AAAECwKVACcBRgKaAAAABgCLAAD//wBE/uIECwKVACcBRgKaAAAABgCiAAD////4AAAECwKVACcBRgKaAAAABgCjAAD//wBE/s8GPgI7ACcBRQSqAAAAJwCjAhAAAAAGAeYAAP////gAAAWoApUAJwFGBDcAAAAnAKMBnQAAAAYB5wAA//8ARP7PA4EClQAnAUYCEAAAAAYB5gAA////+AAAAw4ClQAnAUYBnQAAAAYB5wAA//8ARP5OBeACOwAnAUUETAAAACcB5wKvAAAABgJGAAD//wBE/vsEIAKVACcBRgKvAAAABgI8AAD//wBE/vsEQwI7ACcBRQKvAAAABgI8AAD//wBE/k4EIAKVACcBRgKvAAAABgJGAAD//wBE/k4EQwI7ACcBRQKvAAAABgJGAAD//wBE/uIECwKIACcBagKaAAAABgCKAAD////4AAAECwKIACcBagKaAAAABgCLAAD//wBE/s8DgQKIACcBagIQAAAABgHmAAD////4AAADDgKIACcBagGdAAAABgHnAAD//wBE/uIFywIuACcBaQQ3AAAAJwHnApoAAAAGAIoAAP////gAAAWoAogAJwFqBDcAAAAnAecCmgAAAAYAiwAA//8ARP7PBUECLgAnAWkDrQAAACcB5wIQAAAABgHmAAD//wBE/k4F4AIuACcBaQRMAAAAJwHnAq8AAAAGAkYAAP//AET++wQgAogAJwFqAq8AAAAGAjwAAP//AET++wRDAi4AJwFpAq8AAAAGAjwAAP//AET+TgQgAogAJwFqAq8AAAAGAkYAAP//AET+TgRDAi4AJwFpAq8AAAAGAkYAAP//AEwAAAKKAp8AJwF2AP0AAAAGAAQAAP//AEwAAALZAp8AJwF1AP0AAAAGAAQAAP//AET+4gQnAo4AJwF2ApoAAAAGAHIAAP////j/SAQnAo4AJwF2ApoAAAAGAHMAAP//AET+4gQnAo4AJwF2ApoAAAAGAIoAAP////gAAAQnAo4AJwF2ApoAAAAGAIsAAP//AET+4gQnAo4AJwF2ApoAAAAGAKIAAP////gAAAQnAo4AJwF2ApoAAAAGAKMAAP//AET++gPcAp8AJwF2Ak8AAAAGAb8AAP//AET++gQrAp8AJwF1Ak8AAAAGAb8AAP////gAAALRAp8AJwF1APUAAAAGAcAAAP////gAAAKCAp8AJwF2APUAAAAGAcAAAP//AET+zwOdAo4AJwF2AhAAAAAGAeYAAP//AET+zwPsAo4AJwF1AhAAAAAGAeYAAP////gAAAN5Ao4AJwF1AZ0AAAAGAecAAP////gAAAMqAo4AJwF2AZ0AAAAGAecAAP//AET+zwWJAo4AJwF1A60AAAAnAecCEAAAAAYB5gAA////+AAABMcCjgAnAXYDOgAAACcB5wGdAAAABgHnAAD//wBE/k4GKAKOACcBdQRMAAAAJwHnAq8AAAAGAkYAAP//AET++wQ8Ao4AJwF2Aq8AAAAGAjwAAP//AET++wSLAo4AJwF1Aq8AAAAGAjwAAP//AET+TgQ8Ao4AJwF2Aq8AAAAGAkYAAP//AET+TgSLAo4AJwF1Aq8AAAAGAkYAAP//AET+4gMzAp8AJwHDApoAAAAGAHIAAP////j/SAMzAp8AJwHDApoAAAAGAHMAAP//AET+4gY6Ap8AJwHABTQAAAAnAHMCmgAAAAYAcgAA////+P9IBc0CnwAnAcMFNAAAACcAcwKaAAAABgBzAAD//wBE/s8FsAKfACcBwASqAAAAJwBzAhAAAAAGAeYAAP////j/SATQAp8AJwHDBDcAAAAnAHMBnQAAAAYB5wAA//8ARP5OBk8CnwAnAcAFSQAAACcAcwKvAAAABgJGAAD//wBE/uIDMwKfACcBwwKaAAAABgCKAAD////4AAADMwKfACcBwwKaAAAABgCLAAD//wBE/s8FsAKfACcBwASqAAAAJwCLAhAAAAAGAeYAAP////gAAATQAp8AJwHDBDcAAAAnAIsBnQAAAAYB5wAA//8ARP77Bk8CnwAnAcAFSQAAACcAiwKvAAAABgI8AAD//wBE/k4GTwKfACcBwAVJAAAAJwCLAq8AAAAGAkYAAP//AET+4gMzAp8AJwHDApoAAAAGAKIAAP////gAAAMzAp8AJwHDApoAAAAGAKMAAP//AET+zwWwAp8AJwHABKoAAAAnAKMCEAAAAAYB5gAA////+AAABNACnwAnAcMENwAAACcAowGdAAAABgHnAAAAAgBEAAADZAKfAEAASQBFQEIoJB0ZBAUBBD4FAgABAkxHRDEuIyAYBwRKBgEEAQSFAgEBAQBhAwUCAAAPAE5BQQEAQUlBST07JyUcGgBAAUAHBxYrISImJycHLgInLgI1NDY3PgI3JzY2NxMWMzI3JiYnNjY3ExYzMjcmJicmJic2NjceBBUUBwYGIyInBgYnJiYnBgYHFhYBzDxKBwYiJCkaDxIrIBENDjpIIQUPJhcKLD42NhATBQ4hFQsvOzszAwYEBxQLDyITBwkFAwIjCj0ySCkmO78HDgY4WBcnYS4pJEADBggFBxcbDQsuGRwyKQ4qDhwO/pcbGoqxJQ4cDv5pGxskSiVZtl4QGw1yom9LMxchQxIRJBUPjClRKBM3HyIW//8ARP7PAqkCnwAnAcMCEAAAAAYB5gAA//8ARP7PAxYCnwAnAcACEAAAAAYB5gAA////+AAAAqMCnwAnAcABnQAAAAYB5wAA////+AAAAjYCnwAnAcMBnQAAAAYB5wAA//8ARP7iBT0CnwAnAcAENwAAACcB5wKaAAAABgCKAAD////4AAAE0AKfACcBwwQ3AAAAJwHnApoAAAAGAIsAAP//AET+TgVSAp8AJwHABEwAAAAnAecCrwAAAAYCRgAA////+P80AhYCnwAnAcMBfQAAAAYCBQAA//8ARP77A0gCnwAnAcMCrwAAAAYCPAAA//8ARP77A7UCnwAnAcACrwAAAAYCPAAA//8ARP5OA0gCnwAnAcMCrwAAAAYCRgAA//8ARP5OA7UCnwAnAcACrwAAAAYCRgAA//8AIgAAAnMDfQImAukAAAAnBawBOwGbAQcFgwDBAEAAEbEBAbgBm7A1K7ECAbBAsDUrAP///7kAAAJzA30CJgLpAAAAJwWsATsBmwEGBguQ0QASsQEBuAGbsDUrsQIBuP/RsDUrAAD///+5AAACcwN9AiYC6QAAACcFrAE7AZsBBgYMo9IAErEBAbgBm7A1K7ECAbj/0rA1KwAA//8AIwAAAdIDdQImAugAAAEHBS0ArgGoAAmxAgG4AaiwNSsA//8AIgAAAnMDYQImAukAAAAnBeYA/gGUAQcFgwDBAEAAEbEBAbgBlLA1K7ECAbBAsDUrAP///7kAAAJzA2ECJgLpAAAAJwXmAP4BlAEGBguQ0QASsQEBuAGUsDUrsQIBuP/RsDUrAAD///+5AAACcwNhAiYC6QAAACcF5gD+AZQBBgYMo9IAErEBAbgBlLA1K7ECAbj/0rA1KwAA//8AIgAAAnMDjwImAukAAAAnBTkA5wGDAQcFgwDBAEAAEbEBA7gBg7A1K7EEAbBAsDUrAP///7kAAAJzA48CJgLpAAAAJwU5AOcBgwEGBguQ0QASsQEDuAGDsDUrsQQBuP/RsDUrAAD///+5AAACcwOPAiYC6QAAACcFOQDnAYMBBgYMo9IAErEBA7gBg7A1K7EEAbj/0rA1KwAA//8AIv8LAnMC6gImAukAAAAnBegA3AARAQcFgwDBAEAAELEBA7ARsDUrsQQBsECwNSsAAP///7n/CwJzAqgCJgLpAAAAJwXoANwAEQEGBguQ0QARsQEDsBGwNSuxBAG4/9GwNSsAAAD///+5/wsCcwKpAiYC6QAAACcF6ADcABEBBgYMo9IAEbEBA7ARsDUrsQQBuP/SsDUrAAAA//8ATAAAAqsCnwAnAecA/QAAAAYABAAA//8ARP7iBDMBZwAnAegCmgAAAAYAcgAA////+P9IBDMBVAAnAegCmgAAAAYAcwAA////+P9IBs0BVAAnAegFNAAAACcAcwKaAAAABgCLAAD////4/0gGzQIuACcB6AU0AAAAJwBzApoAAAAGAKMAAP////j/SAXQAVQAJwHoBDcAAAAnAHMBnQAAAAYB5wAA//8ARP5OBvcBVAAnAecFSQAAACcAcwKvAAAABgJGAAD//wBE/uIEMwFnACcB6AKaAAAABgCKAAD////4AAAEMwFUACcB6AKaAAAABgCLAAD////4/0gGzQFUACcB6AU0AAAAJwCLApoAAAAGAHMAAP////gAAAXQAVQAJwHoBDcAAAAnAIsBnQAAAAYB5wAA//8ARP5OBvcBVAAnAecFSQAAACcAiwKvAAAABgJGAAD//wBE/uIEMwIpACcB6AKaAAAABgCiAAD////4AAAEMwIuACcB6AKaAAAABgCjAAD////4/0gGzQIuACcB6AU0AAAAJwCjApoAAAAGAHMAAP////gAAAXQAi4AJwHoBDcAAAAnAKMBnQAAAAYB5wAA//8ARP5OBvcCLgAnAecFSQAAACcAowKvAAAABgJGAAD//wBE/s8DqQFUACcB6AIQAAAABgHmAAD//wBE/s8DvgFUACcB5wIQAAAABgHmAAD////4AAADNgFUACcB6AGdAAAABgHnAAD//wBE/k4F+gFUACcB5wRMAAAAJwHnAq8AAAAGAkYAAP//AET++wRIAVQAJwHoAq8AAAAGAjwAAP//AET+TgRIAVQAJwHoAq8AAAAGAkYAAP//AET+4gN7AkQAJwHwApoAAAAGAHIAAP////j/SAN7AkQAJwHwApoAAAAGAHMAAP//AET+4gZpAcwAJwHvBTQAAAAnAHMCmgAAAAYAigAA////+P9IBhUCRAAnAfAFNAAAACcAcwKaAAAABgCLAAD//wBE/s8F3wHMACcB7wSqAAAAJwBzAhAAAAAGAeYAAP////j/SAUYAkQAJwHwBDcAAAAnAHMBnQAAAAYB5wAA//8ARP77Bn4BzAAnAe8FSQAAACcAcwKvAAAABgI8AAD//wBE/k4GfgHMACcB7wVJAAAAJwBzAq8AAAAGAkYAAP//AET+4gN7AkQAJwHwApoAAAAGAIoAAP////gAAAN7AkQAJwHwApoAAAAGAIsAAP////gAAAUYAkQAJwHwBDcAAAAnAIsBnQAAAAYB5wAA//8ARP77Bn4BzAAnAe8FSQAAACcAiwKvAAAABgI8AAD//wBE/k4GfgHMACcB7wVJAAAAJwCLAq8AAAAGAkYAAP//AET+4gN7AkQAJwHwApoAAAAGAKIAAP////gAAAN7AkQAJwHwApoAAAAGAKMAAP///+z/NALJAcwAJwHvAZQAAAAGANQAAP///+z/NALJAhoAJwHvAZQAAAAGANYAAP//AET+zwLxAkQAJwHwAhAAAAAGAeYAAP//AET+zwNFAcwAJwHvAhAAAAAGAeYAAP////gAAALSAcwAJwHvAZ0AAAAGAecAAP////gAAAJ+AkQAJwHwAZ0AAAAGAecAAP//AET++wWBAcwAJwHvBEwAAAAnAecCrwAAAAYCPAAA//8ARP5OBYEBzAAnAe8ETAAAACcB5wKvAAAABgJGAAD//wBE/voDfgHMACcB7wJJAAAABgHuAAD////4/zQCsgHMACcB7wF9AAAABgIFAAD////4/zQCXgJEACcB8AF9AAAABgIFAAD//wBE/vsDkAJEACcB8AKvAAAABgI8AAD//wBE/vsD5AHMACcB7wKvAAAABgI8AAD//wBE/k4DkAJEACcB8AKvAAAABgJGAAD//wBE/k4D5AHMACcB7wKvAAAABgJGAAD//wBE/uIEYwGxACcCBgKaAAAABgByAAD////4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BAI4AZgAAgAxACACTwABAB4AMQJTAkMB0wHQAc0BmwGIAAcAHwAeAa8BdgBDAEAALgAFAB0AHwIiAcgBuAADACIAHQHCAAEAJAAiAh0AAQAtACQCHAABACwALQAaAEwA/QABABUAAQBLAQMA3QAQAAUABAAFACcASgHWACgAAgAsAEkbS7AWUFhBtQAmAAEAAQACAQAA2gACAAMAAQHnAeYBFADMAMoAugAGABUAAAHxAAEAKgAVAL0AAQAUACoB+gH0AR4AAwAoABQCAAEiAR8BFwEKAPsA1wDSAMYAwACoAAsADwAoATQAqQChAIwAiAAFAAsADwHvAdkBNgDsAJwAZwBcAAcAGAALAUkAZAACABkAGAIEAVABSgADAAkAEQB4AAEADAAJAgcBVgCBAHsAUgAFACsADAFTAT4BOQBLAAQAFwArAWsAYAACAAcAFwFlAAEABgAHAjsCEAGkAAMABAAFAj4CEwINAAMAIAAEAjgBmAACADEAIAJPAAEAHgAxAlMCQwHTAdABzQGbAYgABwAfAB4BrwF2AEMAQAAuAAUAHQAfAiIByAG4AAMAIgAdAcIAAQAkACICHQABAC0AJAIcAAEALAAtABoATAD9AAEAFQABAEsBAwDdABUAEAAFAAQABgACAEoB1gAoAAIALABJG0uwGFBYQbUAJgABAAEAAgEAANoAAgADAAEB5wHmARQAzADKALoABgAVAAAB8QABACoAFQC9AAEAFAAqAfoB9AEeAAMAKAAUAgABIgEfARcBCgD7ANcA0gDGAMAAqAALAA8AKAE0AKkAoQCMAIgABQALAA8B7wHZATYA7ACcAGcAXAAHABgACwFJAGQAAgAZABgCBAFQAUoAAwAJABEAeAABAAwACQIHAVYAgQB7AFIABQArAAwBUwE+ATkASwAEAAoAKwFrAGAAAgAHAAoBZQABAAYABwI7AhABpAADAAQABQI+AhMCDQADACAABAI4AZgAAgAxACACTwABAB4AMQJTAkMB0wHQAc0BmwGIAAcAHwAeAa8BdgBDAEAALgAFAB0AHwIiAcgBuAADACIAHQHCAAEAJAAiAh0AAQAtACQCHAABACwALQAaAEwA/QABABUAAQBLAQMA3QAVABAABQAEAAYAAgBKAdYAKAACACwASRtLsBtQWEG4ACYAAQABAAIBAADaAAIAAwABAecB5gEUAMwAygC6AAYAFQAAAfEAAQAqABUAvQABABQAKgH6AfQBHgADACgAFAIAASIBHwEXAQoA+wDXANIAxgDAAKgACwAPACgBNACpAKEAjACIAAUACwAPAe8B2QE2AOwAnABnAFwABwAYAAsBSQBkAAIAGQAYAgQBUAFKAAMACQARAHgAAQAMAAkCBwFWAIEAewBSAAUAKwAMAVMBPgE5AEsABAAKACsBawBgAAIABwAKAWUAAQAGAAcCEAGkAAIALwAFAjsAAQAEAC8CPgITAg0AAwAgAAQCOAGYAAIAMQAgAk8AAQAeADECUwJDAdMB0AHNAZsBiAAHAB8AHgGvAXYAQwBAAC4ABQAdAB8CIgHIAbgAAwAiAB0BwgABACQAIgIdAAEALQAkAhwAAQAsAC0AGwBMAP0AAQAVAAEASwEDAN0AFQAQAAUABAAGAAIASgHWACgAAgAsAEkbS7AeUFhBuwAVAAEAAgAnACYAAQABAAIBAADaAAIAAwABAecB5gEUAMwAygC6AAYAFQAAAfEAAQAqABUAvQABABQAKgH6AfQBHgADACgAFAIAASIBHwEXAQoA+wDXANIAxgDAAKgACwAPACgBNACpAKEAjACIAAUACwAPAe8B2QE2AOwAnABnAFwABwAYAAsBSQBkAAIAGQAYAgQBUAFKAAMACQARAHgAAQAMAAkCBwFWAIEAewBSAAUAKwAMAVMBPgE5AEsABAAKACsBawBgAAIABwAKAWUAAQAGAAcCEAGkAAIALwAFAjsAAQAEAC8CPgITAg0AAwAgAAQCOAGYAAIAMQAgAk8AAQAeADECUwJDAdMB0AHNAZsBiAAHAB8AHgGvAXYAQwBAAC4ABQAdAB8CIgHIAbgAAwAiAB0BwgABACQAIgIdAAEALQAkAhwAAQAsAC0AHABMAP0AAQAVAAEASwEDAN0AEAAFAAQABQAnAEoB1gAoAAIALABJG0uwLlBYQbsAFQABAAIAJwAmAAEAAQACAQAA2gACAAMAAQHnAeYBFADMAMoAugAGABUAAAHxAAEAKgAVAL0AAQAUACoB+gH0AR4AAwAoABQCAAEiAR8BFwEKAPsA1wDSAMYAwACoAAsADwAoATQAqQChAIwAiAAFAAsADwHvAdkBNgDsAJwAZwBcAAcAGAALAUkAZAACABkAGAIEAVABSgADAAkAEQB4AAEADAAJAgcBVgCBAHsAUgAFACsADAFTAT4BOQBLAAQACgArAWsAYAACAAcACgFlAAEABgAHAhABpAACAC8ABQI7AAEABAAvAj4CEwINAAMAIAAEAjgBmAACADEAIAJPAAEAHgAxAlMCQwHTAdABzQGbAYgABwAfAB4BrwF2AEMAQAAuAAUAHQAfAiIByAG4AAMAIgAdAcIAAQAuACICHQABAC0AJAIcAAEALAAtABwATAD9AAEAFQABAEsBAwDdABAABQAEAAUAJwBKAdYAKAACACwASRtBwgAVAAEAAgAnACYAAQABAAIBAADaAAIAAwABAecB5gEUAMwAygC6AAYAFQAAAfEAAQAqABUAvQABABQAKgH6AfQBHgADACgAFAIAASIBHwEKAPsA1wDSAMYAwACoAAoAEgAoATQAqQChAIwAiAAFAAsADwHvATYAnAADAA0ACwDsAGcAXAADABgADQFJAGQAAgAZABgCBAFQAUoAAwAJABEAeAABAAwACQIHAVYAgQB7AFIABQArAAwBUwE+ATkASwAEAAoAKwFrAGAAAgAHAAoBZQABAAYABwIQAaQAAgAvAAUCOwABAAQALwI+AhMCDQADACAABAI4AZgAAgAxACACTwABAB4AMQJTAkMB0wHQAc0BmwGIAAcAHwAeAa8BdgBDAEAALgAFAB0AMAIiAcgBuAADACIAHQHCAAEALgAiAh0AAQAtACQCHAABACwALQAdAEwA/QABABUBFwABABIB2QABAA0AAwBLAQMA3QAQAAUABAAFACcASgHWACgAAgAsAElZWVlZWVlZS7ARUFhArAAnASeFABQqKCoUKIA0ASgPKigPfgAJEQwRCQyAACAEMQQgMYAAHjEfMR4fgAIBAQMzAgAVAQBpNSkTEhAFDxYODQMLGA8LaQAYABkRGBlpABEADCsRDGo2ASsHBitZGxoCBgUHBloXCggDBxwBBQQHBWovAQQAMR4EMWkALTcBLC0sZQAqKhVhABUVDk0hAR8fImEjASIiD005MjgwBB0dJGEuJiUDJCQPJE4bS7ASUFhArAAnASeFABQqKCoUKIA0ASgPKigPfgAJEQwRCQyAACAEMQQgMYAAHjEfMR4fgAIBAQMzAgAVAQBpNSkTEhAFDxYODQMLGA8LaQAYABkRGBlpABEADCsRDGo2ASsHBitZGxoCBgUHBloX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AGEAYgBpAGMAIABSAGUAZwB1AGwAYQByAFYAZQByAHMAaQBvAG4AIAAyAC4AMAAxADIAOwAgAHQAdABmAGEAdQB0AG8AaABpAG4AdAAgACgAdgAxAC4AOAApACAALQBsACAAOAAgAC0AcgAgADUAMAAgAC0ARwAgADIAMAAwACAALQB4ACAAMQA0ACAALQBEACAAYQByAGEAYgAgAC0AZgAgAG4AbwBuAGUAIAAtAGEAIABxAHMAcQAgAC0AWAAgACIAIgBOAG8AdABvAE4AYQBzAGsAaABBAHIAYQBiAGkAYwAtAFIAZQBnAHUAbABhAHIATgBvAHQAbwAgAGkAcwAgAGEAIAB0AHIAYQBkAGUAbQBhAHIAawAgAG8AZgAgAEcAbwBvAGcAbABlACAATABMAEMALgBNAG8AbgBvAHQAeQBwAGUAIABJAG0AYQBnAGkAbgBnACAASQBuAGMALgBNAG8AbgBvAHQAeQBwAGUAIABEAGUAcwBpAGcAbgAgAFQAZQBhAG0ALAAgAEQAYQB2AGkAZAAgAFcAaQBsAGwAaQBhAG0AcwAsACAATQBvAGgAYQBtAGEAZAAgAEQAYQBrAGEAawAgAGEAbgBkACAATgBpAHoAYQByACAAUQBhAG4AZABhAGgATQBvAG4AbwB0AHkAcABlACAARABlAHMAaQBnAG4AIABUAGUAYQBtACwAIABEAGEAdgBpAGQAIABXAGkAbABsAGkAYQBtAHMALAAgAE0AbwBoAGEAbQBhAGQAIABEAGEAawBhAGsAIABhAG4AZAAgAE4AaQB6AGEAcgAgAFEAYQBuAGQAYQBoAGgAdAB0AHAAOgAvAC8AdwB3AHcALgBnAG8AbwBnAGwAZQAuAGMAbwBtAC8AZwBlAHQALwBuAG8AdABvAC8AaAB0AHQAcAA6AC8ALwB3AHcAdwAuAG0AbwBuAG8AdAB5AHAAZQAuAGMAbwBtAC8AcwB0AHUAZABpAG8AVABoAGkAcwAgAEYAbwBuAHQAIABTAG8AZgB0AHcAYQByAGUAIABpAHMAIABsAGkAYwBlAG4AcwBlAGQAIAB1AG4AZABlAHIAIAB0AGgAZQAgAFMASQBMACAATwBwAGUAbgAgAEYAbwBuAHQAIABMAGkAYwBlAG4AcwBlACwAIABWAGUAcgBzAGkAbwBuACAAMQAuADEALgAgAFQAaABpAHMAIABsAGkAYwBlAG4AcwBlACAAaQBzACAAYQB2AGEAaQBsAGEAYgBsAGUAIAB3AGkAdABoACAAYQAgAEYAQQBRACAAYQB0ADoAIABoAHQAdABwADoALwAvAHMAYwByAGkAcAB0AHMALgBzAGkAbAAuAG8AcgBnAC8ATwBGAEwAaAB0AHQAcAA6AC8ALwBzAGMAcgBpAHAAdABzAC4AcwBpAGwALgBvAHIAZwAvAE8ARgBMAAAAAgAAAAAAAP+1ADIAAAAAAAAAAAAAAAAAAAAAAAAAAAZOAAABAgEDAQQBBQEGAQcBCAEJAQoBCwEMAQ0BDgEPARABEQESARMBFAEVARYBFwEYARkBGgEbARwBHQEeAR8BIAEhASIBIwEkASUBJgEnASgBKQEqASsBLAEtAS4BLwEwATEBMgEzATQBNQE2ATcBOAE5AToBOwE8AT0BPgE/AUABQQFCAUMBRAFFAUYBRwFIAUkBSgFLAUwBTQFOAU8BUAFRAVIBUwFUAVUBVgFXAVgBWQFaAVsBXAFdAV4BXwFgAWEBYgFjAWQBZQFmAWcBaAFpAWoBawFsAW0BbgFvAXABcQFyAXMBdAF1AXYBdwF4AXkBegF7AXwBfQF+AX8BgAGBAYIBgwGEAYUBhgGHAYgBiQGKAYsBjAGNAY4BjwGQAZEBkgGTAZQBlQGWAZcBmAGZAZoBmwGcAZ0BngGfAaABoQGiAaMBpAGlAaYBpwGoAakBqgGrAawBrQGuAa8BsAGxAbIBswG0AbUBtgG3AbgBuQG6AbsBvAG9Ab4BvwHAAcEBwgHDAcQBxQHGAccByAHJAcoBywHMAc0BzgHPAdAB0QHSAdMB1AHVAdYB1wHYAdkB2gHbAdwB3QHeAd8B4AHhAeIB4wHkAeUB5gHnAegB6QHqAesB7AHtAe4B7wHwAfEB8gHzAfQB9QH2AfcB+AH5AfoB+wH8Af0B/gH/AgACAQICAgMCBAIFAgYCBwIIAgkCCgILAgwCDQIOAg8CEAIRAhICEwIUAhUCFgIXAhgCGQIaAhsCHAIdAh4CHwIgAiECIgIjAiQCJQImAicCKAIpAioCKwIsAi0CLgIvAjACMQIyAjMCNAI1AjYCNwI4AjkCOgI7AjwCPQI+Aj8CQAJBAkICQwJEAkUCRgJHAkgCSQJKAksCTAJNAk4CTwJQAlECUgJTAlQCVQJWAlcCWAJZAloCWwJcAl0CXgJfAmACYQJiAmMCZAJlAmYCZwJoAmkCagJrAmwCbQJuAm8CcAJxAnICcwJ0AnUCdgJ3AngCeQJ6AnsCfAJ9An4CfwKAAoECggKDAoQChQKGAocCiAKJAooCiwKMAo0CjgKPApACkQKSApMClAKVApYClwKYApkCmgKbApwCnQKeAp8CoAKhAqICowKkAqUCpgKnAqgCqQKqAqsCrAKtAq4CrwKwArECsgKzArQCtQK2ArcCuAK5AroCuwK8Ar0CvgK/AsACwQLCAsMCxALFAsYCxwLIAskCygLLAswCzQLOAs8C0ALRAtIC0wLUAtUC1gLXAtgC2QLaAtsC3ALdAt4C3wLgAuEC4gLjAuQC5QLmAucC6ALpAuoC6wLsAu0C7gLvAvAC8QLyAvMC9AL1AvYC9wL4AvkC+gL7AvwC/QL+Av8DAAMBAwIDAwMEAwUDBgMHAwgDCQMKAwsDDAMNAw4DDwMQAxEDEgMTAxQDFQMWAxcDGAMZAxoDGwMcAx0DHgMfAyADIQMiAyMDJAMlAyYDJwMoAykDKgMrAywDLQMuAy8DMAMxAzIDMwM0AzUDNgM3AzgDOQM6AzsDPAM9Az4DPwNAA0EDQgNDA0QDRQNGA0cDSANJA0oDSwNMA00DTgNPA1ADUQNSA1MDVANVA1YDVwNYA1kDWgNbA1wDXQNeA18DYANhA2IDYwNkA2UDZgNnA2gDaQNqA2sDbANtA24DbwNwA3EDcgNzA3QDdQN2A3cDeAN5A3oDewN8A30DfgN/A4ADgQOCA4MDhAOFA4YDhwOIA4kDigOLA4wDjQOOA48DkAORA5IDkwOUA5UDlgOXA5gDmQOaA5sDnAOdA54DnwOgA6EDogOjA6QDpQOmA6cDqAOpA6oDqwOsA60DrgOvA7ADsQOyA7MDtAO1A7YDtwO4A7kDugO7A7wDvQO+A78DwAPBA8IDwwPEA8UDxgPHA8gDyQPKA8sDzAPNA84DzwPQA9ED0gPTA9QD1QPWA9cD2APZA9oD2wPcA90D3gPfA+AD4QPiA+MD5APlA+YD5wPoA+kD6gPrA+wD7QPuA+8D8APxA/ID8wP0A/UD9gP3A/gD+QP6A/sD/AP9A/4D/wQABAEEAgQDBAQEBQQGBAcECAQJBAoECwQMBA0EDgQPBBAEEQQSBBMEFAQVBBYEFwQYBBkEGgQbBBwEHQQeBB8EIAQhBCIEIwQkBCUEJgQnBCgEKQQqBCsELAQtBC4ELwQwBDEEMgQzBDQENQQ2BDcEOAQ5BDoEOwQ8BD0EPgQ/BEAEQQRCBEMERARFBEYERwRIBEkESgRLBEwETQROBE8EUARRBFIEUwRUBFUEVgRXBFgEWQRaBFsEXARdBF4EXwRgBGEEYgRjBGQEZQRmBGcEaARpBGoEawRsBG0EbgRvBHAEcQRyBHMEdAR1BHYEdwR4BHkEegR7BHwEfQR+BH8EgASBBIIEgwSEBIUEhgSHBIgEiQSKBIsEjASNBI4EjwSQBJEEkgSTBJQElQSWBJcEmASZBJoEmwScBJ0EngSfBKAEoQSiBKMEpASlBKYEpwSoBKkEqgSrBKwErQSuBK8EsASxBLIEswS0BLUEtgS3BLgEuQS6BLsEvAS9BL4EvwTABMEEwgTDBMQExQTGBMcEyATJBMoEywTMBM0EzgTPBNAE0QTSBNME1ATVBNYE1wTYBNkE2gTbBNwE3QTeBN8E4AThBOIE4wTkBOUE5gTnBOgE6QTqBOsE7ATtBO4E7wTwBPEE8gTzBPQE9QT2BPcE+AT5BPoE+wT8BP0E/gT/BQAFAQUCBQMFBAUFBQYFBwUIBQkFCgULBQwFDQUOBQ8FEAURBRIFEwUUBRUFFgUXBRgFGQUaBRsFHAUdBR4FHwUgBSEFIgUjBSQFJQUmBScFKAUpBSoFKwUsBS0FLgUvBTAFMQUyBTMFNAU1BTYFNwU4BTkFOgU7BTwFPQU+BT8FQAVBBUIFQwVEBUUFRgVHBUgFSQVKBUsFTAVNBU4FTwVQBVEFUgVTBVQFVQVWBVcFWAVZBVoFWwVcBV0FXgVfBWAFYQViBWMFZAVlBWYFZwVoBWkFagVrBWwFbQVuBW8FcAVxBXIFcwV0BXUFdgV3BXgFeQV6BXsFfAV9BX4FfwWABYEFggWDBYQFhQWGBYcFiAWJBYoFiwWMBY0FjgWPBZAFkQWSBZMFlAWVBZYFlwWYBZkFmgWbBZwFnQWeBZ8FoAWhBaIFowWkBaUFpgWnBagFqQWqBasFrAWtBa4FrwWwBbEFsgWzBbQFtQW2BbcFuAW5BboFuwW8Bb0FvgW/BcAFwQXCBcMFxAXFBcYFxwXIBckFygXLBcwFzQXOBc8F0AXRBdIF0wXUBdUF1gXXBdgF2QXaBdsF3AXdBd4F3wXgBeEF4gXjBeQF5QXmBecF6AXpBeoF6wXsBe0F7gXvBfAF8QXyBfMF9AX1BfYF9wX4BfkF+gX7BfwF/QX+Bf8GAAYBBgIGAwYEBgUGBgYHBggGCQYKBgsGDAYNBg4GDwYQBhEGEgYTBhQGFQYWBhcGGAYZBhoGGwYcBh0GHgYfBiAGIQYiBiMGJAYlBiYGJwYoBikGKgYrBiwGLQYuBi8GMAYxBjIGMwY0BjUGNgY3BjgGOQY6BjsGPAY9Bj4GPwZABkEGQgZDBkQGRQZGBkcGSAZJBkoGSwZMBk0GTgZPBlAGUQZSBlMGVAZVBlYGVwZYBlkGWgZbBlwGXQZeBl8GYAZhBmIGYwZkBmUGZgZnBmgGaQZqBmsGbAZtBm4GbwZwBnEGcgZzBnQGdQZ2BncGeAZ5BnoGewZ8Bn0GfgZ/BoAGgQaCBoMGhAaFBoYGhwaIBokGigaLBowGjQaOBo8GkAaRBpIGkwaUBpUGlgaXBpgGmQaaBpsGnAadBp4GnwagBqEGogajBqQGpQamBqcGqAapBqoGqwasBq0GrgavBrAGsQayBrMGtAa1BrYGtwa4BrkGuga7BrwGvQa+Br8GwAbBBsIGwwbEBsUGxgbHBsgGyQbKBssGzAbNBs4GzwbQBtEG0gbTBtQG1QbWBtcG2AbZBtoG2wbcBt0G3gbfBuAG4QbiBuMG5AblBuYG5wboBukG6gbrBuwG7QbuBu8G8AbxBvIG8wb0BvUG9gb3BvgG+Qb6BvsG/Ab9Bv4G/wcABwEHAgcDBwQHBQcGBwcHCAcJBwoHCwcMBw0HDgcPBxAHEQcSBxMHFAcVBxYHFwcYBxkHGgcbBxwHHQceBx8HIAchByIHIwckByUHJgcnBygHKQcqBysHLActBy4HLwcwBzEHMgczBzQHNQc2BzcHOAc5BzoHOwc8Bz0HPgc/B0AHQQdCB0MHRAdFB0YHRwdIB0kHSgdLB0wHTQdOB3VuaTA2MjEHdW5pMDY3NAd1bmkwNjI3B3VuaUZFOEULdW5pRkU4RS4wMDEMdW5pRkU4RS5ybGlnB3VuaTA2MjMHdW5pRkU4NAx1bmlGRTg0LnJsaWcHdW5pMDYyNQd1bmlGRTg4DHVuaUZFODgucmxpZwd1bmkwNjcyDHVuaTA2NzIuZmluYRF1bmkwNjcyLmZpbmEucmxpZwd1bmkwNjczDHVuaTA2NzMuZmluYRF1bmkwNjczLmZpbmEucmxpZwd1bmkwNjIyB3VuaUZFODIMdW5pRkU4Mi5ybGlnB3VuaTA2NzEMdW5pMDY3MS5ybGlnB3VuaUZCNTEHdW5pRkQzRAx1bmlGRDNELnJsaWcHdW5pRkQzQwd1bmkwNjc1DHVuaTA2NzUuZmluYRF1bmkwNjc1LmZpbmEucmxpZwd1bmkwNjZFDHVuaTA2NkUuZmluYQx1bmkwNjZFLm1lZGkMdW5pMDY2RS5pbml0B3VuaTA2MjgHdW5pRkU5MAd1bmlGRTkyB3VuaUZFOTEHdW5pMDY3RQd1bmlGQjU3B3VuaUZCNTkHdW5pRkI1OAd1bmkwNjdCB3VuaUZCNTMHdW5pRkI1NQd1bmlGQjU0B3VuaTA2ODAHdW5pRkI1Qgd1bmlGQjVEB3VuaUZCNUMHdW5pRkJFOQd1bmlGQkU4B3VuaTA2MkEHdW5pRkU5Ngd1bmlGRTk4B3VuaUZFOTcHdW5pMDY3Qwx1bmkwNjdDLmZpbmEMdW5pMDY3Qy5tZWRpDHVuaTA2N0MuaW5pdAd1bmkwNjdEDHVuaTA2N0QuZmluYQx1bmkwNjdELm1lZGkMdW5pMDY3RC5pbml0B3VuaTA2MkIHdW5pRkU5QQd1bmlGRTlDB3VuaUZFOUIHdW5pMDY3OQd1bmlGQjY3B3VuaUZCNjkHdW5pRkI2OAd1bmkwNjdBB3VuaUZCNUYHdW5pRkI2MQd1bmlGQjYwB3VuaTA2N0YHdW5pRkI2Mwd1bmlGQjY1B3VuaUZCNjQHdW5pMDc1MAx1bmkwNzUwLmZpbmEMdW5pMDc1MC5tZWRpDHVuaTA3NTAuaW5pdAd1bmkwNzUxDHVuaTA3NTEuZmluYQx1bmkwNzUxLm1lZGkMdW5pMDc1MS5pbml0B3VuaTA3NTIMdW5pMDc1Mi5maW5hDHVuaTA3NTIubWVkaQx1bmkwNzUyLmluaXQHdW5pMDc1Mwx1bmkwNzUzLmZpbmEMdW5pMDc1My5tZWRpDHVuaTA3NTMuaW5pdAd1bmkwNzU0DHVuaTA3NTQuZmluYQx1bmkwNzU0Lm1lZGkMdW5pMDc1NC5pbml0B3VuaTA3NTUMdW5pMDc1NS5maW5hDHVuaTA3NTUubWVkaQx1bmkwNzU1LmluaXQHdW5pMDc1Ngx1bmkwNzU2LmZpbmEMdW5pMDc1Ni5tZWRpDHVuaTA3NTYuaW5pdAd1bmkwOEEwDHVuaTA4QTAuZmluYQx1bmkwOEEwLm1lZGkMdW5pMDhBMC5pbml0B3VuaTA2MkMHdW5pRkU5RQd1bmlGRUEwB3VuaUZFOUYHdW5pMDY4Ngd1bmlGQjdCB3VuaUZCN0QHdW5pRkI3Qwd1bmkwNjg3B3VuaUZCN0YHdW5pRkI4MQd1bmlGQjgwB3VuaTA2QkYMdW5pMDZCRi5maW5hDHVuaTA2QkYubWVkaQx1bmkwNkJGLmluaXQHdW5pMDY4Mwd1bmlGQjc3B3VuaUZCNzkHdW5pRkI3OAd1bmkwNjg0B3VuaUZCNzMHdW5pRkI3NQd1bmlGQjc0B3VuaTA2MkQHdW5pRkVBMgd1bmlGRUE0B3VuaUZFQTMHdW5pMDY4MQx1bmkwNjgxLmZpbmEMdW5pMDY4MS5tZWRpDHVuaTA2ODEuaW5pdAd1bmkwNjgyDHVuaTA2ODIuZmluYQx1bmkwNjgyLm1lZGkMdW5pMDY4Mi5pbnRpB3VuaTA3NTcMdW5pMDc1Ny5maW5hDHVuaTA3NTcubWVkaQx1bmkwNzU3LmluaXQHdW5pMDY4NQx1bmkwNjg1LmZpbmEMdW5pMDY4NS5tZWRpDHVuaTA2ODUuaW5pdAd1bmkwNzU4DHVuaTA3NTguZmluYQx1bmkwNzU4Lm1lZGkMdW5pMDc1OC5pbml0B3VuaTA2MkUHdW5pRkVBNgd1bmlGRUE4B3VuaUZFQTcHdW5pMDc2RQx1bmkwNzZFLmZpbmEMdW5pMDc2RS5tZWRpDHVuaTA3NkUuaW5pdAd1bmkwNzZGDHVuaTA3NkYuZmluYQx1bmkwNzZGLm1lZGkMdW5pMDc2Ri5pbml0B3VuaTA3N0MMdW5pMDc3Qy5maW5hDHVuaTA3N0MubWVkaQx1bmkwNzdDLmluaXQHdW5pMDhBMgx1bmkwOEEyLmZpbmEMdW5pMDhBMi5tZWRpDHVuaTA4QTIuaW5pdAd1bmkwNjJGB3VuaUZFQUEHdW5pMDYzMAd1bmlGRUFDB3VuaUZDNUIMdW5pRkM1Qi5maW5hB3VuaTA2ODgHdW5pRkI4OQd1bmkwNjhDB3VuaUZCODUHdW5pMDY4RAd1bmlGQjgzB3VuaTA2ODkMdW5pMDY4OS5maW5hB3VuaTA2OEEMdW5pMDY4QS5maW5hB3VuaTA2OEIMdW5pMDY4Qi5maW5hB3VuaTA2OEUHdW5pRkI4Nwd1bmkwNjhGDHVuaTA2OEYuZmluYQd1bmkwNjkwDHVuaTA2OTAuZmluYQd1bmkwNkVFDHVuaTA2RUUuZmluYQd1bmkwNzU5DHVuaTA3NTkuZmluYQd1bmkwNzVBDHVuaTA3NUEuZmluYQd1bmkwNjMxB3VuaUZFQUUHdW5pMDYzMgd1bmlGRUIwB3VuaTA2OTEHdW5pRkI4RAd1bmkwNjkyDHVuaTA2OTIuZmluYQd1bmkwNjkzDHVuaTA2OTMuZmluYQd1bmkwNjk0DHVuaTA2OTQuZmluYQd1bmkwNjk1DHVuaTA2OTUuZmluYQd1bmkwNjk2DHVuaTA2OTYuZmluYQd1bmkwNjk3DHVuaTA2OTcuZmluYQd1bmkwNjk4B3VuaUZCOEIHdW5pMDY5OQx1bmkwNjk5LmZpbmEHdW5pMDZFRgx1bmkwNkVGLmZpbmEHdW5pMDc1Qgx1bmkwNzVCLmZpbmEHdW5pMDc2Qgx1bmkwNzZCLmZpbmEHdW5pMDc2Qwx1bmkwNzZDLmZpbmEHdW5pMDc3MQx1bmkwNzcxLmZpbmEHdW5pRkM1Qwx1bmlGQzVDLmZpbmEHdW5pMDhBQQx1bmkwOEFBLmZpbmEHdW5pMDYzMwd1bmlGRUIyB3VuaUZFQjQHdW5pRkVCMwd1bmkwNjlBDHVuaTA2OUEuZmluYQx1bmkwNjlBLm1lZGkMdW5pMDY5QS5pbml0B3VuaTA2OUIMdW5pMDY5Qi5maW5hDHVuaTA2OUIubWVkaQx1bmkwNjlCLmluaXQHdW5pMDYzNAd1bmlGRUI2B3VuaUZFQjgHdW5pRkVCNwd1bmkwNkZBDHVuaTA2RkEuZmluYQx1bmkwNkZBLm1lZGkMdW5pMDZGQS5pbml0B3VuaTA2OUMMdW5pMDY5Qy5maW5hDHVuaTA2OUMubWVkaQx1bmkwNjlDLmluaXQHdW5pMDYzNQd1bmlGRUJBB3VuaUZFQkMHdW5pRkVCQgd1bmkwNjlEDHVuaTA2OUQuZmluYQx1bmkwNjlELm1lZGkMdW5pMDY5RC5pbml0B3VuaTA2OUUMdW5pMDY5RS5maW5hDHVuaTA2OUUubWVkaQx1bmkwNjlFLmluaXQHdW5pMDYzNgd1bmlGRUJFB3VuaUZFQzAHdW5pRkVCRgd1bmkwNkZCDHVuaTA2RkIuZmluYQx1bmkwNkZCLm1lZGkMdW5pMDZGQi5pbml0B3VuaTA2MzcHdW5pRkVDMgd1bmlGRUM0B3VuaUZFQzMHdW5pMDY5Rgx1bmkwNjlGLmZpbmEMdW5pMDY5Ri5tZWRpDHVuaTA2OUYuaW5pdAd1bmkwNjM4B3VuaUZFQzYHdW5pRkVDOAd1bmlGRUM3B3VuaTA4QTMMdW5pMDhBMy5maW5hDHVuaTA4QTMubWVkaQx1bmkwOEEzLmluaXQHdW5pMDYzOQd1bmlGRUNBB3VuaUZFQ0MHdW5pRkVDQgd1bmkwNkEwDHVuaTA2QTAuZmluYQx1bmkwNkEwLm1lZGkMdW5pMDZBMC5pbml0B3VuaTA2M0EHdW5pRkVDRQd1bmlGRUQwB3VuaUZFQ0YHdW5pMDZGQwx1bmkwNkZDLmZpbmEMdW5pMDZGQy5tZWRpDHVuaTA2RkMuaW5pdAd1bmkwNjQxB3VuaUZFRDIHdW5pRkVENAd1bmlGRUQzB3VuaTA2QTQHdW5pRkI2Qgd1bmlGQjZEB3VuaUZCNkMHdW5pMDZBMQx1bmkwNkExLmZpbmEMdW5pMDZBMS5tZWRpDHVuaTA2QTEuaW5pdAd1bmkwNkEyDHVuaTA2QTIuZmluYQx1bmkwNkEyLm1lZGkMdW5pMDZBMi5pbml0B3VuaTA2QTMMdW5pMDZBMy5maW5hDHVuaTA2QTMubWVkaQx1bmkwNkEzLmluaXQHdW5pMDZBNQx1bmkwNkE1LmZpbmEMdW5pMDZBNS5tZWRpDHVuaTA2QTUuaW5pdAd1bmkwOEE0DHVuaTA4QTQuZmluYQx1bmkwOEE0Lm1lZGkMdW5pMDhBNC5pbml0B3VuaTA2QTYHdW5pRkI2Rgd1bmlGQjcxB3VuaUZCNzAHdW5pMDY2Rgx1bmkwNjZGLm1lZGkMdW5pMDY2Ri5pbml0DHVuaTA2NkYuZmluYQd1bmkwNjQyB3VuaUZFRDYHdW5pRkVEOAd1bmlGRUQ3B3VuaTA2QTcMdW5pMDZBNy5maW5hB3VuaTA2QTgMdW5pMDZBOC5maW5hB3VuaTA4QTUMdW5pMDhBNS5maW5hDHVuaTA4QTUubWVkaQx1bmkwOEE1LmluaXQHdW5pMDY0Mwd1bmlGRURBB3VuaUZFREMHdW5pRkVEQgd1bmkwNkE5B3VuaUZCOEYHdW5pRkI5MQd1bmlGQjkwB3VuaTA2M0IMdW5pMDYzQi5maW5hDHVuaTA2M0IubWVkaQx1bmkwNjNCLmluaXQHdW5pMDYzQwx1bmkwNjNDLmZpbmEMdW5pMDYzQy5tZWRpDHVuaTA2M0MuaW5pdAd1bmkwNzYyDHVuaTA3NjIuZmluYQx1bmkwNzYyLm1lZGkMdW5pMDc2Mi5pbml0B3VuaTA3NjMMdW5pMDc2My5maW5hDHVuaTA3NjMubWVkaQx1bmkwNzYzLmluaXQHdW5pMDc2NAx1bmkwNzY0LmZpbmEMdW5pMDc2NC5tZWRpDHVuaTA3NjQuaW5pdAd1bmkwNkFGB3VuaUZCOTMHdW5pRkI5NQd1bmlGQjk0B3VuaTA2QjAMdW5pMDZCMC5maW5hDHVuaTA2QjAubWVkaQx1bmkwNkIwLmluaXQHdW5pMDZCNAx1bmkwNkI0LmZpbmEMdW5pMDZCNC5tZWRpDHVuaTA2QjQuaW5pdAd1bmkwNkFBDHVuaTA2QUEuZmluYQx1bmkwNkFBLm1lZGkMdW5pMDZBQS5pbml0B3VuaTA2QUIMdW5pMDZBQi5maW5hDHVuaTA2QUIubWVkaQx1bmkwNkFCLmluaXQHdW5pMDZBQwx1bmkwNkFDLmZpbmEMdW5pMDZBQy5tZWRpDHVuaTA2QUMuaW5pdAd1bmkwNzdGDHVuaTA3N0YuZmluYQx1bmkwNzdGLm1lZGkMdW5pMDc3Ri5pbml0B3VuaTA2QUUMdW5pMDZBRS5maW5hB3VuaTA2QjIMdW5pMDZCMi5maW5hDHVuaTA2QjIubWVkaQx1bmkwNkIyLmluaXQHdW5pMDZBRAd1bmlGQkQ0B3VuaUZCRDYHdW5pRkJENQd1bmkwNkIxB3VuaUZCOUIHdW5pRkI5RAd1bmlGQjlDB3VuaTA2QjMHdW5pRkI5Nwd1bmlGQjk5B3VuaUZCOTgHdW5pMDY0NAx1bmkwNjQ0LnJsaWcHdW5pRkVERQd1bmlGRUUwDHVuaTA2NDQubWVkaQx1bmlGRUUwLnJsaWcHdW5pRkVERgx1bmkwNjQ0LmluaXQMdW5pRkVERi5ybGlnB3VuaTA2QjUMdW5pMDZCNS5pc29sDHVuaTA2QjUuZmluYQx1bmkwNkI1Lm1lZGkMdW5pMDZCNS5pbml0DHVuaTA2QjUucmxpZwd1bmkwNkI2DHVuaTA2QjYuaXNvbAx1bmkwNkI2LmZpbmEMdW5pMDZCNi5tZWRpEXVuaTA2QjYubWVkaS5ybGlnDHVuaTA2QjYuaW5pdAx1bmkwNkI2LnJsaWcHdW5pMDZCNwx1bmkwNkI3Lmlzb2wMdW5pMDZCNy5maW5hDHVuaTA2QjcubWVkaRF1bmkwNkI3Lm1lZGkucmxpZwx1bmkwNkI3LmluaXQMdW5pMDZCNy5ybGlnB3VuaTA2QjgMdW5pMDZCOC5maW5hDHVuaTA2QjgubWVkaRF1bmkwNkI4Lm1lZGkucmxpZwx1bmkwNkI4LmluaXQMdW5pMDZCOC5ybGlnB3VuaTA4QTYMdW5pMDhBNi5maW5hDHVuaTA4QTYubWVkaQx1bmkwOEE2LmluaXQMdW5pMDhBNi5ybGlnB3VuaTA2NDUHdW5pRkVFMgd1bmlGRUU0B3VuaUZFRTMHdW5pMDhBNwx1bmkwOEE3LmZpbmEMdW5pMDhBNy5tZWRpDHVuaTA4QTcuaW5pdAd1bmkwNjQ2B3VuaUZFRTYHdW5pRkVFOAd1bmlGRUU3B3VuaTA2QjkMdW5pMDZCOS5maW5hDHVuaTA2QjkubWVkaQx1bmkwNkI5LmluaXQHdW5pMDZCQQx1bmkwNkJBLm1lZGkMdW5pMDZCQS5pbml0B3VuaUZCOUYHdW5pMDZCQgd1bmlGQkExB3VuaTA2QkMMdW5pMDZCQy5maW5hDHVuaTA2QkMubWVkaQx1bmkwNkJDLmluaXQHdW5pMDZCRAx1bmkwNkJELmZpbmEMdW5pMDZCRC5tZWRpDHVuaTA2QkQuaW5pdAd1bmkwNjQ3B3VuaUZFRUEHdW5pRkVFQwd1bmlGRUVCB3VuaTA2QzAHdW5pRkJBNQd1bmkwNkMxB3VuaUZCQTcHdW5pRkJBOQd1bmlGQkE4B3VuaTA2QzIMdW5pMDZDMi5maW5hDHVuaTA2QzIubWVkaQx1bmkwNkMyLmluaXQHdW5pMDZCRQd1bmlGQkFCB3VuaUZCQUQHdW5pRkJBQwd1bmkwNkZGDHVuaTA2RkYuZmluYQx1bmkwNkZGLm1lZGkMdW5pMDZGRi5pbml0B3VuaUZDRDkHdW5pMDYyOQd1bmlGRTk0B3VuaTA2QzMMdW5pMDZDMy5maW5hB3VuaTA2NDgHdW5pRkVFRQd1bmkwNkM0DHVuaTA2QzQuZmluYQd1bmkwNkNBDHVuaTA2Q0EuZmluYQd1bmkwNkNGDHVuaTA2Q0YuZmluYQd1bmkwNjI0B3VuaUZFODYHdW5pMDc3OAx1bmkwNzc4LmZpbmEHdW5pMDc3OQx1bmkwNzc5LmZpbmEHdW5pMDhBQgx1bmkwOEFCLmZpbmEHdW5pMDhCMQd1bmkwNkM1B3VuaUZCRTEHdW5pMDZDNgd1bmlGQkRBB3VuaTA2QzcHdW5pRkJEOAd1bmkwNkM4B3VuaUZCREMHdW5pMDZDOQd1bmlGQkUzB3VuaTA2Q0IHdW5pRkJERgd1bmkwNjQ5B3VuaUZFRjAHdW5pRkM1RAd1bmlGQzkwB3VuaTA3NzMMdW5pMDc3My5maW5hEXVuaTA3NzMuZmluYS5ybGlnB3VuaTA3NzQMdW5pMDc3NC5maW5hEXVuaTA3NzQuZmluYS5ybGlnB3VuaTA2NEEHdW5pRkVGMgd1bmlGRUY0B3VuaUZFRjMHdW5pMDYyNgd1bmlGRThBB3VuaUZFOEMHdW5pRkU4Qgd1bmkwNkNFDHVuaTA2Q0UuZmluYQx1bmkwNkNFLm1lZGkMdW5pMDZDRS5pbml0B3VuaTA4QTgMdW5pMDhBOC5maW5hDHVuaTA4QTgubWVkaQx1bmkwOEE4LmluaXQHdW5pMDhBOQx1bmkwOEE5LmZpbmEMdW5pMDhBOS5tZWRpDHVuaTA4QTkuaW5pdAd1bmkwNjNEDHVuaTA2M0QuZmluYQx1bmkwNjNELm1lZGkMdW5pMDYzRC5pbml0B3VuaTA2Q0MHdW5pRkJGRAd1bmlGQkZGB3VuaUZCRkUHdW5pMDYzRQx1bmkwNjNFLmZpbmEMdW5pMDYzRS5tZWRpDHVuaTA2M0UuaW5pdAd1bmkwNjNGDHVuaTA2M0YuZmluYQx1bmkwNjNGLm1lZGkMdW5pMDYzRi5pbml0B3VuaTA3NzUMdW5pMDc3NS5maW5hDHVuaTA3NzUubWVkaQx1bmkwNzc1LmluaXQHdW5pMDc3Ngx1bmkwNzc2LmZpbmEMdW5pMDc3Ni5tZWRpDHVuaTA3NzYuaW5pdAd1bmkwNzc3DHVuaTA3NzcuZmluYQx1bmkwNzc3Lm1lZGkMdW5pMDc3Ny5pbml0B3VuaTA2Q0QMdW5pMDZDRC5maW5hB3VuaTA2MjAMdW5pMDYyMC5maW5hDHVuaTA2MjAubWVkaQx1bmkwNjIwLmluaXQHdW5pMDZEMAd1bmlGQkU1B3VuaUZCRTcHdW5pRkJFNgd1bmkwNkQxDHVuaTA2RDEuZmluYQd1bmkwNkQyB3VuaUZCQUYHdW5pMDZEMwd1bmlGQkIxB3VuaTA3N0EMdW5pMDc3QS5maW5hDHVuaTA3N0EubWVkaQx1bmkwNzdBLmluaXQHdW5pMDc3Qgx1bmkwNzdCLmZpbmEMdW5pMDc3Qi5tZWRpDHVuaTA3N0IuaW5pdAd1bmkwOEFDB3VuaTA2NzYMdW5pMDY3Ni5maW5hB3VuaTA2NzcMdW5pMDY3Ny5maW5hB3VuaTA2NzgMdW5pMDY3OC5maW5hDHVuaTA2NzgubWVkaQx1bmkwNjc4LmluaXQHdW5pMDZENQd1bmkwNzVDDHVuaTA3NUMuZmluYQx1bmkwNzVDLm1lZGkMdW5pMDc1Qy5pbml0B3VuaTA3NUQMdW5pMDc1RC5maW5hDHVuaTA3NUQubWVkaQx1bmkwNzVELmluaXQHdW5pMDc1RQx1bmkwNzVFLmZpbmEMdW5pMDc1RS5tZWRpDHVuaTA3NUUuaW5pdAd1bmkwNzVGDHVuaTA3NUYuZmluYQx1bmkwNzVGLm1lZGkMdW5pMDc1Ri5pbml0B3VuaTA3NjAMdW5pMDc2MC5maW5hDHVuaTA3NjAubWVkaQx1bmkwNzYwLmluaXQHdW5pMDc2MQx1bmkwNzYxLmZpbmEMdW5pMDc2MS5tZWRpDHVuaTA3NjEuaW5pdAd1bmkwNzY1DHVuaTA3NjUuZmluYQx1bmkwNzY1Lm1lZGkMdW5pMDc2NS5pbml0B3VuaTA3NjYMdW5pMDc2Ni5maW5hDHVuaTA3NjYubWVkaQx1bmkwNzY2LmluaXQHdW5pMDc2Nwx1bmkwNzY3LmZpbmEMdW5pMDc2Ny5tZWRpDHVuaTA3NjcuaW5pdAd1bmkwNzY4DHVuaTA3NjguZmluYQx1bmkwNzY4Lm1lZGkMdW5pMDc2OC5pbml0B3VuaTA3NjkMdW5pMDc2OS5maW5hDHVuaTA3NjkubWVkaQx1bmkwNzY5LmluaXQHdW5pMDc2QQx1bmkwNzZBLmZpbmEMdW5pMDc2QS5tZWRpDHVuaTA3NkEuaW5pdAx1bmkwNzZBLnJsaWcHdW5pMDc2RAx1bmkwNzZELmZpbmEMdW5pMDc2RC5tZWRpDHVuaTA3NkQuaW5pdAd1bmkwNzcwDHVuaTA3NzAuZmluYQx1bmkwNzcwLm1lZGkMdW5pMDc3MC5pbml0B3VuaTA3NzIMdW5pMDc3Mi5maW5hDHVuaTA3NzIubWVkaQx1bmkwNzcyLmluaXQHdW5pMDc3RAx1bmkwNzdELmZpbmEMdW5pMDc3RC5tZWRpDHVuaTA3N0QuaW5pdAd1bmkwNzdFDHVuaTA3N0UuZmluYQx1bmkwNzdFLm1lZGkMdW5pMDc3RS5pbml0B3VuaUZERjEHdW5pRkU3MQd1bmlGRTczB3VuaUZFN0IHdW5pMDY0MAd1bmlGRTc3B3VuaUZFNzkHdW5pRkU3RAd1bmlGQ0YyB3VuaUZDRjMHdW5pRkNGNAd1bmlGRTdGB3VuaUZFRkIHdW5pRkVGQw91bmlGRUZDX3VuaTA2NzUPdW5pRkVGQ191bmkwNzczD3VuaUZFRkNfdW5pMDc3NA91bmlGRUZDX3VuaUZCQjIPdW5pRkVGQl91bmlGQkI2D3VuaUZFRkNfdW5pRkJCNg91bmlGRUZCX3VuaUZCQjcPdW5pRkVGQ191bmlGQkI3B3VuaUZFRjcHdW5pRkVGOAd1bmlGRUY5B3VuaUZFRkEHdW5pRkVGNQd1bmlGRUY2D3VuaUZFREZfdW5pRkI1MQ91bmlGRUUwX3VuaUZCNTEHdW5pRkMwNQd1bmlGQzlDB3VuaUZDMDYHdW5pRkM5RAd1bmlGREMyB3VuaUZDMDcHdW5pRkM5RQd1bmlGRDlFB3VuaUZDNkEHdW5pRkM2Qgd1bmlGQzA4B3VuaUZDNkMHdW5pRkNFMQd1bmlGQzlGB3VuaUZDNkQHdW5pRkNFMgd1bmlGQ0EwB3VuaUZDMDkHdW5pRkM2RQd1bmlGQzBBB3VuaUZDNkYHdW5pRkMwQgd1bmlGQ0ExB3VuaUZENTAHdW5pRkRBMAd1bmlGRDlGB3VuaUZDMEMHdW5pRkNBMgd1bmlGRDUxB3VuaUZENTIHdW5pRkQ1Mwd1bmlGQzBEB3VuaUZDQTMHdW5pRkQ1NAd1bmlGREEyB3VuaUZEQTEHdW5pRkM3MAd1bmlGQzcxB3VuaUZDMEUHdW5pRkM3Mgd1bmlGQ0UzB3VuaUZDQTQHdW5pRkQ1NQd1bmlGRDU2B3VuaUZENTcHdW5pRkRBNAd1bmlGREEzB3VuaUZDNzMHdW5pRkNFNAd1bmlGQ0E1B3VuaUZDMEYHdW5pRkM3NAd1bmlGQzEwB3VuaUZDNzUHdW5pRkMxMQd1bmlGQzc2B3VuaUZDNzcHdW5pRkMxMgd1bmlGQzc4B3VuaUZDRTUHdW5pRkNBNgd1bmlGQzc5B3VuaUZDRTYHdW5pRkMxMwd1bmlGQzdBB3VuaUZDMTQHdW5pRkM3Qgd1bmlGQzE1B3VuaUZDQTcHdW5pRkRBNgd1bmlGREJFB3VuaUZDMTYHdW5pRkNBOAd1bmlGRDU4B3VuaUZENTkHdW5pRkRBNwd1bmlGREE1B3VuaUZEMDEHdW5pRkQxRAd1bmlGRDAyB3VuaUZEMUUHdW5pRkMxNwd1bmlGQ0E5B3VuaUZEQkYHdW5pRkMxOAd1bmlGQ0FBB3VuaUZENUIHdW5pRkQ1QQd1bmlGQ0ZGB3VuaUZEMUIHdW5pRkQwMAd1bmlGRDFDD3VuaUZFQTRfdW5pRkJCRBd1bmlGRUE0X3VuaUZCQjRfdW5pRkJCMwd1bmlGQzE5B3VuaUZDQUIHdW5pRkMxQQd1bmlGQzFCB3VuaUZDQUMHdW5pRkQwMwd1bmlGRDFGB3VuaUZEMDQHdW5pRkQyMAd1bmlGQzFDB3VuaUZEMzQHdW5pRkNBRAd1bmlGRDVEB3VuaUZENUUHdW5pRkMxRAd1bmlGRDM1B3VuaUZDQUUHdW5pRkQ1Qwd1bmlGQzFFB3VuaUZEMzYHdW5pRkNBRgd1bmlGREE4B3VuaUZEQzYHdW5pRkQwRQd1bmlGRDJBB3VuaUZDMUYHdW5pRkNFNwd1bmlGQ0IwB3VuaUZENjEHdW5pRkQ1Rgd1bmlGRDYwB3VuaUZENjIHdW5pRkQ2Mwd1bmlGQ0U4B3VuaUZEMzEHdW5pRkNGQgd1bmlGRDE3B3VuaUZDRkMHdW5pRkQxOBd1bmlGRUIzX3VuaUZCQjZfdW5pRkJCNwd1bmlGRDA5B3VuaUZEMjUHdW5pRkQzNwd1bmlGRDJEB3VuaUZENjkHdW5pRkQwQQd1bmlGRDI2B3VuaUZEMzgHdW5pRkQyRQd1bmlGRDY3B3VuaUZENjgHdW5pRkRBQQd1bmlGRDBCB3VuaUZEMjcHdW5pRkQzOQd1bmlGRDJGB3VuaUZEMEQHdW5pRkQyOQd1bmlGRDBDB3VuaUZEMjgHdW5pRkNFOQd1bmlGRDMwB3VuaUZENkEHdW5pRkQ2Qgd1bmlGRDZDB3VuaUZENkQHdW5pRkNFQQd1bmlGRDMyB3VuaUZDRkQHdW5pRkQxOQd1bmlGQ0ZFB3VuaUZEMUEHdW5pRkMyMAd1bmlGQ0IxB3VuaUZENjQHdW5pRkQ2NQd1bmlGREE5B3VuaUZDQjIHdW5pRkQwRgd1bmlGRDJCB3VuaUZERjAHdW5pRkMyMQd1bmlGQ0IzB3VuaUZENjYHdW5pRkRDNQd1bmlGRDA1B3VuaUZEMjEHdW5pRkQwNgd1bmlGRDIyB3VuaUZDMjIHdW5pRkNCNAd1bmlGQzIzB3VuaUZDQjUHdW5pRkQ2RQd1bmlGREFCB3VuaUZDMjQHdW5pRkNCNgd1bmlGRDZGB3VuaUZENzAHdW5pRkQxMAd1bmlGRDJDB3VuaUZDMjUHdW5pRkNCNwd1bmlGRDA3B3VuaUZEMjMHdW5pRkQwOAd1bmlGRDI0B3VuaUZDMjYHdW5pRkNCOAd1bmlGQzI3B3VuaUZEM0EHdW5pRkQzMwd1bmlGRDcxB3VuaUZENzIHdW5pRkQ3Mwd1bmlGRDc0B3VuaUZDRjUHdW5pRkQxMQd1bmlGQ0Y2B3VuaUZEMTIPdW5pRkVDNF91bmlGQkI0B3VuaUZDMjgHdW5pRkQzQgd1bmlGQ0I5B3VuaUZDMjkHdW5pRkNCQQd1bmlGRDc1B3VuaUZEQzQHdW5pRkMyQQd1bmlGQ0JCB3VuaUZENzYHdW5pRkQ3Nwd1bmlGRDc4B3VuaUZEQjYHdW5pRkNGNwd1bmlGRDEzB3VuaUZDRjgHdW5pRkQxNAd1bmlGQzJCB3VuaUZDQkMHdW5pRkMyQwd1bmlGQ0JEB3VuaUZENzkHdW5pRkQ3Qgd1bmlGRDdBB3VuaUZDRjkHdW5pRkQxNQd1bmlGQ0ZBB3VuaUZEMTYHdW5pRkMyRAd1bmlGQ0JFB3VuaUZDMkUHdW5pRkNCRgd1bmlGQzJGB3VuaUZDQzAHdW5pRkQ3Qwd1bmlGRDdEB3VuaUZDMzAHdW5pRkNDMQd1bmlGREMxB3VuaUZDMzEHdW5pRkM3Qwd1bmlGQzMyB3VuaUZDN0QHdW5pRkMzMwd1bmlGQ0MyB3VuaUZDMzQHdW5pRkNDMwd1bmlGRDdFB3VuaUZEQjQHdW5pRkQ3Rgd1bmlGREIyB3VuaUZDMzUHdW5pRkM3RQd1bmlGQzM2B3VuaUZDN0YHdW5pRkMzNwd1bmlGQzgwB3VuaUZDMzgHdW5pRkNDNAd1bmlGQzM5B3VuaUZDQzUHdW5pRkMzQQd1bmlGQ0M2B3VuaUZDM0IHdW5pRkM4MQd1bmlGQ0VCB3VuaUZDQzcHdW5pRkMzQwd1bmlGQzgyB3VuaUZDRUMHdW5pRkNDOAd1bmlGREJCB3VuaUZEQzMHdW5pRkRCNwd1bmlGQzNEB3VuaUZDODMHdW5pRkMzRQd1bmlGQzg0B3VuaUZDM0YHdW5pRkNDOQd1bmlGRDg0B3VuaUZEODMHdW5pRkRCQwd1bmlGREJBB3VuaUZEQUMHdW5pRkM0MAd1bmlGQ0NBB3VuaUZEODAHdW5pRkRCNQd1bmlGRDgyB3VuaUZEODEHdW5pRkM0MQd1bmlGQ0NCB3VuaUZEODUHdW5pRkQ4Nhd1bmlGRURGX3VuaUZFRTBfdW5pRkVFQQd1bmlGQzQyB3VuaUZDODUHdW5pRkNFRAd1bmlGQ0NDB3VuaUZEODcHdW5pRkQ4OAd1bmlGREFEB3VuaUZDQ0QHdW5pRkM0Mwd1bmlGQzg2B3VuaUZDNDQHdW5pRkM4Nw91bmkwNkI1X3VuaTA2NzUPdW5pMDZCNV91bmkwNzczD3VuaTA2QjVfdW5pMDc3NA91bmkwNkI2X3VuaTA2MjcPdW5pMDZCNl91bmkwNjc1D3VuaTA2QjZfdW5pMDc3Mw91bmkwNkI2X3VuaTA3NzQPdW5pMDZCN191bmkwNjc1D3VuaTA2QjdfdW5pMDc3Mw91bmkwNkI3X3VuaTA3NzQPdW5pMDZCOF91bmkwNjc1D3VuaTA2QjhfdW5pMDc3Mw91bmkwNkI4X3VuaTA3NzQHdW5pRkM4OAd1bmlGQzQ1B3VuaUZDQ0UHdW5pRkQ4Qwd1bmlGRDkyB3VuaUZEOEQHdW5pRkRDMAd1bmlGQzQ2B3VuaUZDQ0YHdW5pRkQ4OQd1bmlGRDhBB3VuaUZEOEIHdW5pRkM0Nwd1bmlGQ0QwB3VuaUZEOEUHdW5pRkQ4Rgd1bmlGREI5B3VuaUZDNDgHdW5pRkM4OQd1bmlGQ0QxB3VuaUZEQjEHdW5pRkM0OQd1bmlGQzRBB3VuaUZDNEIHdW5pRkNEMgd1bmlGREJEB3VuaUZEQjgHdW5pRkQ5Nwd1bmlGRDk4B3VuaUZEOTkHdW5pRkRDNwd1bmlGQzRDB3VuaUZDRDMHdW5pRkQ5NQd1bmlGRDk2B3VuaUZEQjMHdW5pRkM0RAd1bmlGQ0Q0B3VuaUZDOEEHdW5pRkM4Qgd1bmlGQzRFB3VuaUZDOEMHdW5pRkNFRQd1bmlGQ0Q1B3VuaUZEOUIHdW5pRkQ5QQd1bmlGQzhEB3VuaUZDRUYHdW5pRkNENgd1bmlGQzRGB3VuaUZDOEUHdW5pRkM1MAd1bmlGQzhGB3VuaUZDNTEHdW5pRkNENwd1bmlGQzUyB3VuaUZDRDgHdW5pRkQ5Mwd1bmlGRDk0B3VuaUZDNTMHdW5pRkM1NAd1bmlGQzU1B3VuaUZDREEHdW5pRkRBRgd1bmlGQzU2B3VuaUZDREIHdW5pRkRBRQd1bmlGQzU3B3VuaUZDREMHdW5pRkM5MQd1bmlGQzkyB3VuaUZDNTgHdW5pRkM5Mwd1bmlGQ0YwB3VuaUZDREQHdW5pRkQ5Qwd1bmlGRDlEB3VuaUZEQjAHdW5pRkM5NAd1bmlGQ0YxB3VuaUZDREUHdW5pRkM1OQd1bmlGQzk1B3VuaUZDNUEHdW5pRkM5Ngd1bmlGQkVBB3VuaUZCRUIHdW5pRkMwMAd1bmlGQzk3B3VuaUZDMDEHdW5pRkM5OAd1bmlGQzk5B3VuaUZDNjQHdW5pRkM2NQd1bmlGQzAyB3VuaUZDNjYHdW5pRkNERgd1bmlGQzlBB3VuaUZDNjcHdW5pRkNFMAd1bmlGQzlCB3VuaUZCRUUHdW5pRkJFRgd1bmlGQkYyB3VuaUZCRjMHdW5pRkJGMAd1bmlGQkYxB3VuaUZCRjQHdW5pRkJGNQd1bmlGQzAzB3VuaUZDNjgHdW5pRkMwNAd1bmlGQzY5B3VuaUZCRjYHdW5pRkJGNwd1bmlGQkY4B3VuaUZCRUMHdW5pRkJFRAd1bmlGQkY5B3VuaUZCRkEHdW5pRkJGQgd1bmlGREYyC3VuaUZERjIuMDAxB3VuaUZERjMHdW5pRkRGNAd1bmlGREY1B3VuaUZERjYHdW5pRkRGNwd1bmlGREY4B3VuaUZERjkHdW5pRkRGQQd1bmlGREZCD3VuaUZFRkJfdW5pMDY1Rg91bmlGRUZDX3VuaTA2NUYPdW5pRkVGQl91bmkwNjU0D3VuaUZFRkJfdW5pMDY1QQ91bmlGRUZDX3VuaTA2NUEUdW5pRkVFMF91bmkwNjVBLnJsaWcHdW5pMDZFNQd1bmkwNkU2B3VuaTAwMzAHdW5pMDAzMQd1bmkwMDMyB3VuaTAwMzMHdW5pMDAzNAd1bmkwMDM1B3VuaTAwMzYHdW5pMDAzNwd1bmkwMDM4B3VuaTAwMzkMdW5pMDAzMC5jY21wDHVuaTAwMzEuY2NtcAx1bmkwMDMyLmNjbXAMdW5pMDAzMy5jY21wDHVuaTAwMzQuY2NtcAx1bmkwMDM1LmNjbXAMdW5pMDAzNi5jY21wDHVuaTAwMzcuY2NtcAx1bmkwMDM4LmNjbXAMdW5pMDAzOS5jY21wB3VuaTA2NkIJdW5pMDY2Qi4xB3VuaTA2NkMMdW5pMDY2Qi5sb2NsB3VuaTA2NjAJdW5pMDY2MC40B3VuaTA2NjEJdW5pMDY2MS41B3VuaTA2NjIHdW5pMDY2Mwl1bmkwNjYzLjYHdW5pMDY2NAd1bmkwNjY1CXVuaTA2NjUuNwd1bmkwNjY2B3VuaTA2NjcJdW5pMDY2Ny44B3VuaTA2NjgJdW5pMDY2OC45B3VuaTA2NjkHdW5pMDZGMAd1bmkwNkYxB3VuaTA2RjIHdW5pMDZGMwd1bmkwNkY0CnVuaTA2RjQuMTAHdW5pMDZGNQp1bmkwNkY1LjExB3VuaTA2RjYKdW5pMDZGNi4xMgd1bmkwNkY3B3VuaTA2RjgHdW5pMDZGOQx1bmkwNjYwLmNjbXAMdW5pMDY2MS5jY21wDHVuaTA2NjIuY2NtcAx1bmkwNjYzLmNjbXAMdW5pMDY2NC5jY21wDHVuaTA2NjUuY2NtcAx1bmkwNjY2LmNjbXAMdW5pMDY2Ny5jY21wDHVuaTA2NjguY2NtcAx1bmkwNjY5LmNjbXAMdW5pMDZGNC5jY21wDHVuaTA2RjUuY2NtcAx1bmkwNkY2LmNjbXAMdW5pMDZGNC5sb2NsDHVuaTA2RjcubG9jbAx1bmkwNjYyLnRudW0MdW5pMDY2NC50bnVtDHVuaTA2NjYudG51bQx1bmkwNjY5LnRudW0HdW5pMDAyRQd1bmkwMDJDB3VuaTAwM0EHdW5pMDAyMQd1bmkyMDRGB3VuaTJFNDEMdW5pMDAyRS5sb2NsDHVuaTAwMjEubG9jbAd1bmkyMDEwB3VuaTIwMTEHdW5pMDBBQgd1bmkwMEJCDHVuaTAwQUIubG9jbAx1bmkwMEJCLmxvY2wHdW5pRkJDMQd1bmlGQkIyC3VuaUZCQjIuMDAxB3VuaUZCQjMHdW5pRkJCRAd1bmlGQkJFC3VuaUZCQkUuMDAxB3VuaUZCQjQHdW5pRkJCNQt1bmlGQkI1LjAwMQd1bmkwNjFFB3VuaUZCQjgHdW5pRkJCOQd1bmlGQkI2C3VuaUZCQjYuMDAxB3VuaUZCQjcHdW5pRkJCQQd1bmlGQkJCC3VuaUZCQkIuMDAxC3VuaUZCQkIuMDAyB3VuaUZCQkYHdW5pMDZERQd1bmkwNkQ0B3VuaTA2MEMHdW5pMDYxQgd1bmkwNjFGB3VuaTA2MDAMdW5pMDYwMC5jY21wB3VuaTA2NkQHdW5pMDYwMQp1bmkwNjAxLjEzCnVuaTA2MDEuMTQKdW5pMDYwMS4xNQp1bmkwNjAxLjE2B3VuaTA2MDIMdW5pMDYwMi5jY21wB3VuaTA2MDMMdW5pMDYwMy5jY21wB3VuaTA2MEQHdW5pMDYwRQd1bmkwNjBGB3VuaTA2RkQHdW5pMDZERAt1bmkwNkRELjAwMQp1bmkwNkRELjE3CnVuaTA2REQuMTgKdW5pMDZERC4xOQd1bmlGRDNFB3VuaUZEM0YHdW5pRkJCQwd1bmkwMDIwB3VuaTIwMEIHdW5pMjAwQwd1bmkyMDBEB3VuaTIwMEUHdW5pMjAwRgJDUgd1bmkwNjA4B3VuaTA2MEIHdW5pRkRGQwd1bmkyNUNDB3VuaTA2RTkHdW5pMDZGRQd1bmkwNjZBB3VuaTA2MDYHdW5pMDYwNwd1bmkwNjA5B3VuaTA2MEEHdW5pRkRGRAx1bmkwNjA0LmNjbXAHdW5pMDYwNAd1bmkwNjEyB3VuaTA2MTMHdW5pRkU3QQd1bmkwNjEwB3VuaTA2MTEHdW5pMDYxNAd1bmkwNjE1B3VuaTA2MTYHdW5pMDYxNwd1bmkwNjE4B3VuaTA2MTkHdW5pMDYxQRV0aHJlZWRvdHNkb3duY2VudGVyYXIHdW5pMDY1Rgd1bmkwNjcwB3VuaTA2NTYHdW5pMDY1NA91bmkwNjU0X3VuaTA2NTIHdW5pMDY1NQd1bmkwNjRCD3VuaTA2NEJfdW5pMDY1NA91bmkwNjRCX3VuaTA2NTEHdW5pRkU3MAd1bmkwNjRDD3VuaTA2NENfdW5pMDY1NA91bmkwNjRDX3VuaTA2NTEHdW5pRkU3Mgd1bmkwNjRED3VuaTA2NERfdW5pMDY1NQ91bmkwNjREX3VuaTA2NTEHdW5pRkU3NAd1bmkwNjRFD3VuaTA2NEVfdW5pMDY1NA91bmkwNjRFX3VuaTA2NTEHdW5pRkU3Ngd1bmkwNjRGD3VuaTA2NEZfdW5pMDY1NA91bmkwNjRGX3VuaTA2NTEHdW5pRkU3OAd1bmkwNjUwD3VuaTA2NTBfdW5pMDY1NQ91bmkwNjUwX3VuaTA2NTEHdW5pMDY1MQ91bmkwNjUxX3VuaTA2NzAHdW5pRkU3Qwd1bmlGQzVFB3VuaUZDNUYHdW5pRkM2MAd1bmlGQzYxB3VuaUZDNjIHdW5pRkM2Mwd1bmkwNjUyB3VuaUZFN0UHdW5pMDY1Mwd1bmkwNjU4B3VuaTA2NTcHdW5pMDY1OQd1bmkwNjVBB3VuaTA2NUIHdW5pMDY1Qwd1bmkwNjVEB3VuaTA2NUUHdW5pMDZENgd1bmkwNkQ3B3VuaTA2RDgHdW5pMDZFMgd1bmkwNkQ5B3VuaTA2REEHdW5pMDZEQgd1bmkwNkRDB3VuaTA2REYHdW5pMDZFMAd1bmkwNkUxB3VuaTA2RTMHdW5pMDZFNAd1bmkwNkU3B3VuaTA2RTgHdW5pMDZFQQd1bmkwNkVCB3VuaTA2RUMHdW5pMDZFRAd1bmkwOEU0B3VuaTA4RTUHdW5pMDhFNgd1bmkwOEU3B3VuaTA4RTgHdW5pMDhFOQd1bmkwOEVBB3VuaTA4RUIHdW5pMDhFQwd1bmkwOEVEB3VuaTA4RUUHdW5pMDhFRgd1bmkwOEYwB3VuaTA4RjEHdW5pMDhGMgd1bmkwOEYzB3VuaTA4RjQHdW5pMDhGNQd1bmkwOEY2B3VuaTA4RjcHdW5pMDhGOAd1bmkwOEY5B3VuaTA4RkEHdW5pMDhGQgd1bmkwOEZDB3VuaTA4RkQHdW5pMDhGRQd1bmkwMDAwB3VuaUZCQzARdW5pMDY0NEZpbmFsLnJsaWcMX3VuaUZCQjIuMDAxCF91bmkwNjRGBl9oYW16YQdfdmFib3ZlCF91bmlGQkIyCF91bmlGQkI1CF91bmlGQkI5CF91bmlGQkJBCF91bmlGQkJECF91bmlGQkMwCF91bmlGQkI2CF91bmlGQkI4CF91bmlGQkI0CF91bmlGQkJCCF91bmlGQkJFCF91bmlGQkI3CF91bmlGQkIzBF8wODIEXzUxNQRfNTE3BF81MTgEXzUxOQRfNTIyBF81MjQEXzUyOARfNTMxBF81MzQEXzUzNQRfNTM2BF81MzcEXzUzOARfNjcwBF82NzEEXzc3OARfNzc5BF83ODAEXzc4MQRfNzgyBF83ODMEXzg2MwRfODY2BF84NjcEXzg2OARfODcxBF84NzIEXzg3MwRfODc0BF84NzUEXzg3NgRfODc3BF84ODUEXzg4NgRfOTcxBF85NzIEXzk3MwRfOTc0BF85NzUEXzk3NgRfOTc4BF85NzkEXzk4MARfOTgyC18xNDg1X18xNDg1BF85OTAEXzk5MQRfOTk0BF85OTUEXzk5OARfOTk5EV8xNDg1X18xNDg1X18xNDg1BV8xMDA4BV8xMDI0BV8xMDI1BV8xMDI2BV8xMDI3BV8xMDI4BV8xMDI5BV8xMDMxBV8xMDMyBV8xMDM0BV8xMDM1BV8xMDM2BV8xMDM3BV8xMDM4BV8xMDM5BV8xNDg1BV8xNTA5BV8xNTE3BV8xNTE4BF85ODYEXzU0MARfNTM5BF83ODYIXzUzMS4wMDEMX3VuaUZCQjMuMDAxCF81MzEuMDAyCF81MzEuMDAzCF84NzUuMDAxCF84NzUuMDAyC190d29kb3RzdGFoBV8xMDMwBV8xMDMzBV8xMDQwBV8xMDIzA2JzbQdhbHJobWFuB2FscmFoZW0MZG90YW1pZGRsZWFyAAEAAf//AA8AAQACAA4AAAAAAAABSgACADQAAQLnAAEC6ATDAAIExATEAAEExQTLAAIEzgTSAAIE0wTVAAEFLQUxAAEFMwU0AAEFNwU5AAEFOwU+AAEFRwVHAAEFSgVNAAEFTwVPAAEFUQVRAAEFVAVVAAEFWAVaAAEFZgVmAAEFaAVoAAEFagVqAAEFcAVwAAIFcQVxAAEFcwV0AAMFdQV1AAEFdgV+AAMFgAWIAAMFiQWJAAEFigWMAAMFjQWNAAEFjgWQAAMFkQWRAAEFkgWUAAMFlQWVAAEFlgWYAAMFmQWZAAEFmgWeAAMFnwWlAAEFpgWmAAMFpwWnAAEFqAXeAAMF4AXjAAEF9AX0AAEF+AX6AAEF/QX+AAEGAAYEAAEGBwYIAAEGFAYVAAEGHwYvAAEGMQYyAAEGOQY6AAEGPgY+AAEGQgZCAAEGRAZNAAEAAQAEAAAAFAAAADgAAABSAAAA0AABABAFfgWABYIFhQWOBY8FmgWbBa4FvAXABcMFxgXSBdkF2gABAAsFfgWCBY4FjwWaBZsFrgW8BcAFwwXIAAEAPQVzBXQFdgV3BXgFeQV6BXsFfAV9BYEFgwWEBYYFhwWIBYoFiwWMBZAFkgWTBZQFlgWXBZgFnAWdBZ4FpgWoBakFqgWrBawFrQWvBbkFugW7Bb0FvgW/BcEFwgXFBcgFygXLBcwFzQXPBdAF0QXUBdcF2AXbBdwF3QXeAAEAMAVzBXQFdgV3BXgFeQV6BXsFfAV9BYQFhgWHBYgFigWLBYwFkAWTBZQFlgWXBZgFnAWdBZ4FpgWpBaoFqwWvBbkFugW7Bb0FvgW/BcEFwgXFBcgFygXMBc0FzwXRBdQF3gAAAAEAAAAKAEgAbgADREZMVAAwYXJhYgAUbGF0bgAwACAABEZBUiAAIEtTSCAAIFNORCAAIFVSRCAAIAAEAAAAAP//AAIAAAABAAJtYXJrAA5ta21rABoAAAAEAAAAAQACAAMAAAAEAAQABQAGAAcACAASHBoc5jkiO3w8ij1EQA4ABAAAAAEACAABAAwATAAEAV4B8AABAB4FcwV0BXYFdwV4BXkFegV7BXwFfQV+BYAFggWDBYQFhQWHBYgFiwWMBY8FkAWTBZQFlwWYBZsFngWoBa0AAgAtAAMABQAAAAcACAADAAoACwAFAA0ADgAHABAAEQAJABMAFAALABYAFgANABgAHQAOAB8A6wAUAO0A9ADhAPcBmgDpAZ8BvQGNAb8BwQGsAcMBxAGvAcYBygGxAcwBzwG2AdEB0QG6AdMB1gG7AdgB2AG/AdoB3AHAAeAB4wHDAeUCBAHHAgYCPgHnAkUCdAIgAncCjAJQAo4CxgJmAsgC3QKfAt8C3wK1AuIC5wK2BMQExAK8BWYFZgK9BWoFagK+BYkFiQK/BY0FjQLABZEFkQLBBZkFmQLCBZ8FpQLDBacFpwLKBfQF9ALLBfgF+QLMBgcGCALOBhQGFQLQBjEGMgLSBj4GPgLUBkoGTALVAB4AAD+UAAA/mgAAP6AAAD+mAAA/rAAAP7IAAD+4AAA/vgAAP8QAAD/KAAE7YAACAHoAATtmAAMAgAAAP9AAAjtsAAA/1gAAP9wAAD/6AAA/4gABO2wAAD/oAAA/7gAAP/QAAD/6AABAAAABO2wAAEAGAAMAhgADAIwAAQBGAC0AAQBCAeUAAQBDAgoAAQBoASgC2AAAAAAW2gAAAAAAABbgAAAAAAAAFuAAAAAAAAAW2gAAAAAAABbgAAAAAAAAFtoAAAAAAAAWwgAAAAAAABbaAAAAAAAAFuAAAAAAAAAW2gAAAAAAABbgAAAAAAAAFtoAAAAAAAAW4AAAAAAAABbaAAAAAAAAFuAAABbIAAAW2gAAFs4AAAAAAAAW1AAAFuAAAAAAAAAW2gAAAAAAABbgAAAAAAAAFuYW7AAAAAAW8hb4AAAAABiEGIoAAAAAGbYZ5gAAAAAW5hbsAAAAABbyFvgAAAAAGIQYigAAAAAZthnmAAAAABbmFuwAAAAAFvIW+AAAAAAZnhmkAAAAABmSGZgAAAAAFuYW7AAAAAAW8hb4AAAAABiEGIoAAAAAGbYZ5gAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZkhmYAAAAABiEGIoAAAAAGbYZ5gAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZthnmAAAAABbmFuwAAAAAFvIW+AAAAAAZnhmkAAAAABm2GeYAAAAAFuYW7AAAAAAW8hb4AAAAABmeGaQAAAAAGZIZmAAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZthnmAAAAABbmFuwAAAAAFvIW+AAAAAAZnhmkAAAAABm2GeYAAAAAFuYW7AAAAAAW8hb4AAAAABmeGaQAAAAAGZIZmAAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZkhmYAAAAABbmFuwAAAAAFvIW+AAAAAAZzhnUAAAAABnCGcgAAAAAFuYW7AAAAAAW8hb4AAAAABiEGIoAAAAAGbYZ5gAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZkhmYAAAAABbmFuwAAAAAFvIW+AAAAAAZnhmkAAAAABmSGZgAAAAAFuYW7AAAAAAW8hb4AAAAABmeGaQAAAAAGZIZmAAAAAAW5hbsAAAAABbyFvgAAAAAGZ4ZpAAAAAAZkhmYAAAAABbmFuwAAAAAFvIW+AAAAAAZnhmkAAAAABmSGZgAAAAAFuYW7AAAAAAW8hb4AAAAABmeGaQAAAAAFv4XBAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAAAAYugAAAAAAABjAAAAAABjGGMwAAAAAGMYYzAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAAAAYugAAAAAAABjAAAAAABjGGMwAAAAAGMYYzAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAAAAYugAAAAAAABjAAAAAABjGGMwAAAAAGMYYzAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAAAAYugAAAAAAABjAAAAAABjGGMwAAAAAGMYYzAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAAAAYugAAAAAAABjAAAAAABjGGMwAAAAAGMYYzAAAAAAAABi6AAAAAAAAGMAAAAAAGMYYzAAAAAAYxhjMAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAFxYXHAAAAAAXIhcoAAAAABcWFxwAAAAAFyIXKAAAAAAXFhccAAAAABciFygAAAAAFwoXEAAAAAAXIhcoAAAAABcWFxwAAAAAFyIXKAAAAAAXFhccAAAAABciFygAAAAAFxYXHAAAAAAXIhcoAAAAABcWFxwAAAAAFyIXKAAAAAAXFhccAAAAABciFygAAAAAFxYXHAAAAAAXIhcoAAAAABcWFxwAAAAAFyIXKAAAAAAXFhccAAAAABciFygAAAAAFxYXHAAAAAAXIhcoAAAAABcKFxAAAAAAFyIXKAAAAAAXFhccAAAAABciFygAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAFy4XNAAAAAAXLhc0AAAAABcuFzQAAAAAGNIY2AAAAAAY0hjYAAAAABjeGOQAAAAAGN4Y5AAAAAAY0hjYAAAAABjSGNgAAAAAGN4Y5AAAAAAY3hjkAAAAABjSGNgAAAAAGNIY2AAAAAAY3hjkAAAAABjeGOQAAAAAGNIY2AAAAAAY0hjYAAAAABjeGOQAAAAAGN4Y5AAAAAAY0hjYAAAAABjSGNgAAAAAGN4Y5AAAAAAY3hjkAAAAABjSGNgAAAAAGNIY2AAAAAAY3hjkAAAAABjeGOQAAAAAFzoXQAAAAAAXOhdAAAAAABdGF0wAAAAAF0YXTAAAAAAXOhdAAAAAABc6F0AAAAAAF0YXTAAAAAAXRhdMAAAAABc6F0AAAAAAFzoXQAAAAAAXRhdMAAAAABdGF0wAAAAAFzoXQAAAAAAXOhdAAAAAABdGF0wAAAAAF0YXTAAAAAAXOhdAAAAAABc6F0AAAAAAF0YXTAAAAAAXRhdMAAAAABdSF1gAAAAAF1IXWAAAAAAXZBdeAAAAABdkF2oAAAAAF1IXWAAAAAAXUhdYAAAAABdkF14AAAAAF2QXagAAAAAXUhdYAAAAABdSF1gAAAAAF2QXXgAAAAAXZBdqAAAAABdSF1gAAAAAF1IXWAAAAAAXZBdeAAAAABdkF2oAAAAAAAAYEgAAAAAAABgYAAAAABgGGAwAAAAAGCoYMAAAAAAAABgSAAAAAAAAGBgAAAAAGAYYDAAAAAAYKhgwAAAAAAAAGBIAAAAAAAAYGAAAAAAYBhgMAAAAABgqGDAAAAAAAAAYEgAAAAAAABgYAAAAABgGGAwAAAAAGCoYMAAAAAAZhhmMAAAAABg2GDwAAAAAGEIYSAAAAAAZJhksAAAAABmGGYwAAAAAGDYYPAAAAAAYQhhIAAAAABmqGbAAAAAAGYYZjAAAAAAYNhg8AAAAABhCGEgAAAAAGSYZLAAAAAAZhhmMAAAAABg2GDwAAAAAGEIYSAAAAAAZJhksAAAAABmGGYwAAAAAGDYYPAAAAAAYQhhIAAAAABkmGSwAAAAAGYYZjAAAAAAYNhg8AAAAABhCGEgAAAAAGSYZLAAAAAAZhhmMAAAAABg2GDwAAAAAGEIYSAAAAAAZqhmwAAAAABmGGYwAAAAAGDYYPAAAAAAYQhhIAAAAABmqGbAAAAAAGJYXcAAAAAAYQhhIAAAAABkmGSwAAAAAGJYXdgAAAAAYlhdwAAAAABiWF3YAAAAAGEIYSAAAAAAZJhksAAAAABiWF3AAAAAAGJYXdgAAAAAYlhdwAAAAABiWF3YAAAAAGJYXcAAAAAAYlhd2AAAAABhCGEgAAAAAGSYZLAAAAAAXfBeCAAAAABeIF44AAAAAGEIAAAAAAAAYQgAAAAAAABeUAAAAAAAAF5QAAAAAAAAYQgAAAAAAABhCAAAAAAAAF5QAAAAAAAAXlAAAAAAAABhCAAAAAAAAGEIAAAAAAAAXlAAAAAAAABeUAAAAAAAAGEIAAAAAAAAYQgAAAAAAABeUAAAAAAAAF5QAAAAAAAAYQgAAAAAAABhCAAAAAAAAF5QAAAAAAAAXlAAAAAAAABhCAAAAAAAAGEIAAAAAAAAXlAAAAAAAABeUAAAAAAAAGEIAAAAAAAAYQgAAAAAAABeUAAAAAAAAF5QAAAAAAAAYQgAAAAAAABhCAAAAAAAAF5QAAAAAAAAXlAAAAAAAABhCAAAAAAAAGEIAAAAAAAAXlAAAAAAAABeUAAAAAAAAGEIAAAAAAAAYQgAAAAAAABeUAAAAAAAAF5QAAAAAAAAYQgAAAAAAABhCAAAAAAAAF3wXggAAAAAXiBeOAAAAABhCAAAAAAAAGEIAAAAAAAAXfBeCAAAAABeIF44AAAAAGEIAAAAAAAAYQgAAAAAAABd8F4IAAAAAF4gXjgAAAAAXlAAAAAAAABeUAAAAAAAAGEIAAAAAAAAYQgAAAAAAABd8F4IAAAAAF4gXjgAAAAAYQgAAAAAAABhCAAAAAAAAF5QAAAAAAAAXlAAAAAAAABhCAAAAAAAAGEIAAAAAAAAXlAAAAAAAABeUAAAAAAAAGEIAAAAAAAAYQgAAAAAAABiWGJAAAAAAGJYYnAAAAAAYohioAAAAABiiGKgAAAAAGK4YtAAAAAAYrhi0AAAAABiWGJAAAAAAGJYYkAAAAAAYlhicAAAAABiiGKgAAAAAGK4YtAAAAAAYlhiQAAAAABiWGJAAAAAAGJYYnAAAAAAYohioAAAAABiuGLQAAAAAGJYYkAAAAAAYlhiQAAAAABiWGJwAAAAAGKIYqAAAAAAYrhi0AAAAABiWGJAAAAAAGJYYnAAAAAAYohioAAAAABiWGJAAAAAAGJYYnAAAAAAYohioAAAAABiuGLQAAAAAGTIZOAAAAAAYThhUAAAAABhaGGAAAAAAGGYYbAAAAAAZMhk4AAAAABhOGFQAAAAAGFoYYAAAAAAYZhhsAAAAABiWGH4AAAAAGJYYfgAAAAAYhBiKAAAAABm2GeYAAAAAGJYYfgAAAAAYlhh+AAAAABiEGIoAAAAAGbYZ5gAAAAAYlhh+AAAAABiEGIoAAAAAGbYZ5gAAAAAYlhh+AAAAABiWGH4AAAAAGJYYfgAAAAAYlhh+AAAAABiWGH4AAAAAGIQYigAAAAAZthnmAAAAABiWGH4AAAAAGJYYfgAAAAAYhBiKAAAAABm2GeYAAAAAAAAYAAAAAAAAABeaAAAAAAAAF6wAAAAAAAAYAAAAAAAAABeaAAAAAAAAGAAAAAAAAAAXvgAAAAAAABegAAAAAAAAGeYAAAAAAAAYAAAAAAAAABe+AAAAAAAAF6AAAAAAAAAZ5gAAAAAAABemAAAAAAAAF6YAAAAAAAAXrAAAAAAAABesAAAAAAAAF6YAAAAAAAAXpgAAAAAAABesAAAAAAAAF6wAAAAAAAAXrAAAAAAAABgAAAAAAAAAF7IAAAAAAAAXuAAAAAAAABe+AAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGeAAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAAABnaAAAAAAAAGdoAAAAAAAAZ2gAAAAAX7hf6AAAAABf0F/oAAAAAF+4X+gAAAAAX9Bf6AAAAABfuF/oAAAAAF/QX+gAAAAAZnhmkAAAAABmSGZgAAAAAF+4X+gAAAAAX9Bf6AAAAABiEGIoAAAAAGbYZ5gAAAAAX7hf6AAAAABf0F/oAAAAAGZ4ZpAAAAAAZkhmYAAAAABfuF/oAAAAAF/QX+gAAAAAZnhmkAAAAABmSGZgAAAAAF+4X+gAAAAAX9Bf6AAAAABmeGaQAAAAAGZIZmAAAAAAX7hf6AAAAABf0F/oAAAAAGZ4ZpAAAAAAZkhmYAAAAABfuF/oAAAAAF/QX+gAAAAAZnhmkAAAAABmSGZgAAAAAF+4X+gAAAAAX9Bf6AAAAABmeGaQAAAAAGbYZ5gAAAAAX7hf6AAAAABf0F/oAAAAAGZ4ZpAAAAAAZthnmAAAAABfuF/oAAAAAF/QX+gAAAAAZnhmkAAAAABm2GeYAAAAAF+4X+gAAAAAX9Bf6AAAAABmeGaQAAAAAGbYZ5gAAAAAX7hf6AAAAABf0F/oAAAAAGZ4ZpAAAAAAZthnmAAAAABfuF/oAAAAAF/QX+gAAAAAYhBiKAAAAABm2GeYAAAAAF+4X+gAAAAAX9Bf6AAAAABmeGaQAAAAAGZIZmAAAAAAX7hf6AAAAABf0F/oAAAAAAAAXygAAAAAAABfEAAAAAAAAF8oAAAAAAAAX0AAAAAAAABfWAAAAAAAAF9wAAAAAGZ4ZpAAAAAAZthnmAAAAAAAAF9YAAAAAAAAX3AAAAAAZnhmkAAAAABm2GeYAAAAAAAAZ2gAAAAAAABnaF+IAAAAAGdoX6AAAAAAZ2gAAAAAX7hf6AAAAABf0F/oAAAAAGIQYigAAAAAZthnmAAAAAAAAGAAAAAAAGNIY2AAAAAAY0hjYAAAAABjeGOQAAAAAGN4Y5AAAAAAAABgSAAAAAAAAGBgAAAAAGAYYDAAAAAAYKhgwAAAAAAAAGBIAAAAAAAAYGAAAAAAYHhgkAAAAABgqGDAAAAAAAAAYEgAAAAAAABgYAAAAABgeGCQAAAAAGCoYMAAAAAAZhhmMAAAAABg2GDwAAAAAGEIYSAAAAAAZJhksAAAAABmGGYwAAAAAGDYYPAAAAAAYQhhIAAAAABkmGSwAAAAAGTIZOAAAAAAYThhUAAAAABhaGGAAAAAAGGYYbAAAAAAZMhk4AAAAABhOGFQAAAAAGFoYYAAAAAAYZhhsAAAAABiWGH4AAAAAGJYYfgAAAAAZnhmkAAAAABmSGZgAAAAAGJYYfgAAAAAYlhh+AAAAABhyGHgAAAAAGbYZvAAAAAAYlhh+AAAAABiWGH4AAAAAGIQYigAAAAAZthm8AAAAABiWGJAAAAAAGJYYnAAAAAAYohioAAAAABiuGLQAAAAAGNIY2AAAAAAY0hjYAAAAABjeGOQAAAAAGN4Y5AAAAAAY0hjYAAAAABjSGNgAAAAAGN4Y5AAAAAAY3hjkAAAAAAAAGLoAAAAAAAAYwAAAAAAYxhjMAAAAABjGGMwAAAAAGNIY2AAAAAAY0hjYAAAAABjeGOQAAAAAGN4Y5AAAAAAY0hjYAAAAABjSGNgAAAAAGN4Y5AAAAAAY3hjkAAAAABjqGPAY9gAAAAAAAAAAGPwAAAAAGQIAAAAAAAAZCAAAAAAAABkOAAAAAAAAGRQAAAAAAAAZGgAAAAAAABmAAAAAAAAAAAAAABkgAAAAAAAAGSYZLAAAAAAZMhk4GT4AAAAAAAAZRAAAAAAAAAAAGUoAAAAAGVAAAAAAAAAZVgAAAAAAABlcAAAAAAAAGWIAAAAAAAAZaAAAAAAAABluAAAAAAAAGXQAAAAAAAAZegAAAAAAABmAAAAAAAAAAAAAABmGGYwAAAAAGZIZmAAAAAAZnhmkAAAAABmqGbAAAAAAGbYZvAAAAAAZwhnIAAAAABnOGdQAAAAAAAAZ2gAAAAAAABngAAAAAAAAGeYAAAAAGewZ8gAAAAAZ+Bn+AAAAABoEGgoAAQCT/9AAAQEtAoIAAQBDAwQAAQEUAoIAAQB//9AAAQCm/9AAAQF6/+EAAQFtARUAAQGY/+EAAQF3ARUAAQCo/+EAAQDEAYMAAQDU/+sAAQDfAZYAAQDR/+sAAQDcAZYAAQDX/+sAAQDjAZYAAQB0/ywAAQDNAVkAAQME/+EAAQLZAYsAAQG2/+EAAQGLAYsAAQGI/+EAAQIHAYsAAQGpAZUAAQFg/+EAAQGfAZUAAQGYAVgAAQGYAWIAAQEI/+EAAQDnAaEAAQFu/+EAAQFnAaEAAQHC/+EAAQDtAaEAAQDMALsAAQEoAdEAAQCvAdEAAQD8AaEAAQDPAaEAAQDrAO0AAQDjAGsAAQDyAUYAAQDUAGsAAQEAAUYAAQDSAGsAAQCpAjMAAQCpAj0AAQES/vQAAQEm/vQAAQCUAEoAAQDAAaEAAQDe/+EAAQDXAYIAAQDlAeIAAQD7AYIAAQDm/+EAAQDfAYIAAQEQ/+EAAQDbAYIAAQJ0/+EAAQJ7AYMAAQDF/+EAAQDMAXoAAQFT/+EAAQEYAWkAAQDU/+EAAQDSAWkAAQDo/+EAAQEBAWkAAQCa/+EAAQCZAQsAAQEWALQAAQCg/+EAAQCfAQsAAQGyAp0AAQEM/u8AAQGeAp0AAQB+/+EAAQBaAp0AAQBz/+EAAQBkAp0AAQFWAYYAAQFWAWgAAQFh//gAAQEqAW0AAQLS/+EAAQLPARMAAQFM/+EAAQFnARMAAQP2/+EAAQPQAdQAAQBcAoIAAQB0/08AAQBmAnYAAQBYAlEAAQBdArIAAQBSAv4AAQBlArsAAQQf/9AAAQDj/+EAAQC9AdQAAQEl/+EAAQDtAWkAAQBWAowAAQB5Ao4AAQBr/3oAAQBhAo4AAQBYAlsAAQBVA8kAAQBIA8kAAQBZA7UAAQBNA8kAAQBXA8kAAQA/A8kAAQBkAlQAAQKI//UAAQJrAeUAAQCn/+EAAQDDAYMAAQC+/+EAAQDHAQsAAQDT/+EAAQC9AZgAAQCM/+EAAQChASYAAQDs/+EAAQEXAYMAAQEO/+EAAQENAQsAAQEAAVoAAQEAAWQAAQCLAYMAAQgk/+YAAQg/ARYAAQDI/u8AAQDSALQAAQKVAGgAAQKeAZIABAAAAAEACAABAAwAQgACAEwAsgABABkFcwV0BXYFdwV4BXkFegV7BXwFfQV+BYIFhAWHBYgFiwWMBY8FkAWTBZQFlwWYBZsFngACAAEGAQYEAAAAGQAAJJ4AACSkAAAkqgAAJLAAACS2AAAkvAAAJMIAACTIAAAkzgAAJNQAASBqAAEgcAAAJNoAACTgAAAk5gAAJQQAACTsAAEgdgAAJPIAACT4AAAk/gAAJQQAACUKAAEgdgAAJRAABA2oFlQbuBuUDXIWVBu4G5QABAAAAAEACAABHEgADAACHMgArAACABoAAQLnAAAExATEAucE0wTVAugFLQUxAusFMwU0AvAFNwU5AvIFOwU+AvUFVAVVAvkFZgVmAvsFaAVoAvwFagVqAv0FdQV1Av4FlQWVAv8F4AXjAwAF9AX0AwQF+AX6AwUF/QX+AwgGAAYCAwoGBwYIAw0GFAYVAw8GKAYvAxEGMQYyAxkGOQY6AxsGPgY+Ax0GQgZCAx4GRAZNAx8DKRoOGhQMpgAADOgVdg02Gs4NNhrODKwVjgyyFXYMuBrODL4VjgzoDMQNNgzKDPoM0AzWFXYM3BrODOIVjgzoDO4NNgz0DPoNAA0GFXYNDBrODRIVjg0YFXYNHhWODSQazg08FXYNKg0wDTYazg08FXYNPBrODUIVjg6eDowOqg6YFooYyhaWGrAOng4UDqoOIBaKFDgWlhQ+Dp4NSA6qDU4abg1UGmINWg6eDWAOqg1mFooNbBaWDXIOng14DqoNfhpuDYQaYg2KFooYyhaWGrAOLA6MDjgOmBYGGnQWDBqwDiwNkA44DZAWBg2WFgwWnA2cDowNog6YDagadA2uGmgODg6MDhoOmBYeGnQWJBqwDbQOjA26DpgZ6hp0DcAasA3GDowNzA6YDdIadA3YGmgN3g6MDeQOmA3qGnQN8BpoDp4N9g6qDfwawg4CGrYOCA4ODhQOGg4gDiYUOBYkFD4Ong4yDqoOPhpuDkQaYg5QDiwOMg44Dj4WBg5EDkoOUA5WDlwOYg5oGI4YlBiaGKAOng5uDqoOdBpuDnoaYg6ADoYOjA6SDpgVrBp0FbIaaA6eDqQOqg6wGm4Otg68DsIPOhkkD0AZMA9MD2oPTA9qDzoZJA9AGTAPTA7OD0wOzg86GSQPQBkwD0wOyA9MDsgPHBkkDyIZMA8oDs4PKA7ODzoZJA9AGTAPTA7UD0wO1A86GSQPQBkwD0wO2g9MDtoPOhkkD0AZMA9MGTwPTBk8DuAZJA7mGTAO7Bk8DuwZPA7yGSQO+BkwDv4ZPA7+GTwPWBkkD14ZMA9kGTwPZBk8DwQZJA8KGTAPEBk8DxAZPA86GSQPQBkwD0wPFg9MDxYPHBkkDyIZMA8oGTwPKBk8DzoZJA9AGTAPTA8uD0wPLg86GSQPQBkwD0wPNA9MDzQPOhkkD0AZMA9MD0YPTA9SD1gZJA9eGTAPZA9qD2QPahAGD9wQEg/oD4gP3A9wD+gPdg/cD3wP6A/uGqQP+g/oD4IP3A+ID+gQBg+OEBIPlBAGD5oQEg+aEAYPphASD6wPoA+mD/oPrA+yD9wPuA/oD74P3A/ED+gPyg/cD9AP6A/WD9wP4g/oD+4P9A/6EAAQBhAMEBIQGBBgEH4QYBB+EDwQfhA8EH4QHhB+EB4QfhAkEH4QJBB+EGAQKhBgECoQYBBCEGAQQhBgEDAQYBA2EDwQQhA8EEIQSBB+EEgQfhBOEH4QThB+EFQQfhBUEH4QWhB+EFoQfhBgEH4QYBB+EGYQfhBmEH4QbBB+EGwQfhByEH4QchB+EHgQfhB4EH4QhBCKEIQQihCcGVQQnBlUEKIZYBCiGWAQkBCoEJAQqBCWEK4QlhCuEJwQuhCcELoQohDGEKIQxhC0GVQQtBlUEMAZYBDAGWAQtBCoELQQqBDAEK4QwBCuELQQuhC0ELoQwBDGEMAQxhDMEPAQzBDwENgQ9hDYEPYQzBDSEMwQ0hDYEN4Q2BDeEOQQ8BDkEPAQ6hD2EOoQ9hD8EPAQ/BDwEQgQ9hEIEPYQ/BECEPwRAhEIEQ4RCBEOERQRUBEUEVARGhFiESARYhEmEVARJhFQESwRYhEyEWIROBFQETgRUBE+EWIRRBFiEUoRUBFKEVARVhFiEVwRYhFoGggRbhfOEXQXnhF6F+YRgBoIEYYXzhGMF54RkhfmEZgaCBGeF84RpBeeEbAX5hGYGggRnhfOEaQRqhGwEbYRvBpcEcISFhHIFOAaGhogEeAaXBHsEhYR+BTgEf4apBpWGlwYChIWGBYU4BgiGiAaVhHmGAoR8hgWElgYIhJkEbwR5hHCEfIRyBJYGhoSZBpWEc4YChHUGBYSfBgiEdoR4BHmEewR8hH4ElgR/hIEEgoaXBIQEhYSHBTgEiIapBIoGNwYFhTgGCIaIBIoGNwSRhjcEkwY3BJSFOASXhogEi4Y3BI0GNwSOhjcEkAY3BJGFDISTBQyElISWBJeEmQTJBNUEzATYBKmFOASrBTgEvQTchKaE3ISphTgEqwU4BKCE3ISghNyEmoU4BJwFOAS9BJ2EpoSdhKmEnwSrBJ8EoITchKCE3ISiBTgEogU4BKOE3ISjhNyEpQU4BKUFOAS9BKgEpoSoBKmGBwSrBgcE34TchN+E3ISshTgErIU4BN+E3ITfhNyErIU4BKyFOASuBNyErgTchK+FOASvhTgEsQSyhLQEtYS3BLiEugS7hL0E3IS9BNyEvoU4BL6FOATABNUEwYTYBMeFOATHhTgEwwTVBMSE2ATGBTgEx4U4BMkEyoTMBM2E34TPBN+EzwTihNCE4oTSBNOE1QTWhNgE2YU4BNmFOATbBNyE2wTchN4FOATeBTgE34ThBN+E4QTihOQE4oTkBjWGNwY+hkAGNYY3BjiGOgY4hjoG1IbWBjuGPQY7hj0GPoZABOWGNwTlhjcE5YY3BOcGOgTohj0E6gZABOuGNwTrhjcE7QY3BO6GOgTwBtYE8YY9BPMGQAT0hjcE9IY3BPYGNwT3hjoE+QbWBPqGPQT8BkAGNYT9hjWE/YY4hP8G1IUAhQIFA4Y+hQUGNYY3BjWGNwY4hjoGO4Y9Bj6GQAaMho4GF4YOhhqGEYYdhhSFBoaOBQgGDoUJhhGFCwYUhiCGNwYghjcFFYYyhRcGrAYghQyGIIUMhRWFDgUXBQ+FEQY3BaKGMoWlhqwFEQY3BRKGNwUShjcGIIUUBiCFFAUVhaQFFwWnBRiGNwUYhjcFooUaBaWFG4XdBd6HWIUhhR0FHoUwhTgFJ4XehSAFIYXdBd6FIwVChSSFLAUmBS2FJ4XehSkFQoUqhSwFZoUthS8FM4UvBTOFMIU4BTCFOAUyBTOFMgUzhTUFOAU1BTgFNoU4BTmF3oU7BTyFPgU/hUEFQoVQBdKFUAXShVAF0oVQBdKFRAXShUQF0oVFhdKFRYXShUcF0oVHBdKFSIXShUoF0oVLhdKFTQXShr+GwobBBsKFUAVOhVAF0oVQBdKFUYXShVGF0oVTBdKFUwXShVSF0oVUhdKFVgXShVYF0oVXhdKFV4XShdQF1YWwBdiFWQXVhVqF2IVfBV2FXwVghVwFY4VfBV2FXwVghWIFY4XUBW+FsAVyhpuGJQaYhigFcQXVhXEF2IVlBjKFZoasBWgF1YVphdiFawYlBWyGKAVxBW+FcQVyhXQGJQV1higFbgVvhXEFcoV0BiUFdYYoBXcF1YV4hdiFegV7hX0GKAXUBdWFsAXYhpuGJQaYhigFfoXVhYAF2IWBhiUFgwXMhYSF1YWGBdiFh4YlBYkFzIWKhdWFjAXYhcCGJQXCBcyFjYXVhY8F2IWQhiUFkgXMhdQFk4WwBZUGm4WWhaWFmAWZhZsFnIWeBdQFn4WwBaEFooWkBaWFpwXUBaiFsAWqBpuFq4aYha0F1AWuhbAFsYWzBbkFtIW2BbeFuQW6hbwFvYXFBb8FyAXAhiUFwgXMhcOFxQXGhcgFyYYlBcsFzIAABc4Fz4XShc+F0oXPhdKF0QXShdQF1YXXBdiF2gYyhduGrAXdBd6F4AZVBeAGVQXhhlgF4YZYBeMGggXkhfOF5gXnhekF+YXqhoIF7AXzhe2F9oXvBfmF8IaCBfIF84X1BfaF+AX5hpWF+wYChfyGBYX+BgiF/4aVhgEGAoYEBgWGBwYIhgoGC4aOBg0GDoYQBhGGEwYUhoyGFgYXhhkGGoYcBh2GHwYghiIGIIYiBiOGJQYmhigGKYY3BimGNwYrBiyGLgasBi+GNwYvhjcGMQYyhjQGrAY1hjcGNYY3BjiGOgY7hj0GPoZABkGGVQZBhlUGQwZYBkMGWAZEhlUGRIZVBkYGWAZGBlgGR4ZJBkqGTAZNhk8GTYZPBlCGVQZQhlUGUgZYBlIGWAZThlUGU4ZVBlaGWAZWhlgGWYZbBmQGZYZchl4GZAZfhmEGZYZihmWGZAZlhmQGZYZkBmWGZAZlhmQGZYZkBmWHYAdhhmcG1gZohmoGa4ZtBm6AAAZwAAAAAAZ2BnGAAAAABnMGdIAAAAAGdgZ3gAAAAAZ5BnqAAAAABnwGfYAAAAAGfwAABn8GgIaCBoOGhQaGhogGiYaLBoyGjgAABo+GkQAABpKAAAbUhtYGlAAACTEAAAaVhpcGmIaaBpuGnQaegAAAAAagBqGAAAajAAAGpIAABqYAAAanhqkGqoasBq2GrwawhrIGvIazhtSG1ga1BtMGtobTBryGuAa5htMGuwbTBryGvga/hsKGwQbCgAAGxAAABsWGxwbIgAAGygAABsuGzQAABs6G0wbQBtMG0YbTBtSG1gbXhtkG2obcBt2G3wbggAAAAEAOQLrAAEAQAJQAAEAcQOOAAEAbQOOAAEANQMAAAEAi/8cAAEAn/8cAAEArf8LAAEAdgOUAAEAYQOZAAEARgMOAAEAegLQAAEAg/8NAAEAqv8NAAEATQJfAAEAmf8BAAEAewMwAAEAdwMwAAEAYAK4AAEAegNUAAEAUQLRAAEAdgNUAAEAQQL8AAEAuv+cAAEAdgLQAAEAewLuAAEAywLsAAEBhf71AAEBo/71AAEAyf71AAEAsv71AAEBh/7RAAEBpf7RAAEArf7RAAEAmf7RAAEBh/7vAAEBpf7vAAEAy/7vAAEAtP7vAAEBdv+IAAEAh/+IAAEBYwH9AAEBbQH9AAEAvQHzAAEAuQJrAAEBfgIpAAEBiAIpAAEAnAKXAAEBYQJIAAEBawJIAAEAuwI+AAEAtwK2AAEBXwIWAAEBaQIWAAEAuQIMAAEAtQKEAAEBev8WAAEBmP8HAAEBDv8HAAEA7P8HAAEBagIVAAEBe/8RAAEBdAIVAAEBmf8RAAEAnAILAAEBYwIBAAEBhP7mAAEBbQIBAAEBov7mAAEAyP7mAAEAuQJvAAEAsf7mAAEBagIBAAEBe/8bAAEBdAIBAAEBmf8bAAEBfP8EAAEBmv8EAAEAwP8EAAEAqf8EAAEBawIlAAEBev+cAAEBdQIlAAEBmP+cAAEBbQHUAAEBfP7yAAEBdwHUAAEBmv7yAAEAwP7yAAEAxAIGAAEAqv7yAAEBbv8GAAEBbP8MAAEBYv8yAAEBbv7oAAEBTAJ5AAEBTAJbAAEBIAJgAAEBSgK5AAEBSgKbAAEBHgKgAAEBUwKGAAEBUwJoAAEBJwJtAAEBa/79AAEBUwJyAAEBUwJUAAEBJwJZAAEBZ/84AAEBWv7SAAEBVgJPAAEBVgIxAAEBYf6hAAEBKwJAAAEBpf7TAAEBTAJyAAEBTAJUAAEBIAJZAAEBYv8oAAEA4AKCAAEA1wNyAAEA3gNyAAEA0gKCAAEA2QKCAAEA0v8lAAEA2P8lAAEA1/+IAAEA7QKqAAEA0v8bAAEA2P8bAAEA2QKWAAEA4AKWAAEA0gJ+AAEA2QJ+AAEAzgKXAAEA1QKXAAEA2wJ+AAEA0P+cAAEA4gJ+AAEA1v+cAAEA8AKqAAEA4f7bAAEA9AKqAAEA5P7bAAEA2wJLAAEA0/8OAAEA4gJLAAEA2f8OAAEA3gJtAAEAywJpAAEAuf7OAAEAdv49AAEAbP4sAAEAygJFAAEAdf5cAAEAwwJFAAEAygJZAAEAvwJaAAEAzAJBAAEAyQIaAAEAwQKMAAEAxAI2AAEAyQKoAAEAxwMKAAEAdP7+AAEBCwIaAAEAtv7+AAECzAH/AAEBZAH/AAECxwHSAAEBZgHSAAEC0/8RAAEBTf8RAAECzAITAAEC3f71AAEBZAITAAEBV/71AAEC0QJKAAEDBf8bAAEBgwJKAAEBt/8bAAEC1gKLAAEBiAKLAAEDBP+cAAEBtv+cAAEC1gJ3AAEDBf8RAAEBiAJ3AAEBt/8RAAEB/wJKAAEBoQJUAAEBlwJUAAECBAKLAAEBpgKVAAEBnAKVAAECBAJ3AAEBpgKBAAEBnAKBAAEB/QJ3AAEBiP+cAAEBnwKBAAEBlQKBAAEBYP+cAAEA5QKXAAEA+wI3AAEA1wI3AAEA2wI3AAEA4gLiAAEA+AKCAAEA1AKCAAEA2AKCAAEA4gLOAAEA+AJuAAEA1AJuAAEA3/8RAAEA2AJuAAEBEf8RAAECaALRAAECeAJvAAEAyQJmAAECk/8JAAECf/71AAEA7v71AAECaALlAAECif8lAAECeAKDAAECdf8RAAEAyQJ6AAEAugKYAAEA1P8RAAECXQLmAAECbQKEAAEBUv+cAAEAvgJ7AAEArwKZAAEBlwIDAAEBlQJEAAEBlQJOAAEBlQJYAAEBlQJiAAEBjgJEAAEBjgJOAAEAwgJmAAEAxv8RAAEAswLAAAEA5P8RAAEARgKcAAEAUAKcAAEBzf71AAEA0P71AAEBaAKcAAEAPAKcAAEBbQLYAAEASwLYAAEBjQJAAAEBzP7mAAEAbgJBAAEAbQJKAAEAUwLBAAEBbQNBAAEASwNBAAEBgwIuAAEDBv+cAAEBhQI3AAEDGP/MAAEBCAI3AAECqP/MAAEBAwI3AAECkf/MAAEBYwI/AAEAcwJaAAEA5AKNAAEBZAKNAAEA5gIwAAEBZgI6AAEARgKwAAEAUAKwAAEA5wG2AAEBE/71AAEBZwHAAAEBef71AAEBw/8bAAEAu/8dAAEAuv8dAAEA5gJsAAEBCP+cAAEBZgJ2AAEBbv+cAAEASwLiAAEBaAMKAAEBwv+cAAEAUAMKAAEBawKtAAEBz/7RAAEAXQLBAAEA0v7RAAEBpQOWAAEAVgOWAAEATAOWAAEBbQOfAAEBrwOJAAEBmwOJAAEAVwOJAAEBxwNxAAEAYQOJAAEBdwOFAAEBrwOdAAEBmwOdAAEAVwOdAAEBwwOZAAEAYQOdAAEBdwOPAAEBF/4DAAEAif71AAEBtP75AAEAzgLQAAEAmv75AAEBgv75AAEA6gJpAAEBFQJzAAEAzwJzAAEA/gJzAAEBDf4fAAEAof8RAAEAjf8RAAEBEwFhAAEBJwHIAAEBA/6AAAEAnAH3AAEAiAJvAAEBEwG0AAEAq/71AAEAl/71AAEA5QJgAAEA6f8DAAEA4wKUAAEA+/+cAAEA6wGsAAEAzAFYAAEAgQJCAAEAtgKUAAEA4QHgAAEAwgGuAAEAvf70AAEAjv77AAEBKAKQAAEArwKQAAEBJwK5AAEBK/+cAAEArgK5AAEArQOAAAEAxv+cAAEAtgKNAAEA8gKNAAEBCv+cAAEAxQKNAAEAzv+cAAEA4QHZAAEA6v+cAAEA9gJGAAEA/QJGAAEA9gJNAAEA9AISAAEA9AIcAAEA/gISAAEBCAIcAAEBef8FAAEBAAIZAAEA/gJqAAEA9QJGAAEA8AJ5AAEA/wJCAAEA/QJaAAEAygHaAAEBQgHaAAEAEgLCAAEAf/+cAAEAdgLMAAEAiP+cAAEAGwLCAAEAmP+cAAEAlQH+AAEAgQJ2AAEA3QG5AAEBSAFzAAEAxQIbAAEAwQKTAAEAkQE2AAEBE/4uAAEAigE9AAEBJ/4uAAEAvQH+AAEAuQJ2AAEAyQG5AAEBKAFzAAEAxgHzAAEAs/8dAAEAwgJrAAEAigE2AAEAyQEtAAEAvQH3AAEAgQJvAAEAkQFKAAEAvAFNAAEAxAILAAEAiAKDAAEAuAHHAAEA+gE8AAEA0gHHAAEBDgFLAAEAhQHvAAEAbgJJAAEB4f7dAAECCf7dAAEAr/6dAAEAc/6dAAEBcgE6AAEBgP7KAAEBywDqAAEBov7JAAEBL/54AAEBQ/54AAEAnwHKAAEAX/+IAAEAlQI4AAEAgv+RAAEB6v8NAAECCP75AAEAy/7RAAEAtP7RAAECBP8NAAEBRADqAAECEv75AAEA8wHJAAEA5ADuAAEBTv8DAAEA6AI5AAEBrP+cAAEAygFeAAEBP/8DAAEAqAJAAAEAhQFzAAEAewHlAAEAWwJJAAEAvQJIAAEBuv+cAAEAmQFzAAEBPf8DAAEAmQHlAAEAXgJJAAEAjf8bAAEBZf8UAAEBAgJEAAEBAgJPAAEAwf8EAAEAzADqAAEBEv7FAAEBPAF4AAEBJv7FAAEBBwIPAAEA/QKGAAEAwAJgAAEAv/+cAAECwQIUAAEBWQIUAAEA2wLOAAEA8QJuAAEAzQJuAAEA3v+cAAEA0QJuAAEA2wLKAAEA8QJqAAEA1QJqAAEA0QJqAAEA2QMVAAEA7wK1AAEBHf6qAAEAzgLCAAEA5v+cAAEAzwK1AAEBEP+cAAECif8vAAECdf8bAAEAxv8bAAEA5P8bAAECkv76AAECewJMAAECfv7mAAEAzAJMAAEAz/7mAAEAtwJhAAEA7f7mAAEA6gJVAAEBFQJVAAEBVP+cAAEAzwJVAAEA1f+cAAEA/gJVAAEA6f+cAAEBJv8RAAEBFwIoAAEBVP8RAAEA0QIoAAEA1f8RAAEBAAIoAAEA6f8RAAEBEwGgAAEBDf4pAAEAxAH3AAEAv/8bAAEAwAJvAAEAqP8bAAEBEwJyAAEAlgLJAAEAmv+cAAEAngLkAAEBEwJoAAEAnAK/AAEAoP+cAAEAngLaAAEBsgLQAAEBDP64AAEAYwLQAAEAfv+cAAEAWQLQAAEAc/+cAAEBdwLhAAEBhf+cAAECwwJGAAEBWwJGAAECywJiAAEBYwJiAAEBZwKaAAEBWv6wAAEBZwJ8AAEBQf6yAAEBOwKBAAEBOf+cAAECxQJuAAEBUwJuAAECzgH7AAEC0v+cAAEBZgH7AAEBTP+cAAEA2gDuAAEBRP8DAAEAZwBaAAEAbv6WAAEAbv9UAAEAYwFgAAEAZQJAAAEAYwHEAAEAY/+cAAEBugOPAAEAZQG4AAEAXf+iAAEArQG4AAEAqv+iAAEAyAH4AAEAyALAAAEAcAImAAEAgv7CAAEA0QILAAEAt/8eAAEA2wIeAAEA2/7kAAEA2AIfAAEA3/7pAAEArQIIAAEAuv7gAAEA5QKnAAEBbf6qAAEAzgFGAAEA7f+qAAEAugLAAAEA4/+cAAEBLgHOAAEBLv9wAAEA7AIoAAEBJv+cAAEAav+TAAEAYQJFAAEAsAPJAAEAyALKAAEBcAI7AAEBhP+cAAEAwwIGAAEAp/+cAAEAxwGOAAEAvv+cAAEAOQKZAAEA+P8SAAEAmgJlAAEAIAK+AAEAMAMZAAEATQMQAAEAtwIHAAEA0/+cAAEAoQGpAAEAjP+cAAEBFwIGAAEA7P+cAAEBDQGOAAEBDv+cAAEApv+cAAEAZQKsAAEAQAL6AAEApP8XAAEAawLHAAEAQALwAAEAWQJEAAEAzP8XAAEBAAHdAAEBAAHnAAEAwf7qAAEAg/7BAAEAcP7xAAEAewKUAAEAeP8KAAEAlP8GAAEAh/7mAAEAiAJtAAEA6gLmAAEAEgLMAAEAGwLMAAEAov+cAAEBxQLQAAEB8f+cAAEGZAHJAAEGZP+hAAEAzwGgAAEAyP64AAEFkQJLAAEFkQAjAAEAjADPAAUAAAABAAgAAQAMAIIAAgCMAbYAAgATBXMFdAAABXYFfgACBYEFggALBYQFiAANBYoFjAASBY4FkAAVBZIFlAAYBZYFmAAbBZoFngAeBaYFpgAjBagFrAAkBa4FrwApBbkFwwArBcUFxgA2BcgFyAA4BcoFzQA5Bc8F0gA9BdQF1ABBBdcF3gBCAAEAAwQwBMMFcABKAAAHVgAAB1wAAAdiAAAHaAAAB24AAAd0AAAHegAAB4AAAAeGAAAHjAABAyIAAAUsAAEDKAAAB5IAAQJQAAAFMgAAB5gAAAeeAAAFOAAAB7wAAAekAAECVgABAy4AAAeqAAAFyAAAB7AAAAe2AAAFPgAAB7wAAAfCAAECXAABAy4AAAVEAAAFSgAAB8gAAAVQAAAFVgAABVwAAAViAAAFaAAABW4AAQJiAAAFdAAABYAAAAV6AAAFgAABAmgAAAWGAAAFjAAABZIAAQJuAAAFmAAABZ4AAQJ0AAAFpAABAnoAAAWkAAAFqgAABbAAAAW2AAAFvAAABcIAAAXIAAAFzgABAoAAAAXUAAAF2gAABeYAAQKGAAECjAAABeAAAAXgAAAF5gAABewAAwAIACgAagADAD4ARAAOAFAAFAAaAAECMwIvAAEA7QJgAAEA/P+cAAQAEgAYAB4AJAAqADAANgA8AAEEGgLQAAEEH/+cAAEDGgLNAAEDQv+cAAECMwODAAECR/+cAAEA7QIjAAEA/P+eAAMADgAUABoAIAAmACwAARBeAa4AARB2/8QAAQ/UAU8AAQ/g/8QAAQ8QAW0AAQ8Z/8QABgAQAAEACgAAAAEADAAuAAEAQgDCAAEADwV+BYIFhQWOBY8FmgWbBa4FvAXABcMFxgXSBdkF2gABAAgFgAWFBY4FmgXGBdIF2QXaAA8AAAEQAAABFgAAAD4AAABEAAABHAAAAEoAAAEcAAAAUAAAAFYAAABcAAAAYgAAAGgAAABuAAAAdAAAAHoAAQBSACsAAQBPAAYAAQBO//oAAQAA/1IAAQAA/9UAAQAA/zwAAQAA/5wAAQAc/0YAAQBR/48AAQAB/8gAAQAB/8EACAASABgAHgAkACoAMAA2ADwAAQBK/2oAAQBc/3MAAQBq/38AAQBW/5MAAQAd/o8AAQCt/50AAQAG/wYAAQAG/v8ABgAQAAEACgABAAEADAAYAAEAMgBWAAEABAV+BYIFjwWbAAEACwV+BYIFjgWPBZoFmwWuBbwFwAXDBcgABAAAABIAAAAYAAAAHgAAAB4AAQAA/6cAAQAJ//4AAQBUAC0ACwAYAB4AJAAqADAANgA8AEIASABOAFQAAQAH/0QAAQAL/voAAQBm/3oAAQBc/wsAAQBc/44AAQBa/zkAAQAA/qcAAQBL/v4AAf///qAAAQAP/rkAAQAWAjMABgAQAAEACgACAAEADACGAAEApgJaAAEAOwVzBXQFdgV3BXgFeQV6BXsFfAV9BYEFhAWGBYcFiAWKBYsFjAWQBZIFkwWUBZYFlwWYBZwFnQWeBaYFqAWpBaoFqwWsBa8FuQW6BbsFvQW+Bb8FwQXCBcUFyAXKBcsFzAXNBc8F0AXRBdQF1wXYBdsF3AXdBd4AAQAOBYEFgwWGBZIFqAWsBa0FywXQBdcF2AXbBdwF3QA7AAADGAAAAx4AAAMkAAADKgAAAzAAAAM2AAADPAAAA0IAAANIAAADTgAAAO4AAANUAAAA9AAAA1oAAANgAAAA+gAAA34AAANmAAADbAAAAYoAAANyAAADeAAAAQAAAAN+AAADhAAAAQYAAAEMAAADigAAARIAAAEYAAABHgAAASQAAAEqAAABMAAAATYAAAFCAAABPAAAAUIAAAFIAAABTgAAAVQAAAFaAAABYAAAAWYAAAFmAAABbAAAAXIAAAF4AAABfgAAAYQAAAGKAAABkAAAAZYAAAGcAAABqAAAAaIAAAGiAAABqAAAAa4AAQALAa0AAQBVAcIAAQBaAbQAAQBKAbIAAQBFAWwAAQBFAbYAAQBCAcEAAQBDAigAAQBcAfgAAQBLAckAAQB9AcUAAQCKATUAAQBPAdsAAQAAAZMAAQAAAboAAQAAAdEAAf/6AbYAAf/3AlwAAQAAAcUAAQAAAa4AAQBTAagAAQAEAm4AAQACAoUAAf/8AhEAAQAE/wgAAf/8/uYAAQBaAboAAQBKAbsAAQAFAdYAAf/oAZ4AAf/RAbQAAQAAAbQAAQA7AbIADgAeACQAKgAwADYAPABCAEgATgBUAGAAWgBaAGAAAQAJAp0AAQA5AsIAAQBCAoIAAQBNAkAAAQBEAogAAQB9AfsAAQBnAhAAAQABAv8AAQCkArQAAf/oAm0AAQBNAnMAAQAAAoMABgAQAAEACgADAAEADAA6AAEAngFsAAEAFQVzBXQFdgV3BXgFeQV6BXsFfAV9BYQFhwWIBYsFjAWQBZMFlAWXBZgFngABADAFcwV0BXYFdwV4BXkFegV7BXwFfQWEBYYFhwWIBYoFiwWMBZAFkwWUBZYFlwWYBZwFnQWeBaYFqQWqBasFrwW5BboFuwW9Bb4FvwXBBcIFxQXIBcoFzAXNBc8F0QXUBd4AFQAAAFYAAABcAAAAYgAAAGgAAABuAAAAdAAAAHoAAACAAAAAhgAAAIwAAACSAAAAmAAAAJ4AAAC8AAAApAAAAKoAAACwAAAAtgAAALwAAADCAAAAyAABABwB6AABACcBxAABAGMB1QABAFsB1QABACwB9QABADABrAABAAAB3wABAAABmAABAAABvwABAAABtgABADwCBQABADgB/AABAEIBvgABAEEBuwABAFgBPAABADkB/AABAEIBugABADsB/AABAEEBvgABAEgBwAAwAGIAaABuAHQAegCAAIYAjACSAJgAngCkAKoAsAC2ALwAwgDIAM4A1ADaAOAA5gDsAPIA+AD+AQQBCgEQARYBHAEcASIBKAEuATQBOgFAAUYBRgFMAVIBWAFeAWQBagFwAAEAMALTAAEAUQLYAAEASQKvAAEAQgKtAAEAQgJ1AAEASQKKAAEAAAM5AAEAAQLSAAH//QI7AAEAAAJzAAEADwMjAAEAPwKCAAEAGQMoAAEAJwLbAAEATQJ2AAEAFwM2AAEAHwL5AAEAOQJOAAEAIAL/AAEALQKoAAEAOgJ2AAEAHwM2AAEAIQL5AAEAQwJeAAEANgJRAAEAHQMmAAEAQgJUAAEAZgKWAAEATgKtAAEAegIUAAEAVgLJAAEAAAJGAAEAAAJcAAEAAQIfAAH//QJPAAH/7wNOAAEAAAJqAAEAAQJiAAEAPAJ2AAEAAgL4AAH//wKjAAEAAv+SAAH///94AAEAzAJ/AAH//gKLAAEAKwJ2AAEAAAAKAMoBogADREZMVAAUYXJhYgAobGF0bgCqAAQAAAAA//8ABQAAAAIAAwAHAA4AHAAERkFSIAA0S1NIIABoU05EIABOVVJEIABoAAD//wAJAAAAAQADAAQABQAGAAwADQAPAAD//wAKAAAAAQADAAQABQAGAAgADAANAA8AAP//AAoAAAABAAMABAAFAAYACgAMAA0ADwAA//8ACgAAAAEAAwAEAAUABgAJAAwADQAPAAQAAAAA//8ABgAAAAIAAwAHAAsADgAQYWFsdABiY2NtcABqY2NtcAB4ZGxpZwB+ZmluYQCEaW5pdACKbGlnYQCQbGlnYQCabG9jbACgbG9jbACmbG9jbACsbG9jbACybWVkaQC4cmxpZwC+cmxpZwDKdG51bQDSAAAAAgAAAAEAAAAFAAcACAAJAAoABwAAAAEABwAAAAEAFwAAAAEACwAAAAEADAAAAAMAEAARABAAAAABABAAAAABABUAAAABABQAAAABABMAAAABABIAAAABAA0AAAAEAA4ADwAPAA4AAAACAA4ADwAAAAEAFgAYADIBrAiQCOYJPAlmCfgK5AueC8QNDg7IEhoTRhWUFf4Xnhe8F/AYChgkGEIYZBjOAAEAAAABAAgAAgC6AFoABAAIAAsADgARABQAGAAbAB0AtgC4ALwAvgDAAMIAxADGAMgAygDMAM4A0ADSANQA1gDYANoA3ADeAOAA4gDkAOYA6ADqAOwA7gDwAPIA9gIIAhsCHQIfAiECIwIlAicCKQIrAi0CMAIyAjQCNgI4AjoCQAJDAnYCggKEAo8CkQIEBO0E6wTvBPEFGgT0BRsE9wUcBPoE/AUdBO8E8QUaBPQFBQT8BR0GCQYKBSQFJQUqBSsAAQBaAAMABwAKAA0AEAATABYAGQAcALUAtwC7AL0AvwDBAMMAxQDHAMkAywDNAM8A0QDTANUA1wDZANsA3QDfAOEA4wDlAOcA6QDrAO0A7wDxAPUCBwIaAhwCHgIgAiICJAImAigCKgIsAi8CMQIzAjUCNwI5Aj8CQgJ1AoECgwKOApAClgTqBOwE7gTwBPIE8wT1BPYE+AT5BPsE/QT+BP8FAAUBBQQFCQUKBRgFGQUeBSEFKAUpAAMAAAABAAgAAQW0AJIBKgEyAToBQgFKAVIBWgFiAWoBcgF6AYIBigGSAZoBogGqAbIBugHCAcoB0gHaAeIB6gHyAfoCAgIKAhICGgIiAioCMgI6AkICSgJSAloCYgJqAnICegKCAooCkgKaAqICqgKyAroCwgLKAtIC2gLiAuoC8gL6AwIDCgMSAxoDIgMqAzIDOgNCA0oDUgNaA2IDagNyA3oDggOKA5IDmgOiA6oDsgO6A8IDygPSA9oD4gPqA/ID+gQCBAoEEgQaBCIEKgQyBDoEQgRKBFIEWgRiBGoEcgR6BIIEigSSBJoEogSqBLIEugTCBMoE0gTaBOIE6gTyBPoFAgUKBRIFGgUiBSoFMgU6BUIFSgVSBVoFYgVqBXIFegWCBYoFkgWaBaIFqAWuAAMAIAAhACIAAwAkACUAJgADACgAKQAqAAMALAAtAC4AAwAwADEAMgADADYANwA4AAMAOgA7ADwAAwA+AD8AQAADAEIAQwBEAAMARgBHAEgAAwBKAEsATAADAE4ATwBQAAMAUgBTAFQAAwBWAFcAWAADAFoAWwBcAAMAXgBfAGAAAwBiAGMAZAADAGYAZwBoAAMAagBrAGwAAwBuAG8AcAADAHIAcwB0AAMAdgB3AHgAAwB6AHsAfAADAH4AfwCAAAMAggCDAIQAAwCGAIcAiAADAIoAiwCMAAMAjgCPAJAAAwCSAJMAlAADAJYAlwCYAAMAmgCbAJwAAwCeAJ8AoAADAKIAowCkAAMApgCnAKgAAwCqAKsArAADAK4ArwCwAAMAsgCzALQAAwD4APkA+gADAPwA/QD+AAMBAAEBAQIAAwEEAQUBBgADAQgBCQEKAAMBDAENAQ4AAwEQAREBEgADARQBFQEWAAMBGAEZARoAAwEcAR0BHgADASABIQEiAAMBJAElASYAAwEoASkBKgADASwBLQEuAAMBMAExATIAAwE0ATUBNgADATgBOQE6AAMBPAE9AT4AAwFAAUEBQgADAUQBRQFGAAMBSAFJAUoAAwFMAWQBZQADAVABUQFSAAMBVAFVAVYAAwFYAVkBWgADAVwBXQFeAAMBYAFhAWIAAwFkAWUBZgADAWgBaQFqAAMBRQFGAWwAAwFJAUoBbgADAXABcQFyAAMBdAF1AXYAAwF4AXkBegADAXwBfQF+AAMBgAGBAYIAAwGEAYUBhgADAYgBiQGKAAMBjAGNAY4AAwGQAZEBkgADAZQBlQGWAAMBmAGZAZoAAwGcAZ0BngADAaABoQGiAAMBpAGlAaYAAwGoAakBqgADAYEBggGsAAMBrgGvAbAAAwGyAbMBtAADAbYBtwG4AAMBugG7AbwAAwG/AcEBxAADAcgByQHKAAMBzgHPAdEAAwHVAdYB2AADAdsB3AHeAAMB4QHiAeMAAwHmAecB6AADAeoB6wHsAAMB7gHvAfAAAwHyAfMB9AADADMANAH4AAMARwBIAfoAAwH8Af0B/gADACkAKgIAAAMCBAIFAgYAAwIKAgsCDAADAg4CDwIQAAMCEgITAhQAAwIWAhcCGAADADMANAI8AAMCRgJHAkgAAwJKAksCTAADAk4CTwJQAAMCUgJTAlQAAwJWAlcCWAADAloCWwJcAAMCXgJfAmAAAwJiAmMCZAADAmYCZwJoAAMCagJrAmwAAwJuAm8CcAADAnICcwJ0AAMCeAJ5AnoAAwJ8An0CfgADACkAKgKAAAMChgKHAogAAwKKAosCjAADApMClAKVAAMCmAKZApoAAwKcAp0CngADAqACoQKiAAMCpAKlAqYAAwKoAqkCqgADAqwCrQKuAAMCsAKxArIAAwK0ArUCtgADArgCuQK6AAMCvAK9Ar4AAwLAAsECwgADAsQCxQLGAAMCyQLKAssAAwLNAs4CzwADAtEC0gLTAAMC1QLWAtcAAwLZAtoC2wACBQMFGAACBPgFBwACBPoFGQABAJIAHwAjACcAKwAvADUAOQA9AEEARQBJAE0AUQBVAFkAXQBhAGUAaQBtAHEAdQB5AH0AgQCFAIkAjQCRAJUAmQCdAKEApQCpAK0AsQD3APsA/wEDAQcBCwEPARMBFwEbAR8BIwEnASsBLwEzATcBOwE/AUMBRwFLAU8BUwFXAVsBXwFjAWcBawFtAW8BcwF3AXsBfwGDAYcBiwGPAZMBlwGbAZ8BowGnAasBrQGxAbUBuQG9AcYBzAHTAdoB4AHlAekB7QHxAfUB+QH7Af8CAwIJAg0CEQIVAjsCRQJJAk0CUQJVAlkCXQJhAmUCaQJtAnECdwJ7An8ChQKJApIClwKbAp8CowKnAqsCrwKzArcCuwK/AsMCyALMAtAC1ALYBQIFBgUIAAEAAAABAAgAAgAoABEABgAJAAwADwASABUAFwAeAb4BywHSAdkB3wHkAkECRALHAAEAEQAEAAgACwAOABEAFAAYAB0BxAHKAdEB2AHeAeMCQAJDAsYAAQAAAAEACAACACgAEQYoBi4GLwYrBiwGKgYtBkYBwgTTAdAB1wHdBkkGRwZIBikAAQARAAQACAALAA4AEQAUABgAHQHBAckBzwHWAdwB4gJAAkMCxQABAAAAAQAIAAIAEgAGBUcFSgVPBVEFWAVxAAEABgVGBUkFTgVQBVYFcgABAAAAAQAIAAIARgAgBOAE4QTiBOME5ATlBOYE5wToBOkFCwUMBQ0FDgUPBRAFEQUSBRMFFAULBQwFDQUOBRUFFgUXBRIFEwUUBhYGFwABACAE1gTXBNgE2QTaBNsE3ATdBN4E3wTuBPAE8gTzBPUE9gT4BPkE+wT9BP4E/wUABQEFAgUEBQYFCAUJBQoFGAUZAAIAAAABAAgAAQA4ABkATgBUAFoAYABmAGwAcgB4AH4AhACKAJAAlgCcAKIAqACuALQAugDAAMYAzADSANgA3gACAAME4ATpAAAFCwUXAAoGFgYXABcAAgY3BOAAAgY3BOEAAgY3BOIAAgY3BOMAAgY3BOQAAgY3BOUAAgY3BOYAAgY3BOcAAgY3BOgAAgY3BOkAAgY3BQsAAgY3BQwAAgY3BQ0AAgY3BQ4AAgY3BQ8AAgY3BRAAAgY3BREAAgY3BRIAAgY3BRMAAgY3BRQAAgY3BRUAAgY3BRYAAgY3BRcAAgY3BhYAAgY3BhcABAAIAAEACAABAKIABgASACYARgBaAG4AggACAAYADgYgAAMGNwY3Bh8AAgY3AAMACAASABoFTQAEBjcGNwY3BUwAAwY3BjcFSwACBjcAAgAGAA4GIgADBjcGNwYhAAIGNwACAAYADgYkAAMGNwY3BiMAAgY3AAIABgAOBVoAAwY3BjcFWQACBjcAAwAIABIAGgYnAAQGNwY3BjcGJgADBjcGNwYlAAIGNwABAAYFRwVKBU8FUQVYBXEAAgAAAAEACAABAAoAAgASABgAAQACAAcACgACAAMFgwACAAMFhQAEAAAAAQAIAAEBJgAMAB4AMAA6AGQAdgCIAJoArAC+ANAA4gEcAAIABgAMAAcAAgWDAAoAAgWFAAEABAWeAAIFnQAFAAwAEgAYAB4AJAWHAAIFhgWLAAIFigWTAAIFkgWXAAIFlgWEAAIFpgACAAYADAWPAAIFjgWbAAIFmgACAAYADAWIAAIFnQWHAAIFgwACAAYADAWMAAIFnQWLAAIFgwACAAYADAWQAAIFnQWPAAIFhQACAAYADAWUAAIFnQWTAAIFgwACAAYADAWYAAIFnQWXAAIFgwACAAYADAWcAAIFnQWbAAIFhQAHABAAFgAcACIAKAAuADQFiAACBYYFjAACBYoFkAACBY4FlAACBZIFmAACBZYFnAACBZoFngACBYEAAQAEBYQAAgWDAAEADAADBYEFgwWFBYYFigWOBZIFlgWaBZ0FpgAGAAAAAQAIAAIAFABOAI4BEAAEARQBFAEWATwAAgAJBOAE6QAABQsFFwAKBUYFRgAXBUkFSQAYBU4FTgAZBVAFUAAaBVYFVgAbBXIFcgAcBhYGFwAdAAIACgTgBOkAAQULBRcAAQVHBUcAAgVKBUoAAgVPBU8AAgVRBVEAAgVYBVgAAgVxBXEAAgYWBhcAAQY3BjcAAwACABUE1gTfAAEE4ATpAAIE7gTuAAEE8ATwAAEE8gTzAAEE9QT2AAEE+AT5AAEE+wT7AAEE/QUCAAEFBAUEAAEFBgUGAAEFCAUKAAEFCwUXAAIFGAUZAAEFRgVGAAMFSQVJAAMFTgVOAAMFUAVQAAMFVgVWAAMFcgVyAAMGFgYXAAIAAgAAAAAAAgAGABYAAgABAAIAAQAAAAEAAAAGAAIAAQADAAEAAAABAAAABgAEAAoALgBMAGQAAAAFAAEAAQABAAEAAAAFAAAABAABAAUAAgAFAAMABQAEAAUAAAAEAAEAAQABAAAABAAAAAQAAQAFAAIABQADAAUAAAADAAEAAQAAAAMAAAAEAAEABQACAAUAAAACAAEAAAACAAAABAABAAUAAQAAAAEACAACAaYA0AAEAAgACwAOABEAFAAYABsAHQAgACQAKAAsADAANgA6AD4AQgBGAEoATgBSAFYAWgBeAGIAZgBqAG4AcgB2AHoAfgCCAIYAigCOAJIAlgCaAJ4AogCmAKoArgCyALYAuAC8AL4AwADCAMQAxgDIAMoAzADOANAA0gDUANYA2ADaANwA3gDgAOIA5ADmAOgA6gDsAO4A8ADyAPYA+AD8AQABBAEIAQwBEAEUARgBHAEgASQBKAEsATABNAE4ATwBQAFEAUgBTAFQAVQBWAFcAWABZgFoAWwBbgFwAXQBeAF8AYABhAGIAYwBkAGUAZgBnAGgAaQBqAGsAa4BsgG2AboBvwHIAc4B1QHbAeEB5gHqAe4B8gH4AfoB/AIAAgQCCAIKAg4CEgIWAhsCHQIfAiECIwIlAicCKQIrAi0CMAIyAjQCNgI4AjoCPAJAAkMCRgJKAk4CUgJWAloCXgJiAmYCagJuAnICdgJ4AnwCgAKCAoQChgKKAo8CkQKTAgQCmAKcAqACpAKoAqwCsAK0ArgCvALAAsQCyQLNAtEC1QLZAAEA0AADAAcACgANABAAEwAWABkAHAAfACMAJwArAC8ANQA5AD0AQQBFAEkATQBRAFUAWQBdAGEAZQBpAG0AcQB1AHkAfQCBAIUAiQCNAJEAlQCZAJ0AoQClAKkArQCxALUAtwC7AL0AvwDBAMMAxQDHAMkAywDNAM8A0QDTANUA1wDZANsA3QDfAOEA4wDlAOcA6QDrAO0A7wDxAPUA9wD7AP8BAwEHAQsBDwETARcBGwEfASMBJwErAS8BMwE3ATsBPwFDAUcBSwFPAVMBVwFbAV8BYwFnAWsBbQFvAXMBdwF7AX8BgwGHAYsBjwGTAZcBmwGfAaMBpwGrAa0BsQG1AbkBvQHGAcwB0wHaAeAB5QHpAe0B8QH1AfkB+wH/AgMCBwIJAg0CEQIVAhoCHAIeAiACIgIkAiYCKAIqAiwCLwIxAjMCNQI3AjkCOwI/AkICRQJJAk0CUQJVAlkCXQJhAmUCaQJtAnECdQJ3AnsCfwKBAoMChQKJAo4CkAKSApYClwKbAp8CowKnAqsCrwKzArcCuwK/AsMCyALMAtAC1ALYAAEAAAABAAgAAgJQAI8AIgAmACoALgAyADgAPABAAEQASABMAFAAVABYAFwAYABkAGgAbABwAHQAeAB8AIAAhACIAIwAkACUAJgAnACgAKQAqACsALAAtAD6AP4BAgEGAQoBDgESARYBGgEeASIBJgEqAS4BMgE2AToBPgFCAUYBSgFlAVIBVgFaAV4BYgFlAWoBRgFKAXIBdgF6AX4BggGGAYoBjgGSAZYBmgGeAaIBpgGqAYIBsAG0AbgBvAHEAcoB0QHYAd4B4wHoAewB8AH0ADQASAH+ACoCBgIMAhACFAIYADQCSAJMAlACVAJYAlwCYAJkAmgCbAJwAnQCegJ+ACoCiAKMApUCmgKeAqICpgKqAq4CsgK2AroCvgLCAsYCywLPAtMC1wLbAAEAAAABAAgAAgEkAI8AIQAlACkALQAxADcAOwA/AEMARwBLAE8AUwBXAFsAXwBjAGcAawBvAHMAdwB7AH8AgwCHAIsAjwCTAJcAmwCfAKMApwCrAK8AswD5AP0BAQEFAQkBDQERARUBGQEdASEBJQEpAS0BMQE1ATkBPQFBAUUBSQFkAVEBVQFZAV0BYQFkAWkBRQFJAXEBdQF5AX0BgQGFAYkBjQGRAZUBmQGdAaEBpQGpAYEBrwGzAbcBuwHBAckBzwHWAdwB4gHnAesB7wHzADMARwH9ACkCBQILAg8CEwIXADMCRwJLAk8CUwJXAlsCXwJjAmcCawJvAnMCeQJ9ACkChwKLApQCmQKdAqECpQKpAq0CsQK1ArkCvQLBAsUCygLOAtIC1gLaAAEAjwAfACMAJwArAC8ANQA5AD0AQQBFAEkATQBRAFUAWQBdAGEAZQBpAG0AcQB1AHkAfQCBAIUAiQCNAJEAlQCZAJ0AoQClAKkArQCxAPcA+wD/AQMBBwELAQ8BEwEXARsBHwEjAScBKwEvATMBNwE7AT8BQwFHAUsBTwFTAVcBWwFfAWMBZwFrAW0BbwFzAXcBewF/AYMBhwGLAY8BkwGXAZsBnwGjAacBqwGtAbEBtQG5Ab0BxgHMAdMB2gHgAeUB6QHtAfEB9QH5AfsB/wIDAgkCDQIRAhUCOwJFAkkCTQJRAlUCWQJdAmECZQJpAm0CcQJ3AnsCfwKFAokCkgKXApsCnwKjAqcCqwKvArMCtwK7Ar8CwwLIAswC0ALUAtgABQAIAAIACgAuAAMAAgACABIASAAAAAIAAQACAAEABwHEAcoB0QHYAd4B4wLGAAMAAgACABIAJAAAAAMAAQADAAEABwHBAckBzwHWAdwB4gLFAAEACgAEAAgACwAOABEAFAAYAB0CQAJDAAQACAABAAgAAQF6AA0AIAAyAHQAtgDYAOIBBAEOATABOgFcAWYBcAACAAYADALrAAICQALsAAICQwAIABIAGAAeACQAKgAwADYAPAYCAAIADgTPAAIAEQLqAAIAHQL5AAIAGAL3AAIAFALzAAIACAL1AAIACwLpAAIABAAIABIAGAAeACQAKgAwADYAPAYBAAIADgTOAAIAEQTQAAIAHQL4AAIAGAL2AAIAFALyAAIACAL0AAIACwLoAAIABAAEAAoAEAAWABwEPQACAB0EPgACAkAEPwACAkME0gACAAQAAQAEBNEAAgAEAAQACgAQABYAHARBAAIAHQRCAAICQARDAAICQwLtAAIABAABAAQEQAACAAQABAAKABAAFgAcBEQAAgAdBEUAAgJABEYAAgJDAu8AAgAEAAEABALuAAIABAAEAAoAEAAWABwERwACAB0ESAACAkAESQACAkMC8QACAAQAAQAEAvAAAgAEAAEABAYEAAIABAABAAQGAwACAAQAAQANAcABwQHEAckBygHPAdEB1gHYAdwB3gLFAsYABAAIAAEACAABAUQAAQAIAAIABgE0BDAAAwHAAgoABAAAAAEACAABACYAAQAIAAIABgASBMMABQHDAcAFngIKBMMABQHDAcAFngIEAAEAAQADAAEAAAABAAgAAgAKAAIFJAUlAAEAAgUeBSEAAQAAAAEACAACAAoAAgT4BRkAAQACBQYFCAABAAAAAQAIAAIADAADBRgE+AUZAAEAAwUCBQYFCAABAAAAAQAIAAIADgAEBO0E6wUqBSsAAQAEBOoE7AUoBSkAAQAAAAEACAACADIAFgTvBPEFGgT0BRsE9wUcBPoE/AUdBO8E8QUaBPQFAwUFBQcE+gT8BR0GCQYKAAEAFgTuBPAE8gTzBPUE9gT4BPkE+wT9BP4E/wUABQEFAgUEBQYFCAUJBQoFGAUZAAQACQABAAgAAQAUAAEACAABAAQEMAADAcACBAABAAEBwwAAAAAAAQAAAAA="""

def ensure_embedded_font():
    """Write the embedded Arabic font to disk once (idempotent) and return its path."""
    try:
        os.makedirs(FONT_DIR, exist_ok=True)
        font_path = os.path.join(FONT_DIR, "NotoNaskhArabic-Regular.ttf")
        if not os.path.exists(font_path) or os.path.getsize(font_path) == 0:
            with open(font_path, "wb") as f:
                f.write(base64.b64decode(_NOTO_NASKH_ARABIC_B64))
        return font_path
    except Exception as ex:
        print(f"[Font] could not write embedded font: {ex}")
        return None


def setup_arabic_font():
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    embedded_path = ensure_embedded_font()
    candidates = [
        embedded_path,
        '/system/fonts/NotoNaskhArabic-Regular.ttf',
        '/system/fonts/DroidNaskh-Regular.ttf',
        '/data/data/com.termux/files/usr/share/fonts/truetype/noto/NotoNaskhArabic-Regular.ttf',
        os.path.expanduser('~/NotoNaskhArabic-Regular.ttf'),
    ]
    for path in candidates:
        if path and os.path.exists(path):
            try:
                pdfmetrics.registerFont(TTFont('Arabic', path))
                return 'Arabic'
            except Exception:
                pass
    return 'Helvetica'

def ar(text):
    if not text: return ''
    try:
        import arabic_reshaper
        from bidi.algorithm import get_display
        reshaped = arabic_reshaper.reshape(str(text))
        return get_display(reshaped)
    except Exception:
        # arabic_reshaper/python-bidi not installed (common on ARM64 Termux) —
        # fall back to raw text so report generation never crashes.
        return str(text)


# ── Shared PDF style factory ─────────────────────────────────
def make_styles(font):
    from reportlab.lib import colors
    from reportlab.lib.styles import getSampleStyleSheet, ParagraphStyle
    from reportlab.lib.enums import TA_RIGHT, TA_CENTER
    styles = getSampleStyleSheet()
    rtl      = ParagraphStyle('RTL',    parent=styles['Normal'], fontName=font, fontSize=10, alignment=TA_RIGHT)
    title_s  = ParagraphStyle('Title',  parent=rtl, fontSize=16, spaceAfter=6,  textColor=colors.HexColor('#1a6b3c'))
    hdr_s    = ParagraphStyle('Hdr',    parent=rtl, fontSize=12, spaceAfter=4,  spaceBefore=8, textColor=colors.HexColor('#1a6b3c'))
    subhdr_s = ParagraphStyle('SubHdr', parent=rtl, fontSize=10, spaceAfter=3,  spaceBefore=6, textColor=colors.HexColor('#2c5f8a'))
    cell_s   = ParagraphStyle('Cell',   parent=rtl, fontSize=9)
    cell_r   = ParagraphStyle('CellR',  parent=cell_s, textColor=colors.red)
    cell_g   = ParagraphStyle('CellG',  parent=cell_s, textColor=colors.HexColor('#1a6b3c'))
    cell_b   = ParagraphStyle('CellB',  parent=cell_s, textColor=colors.HexColor('#2c5f8a'))
    hdr_cell = ParagraphStyle('HdrCell',parent=rtl, fontSize=9, textColor=colors.white)
    small_s  = ParagraphStyle('Small',  parent=rtl, fontSize=8, textColor=colors.grey)
    desc_s   = ParagraphStyle('Desc',   parent=rtl, fontSize=9, textColor=colors.HexColor('#444'),
                               leftIndent=8, rightIndent=8, spaceBefore=2, spaceAfter=4,
                               backColor=colors.HexColor('#f7f9f7'), borderPadding=4)
    footer_s = ParagraphStyle('Footer', parent=rtl, fontSize=8, textColor=colors.grey)
    return dict(rtl=rtl, title_s=title_s, hdr_s=hdr_s, subhdr_s=subhdr_s,
                cell_s=cell_s, cell_r=cell_r, cell_g=cell_g, cell_b=cell_b,
                hdr_cell=hdr_cell, small_s=small_s, desc_s=desc_s, footer_s=footer_s)


# ── RTL info table helper (label on RIGHT, value on LEFT) ───
def rtl_info_table(rows, font, s, label_bg='#e8f5ee', col_widths=None):
    """
    rows: list of (label_ar_str, value_ar_str)
    In RTL the label column should appear on the right side of the page.
    ReportLab tables flow left-to-right, so col[0]=right-side (label), col[1]=left-side (value).
    We set ALIGN RIGHT for both so text hugs the right edge of each cell.
    """
    from reportlab.platypus import Table, TableStyle, Paragraph
    from reportlab.lib import colors
    from reportlab.lib.units import cm

    if col_widths is None:
        col_widths = [5*cm, 11*cm]

    data = []
    for label, value in rows:
        data.append([
            Paragraph(ar(label), s['cell_s']),   # col 0 → right side in RTL
            Paragraph(ar(str(value) if value else '—'), s['cell_s']),  # col 1 → left side
        ])

    tbl = Table(data, colWidths=col_widths)
    row_colors = []
    for i in range(len(data)):
        bg = colors.white if i % 2 == 0 else colors.HexColor('#f8f9fa')
        row_colors.append(('BACKGROUND', (1, i), (1, i), bg))

    tbl.setStyle(TableStyle([
        ('BACKGROUND', (0, 0), (0, -1), colors.HexColor(label_bg)),
        ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
        ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
        ('FONTNAME', (0, 0), (-1, -1), font),
        ('FONTSIZE', (0, 0), (-1, -1), 9),
        ('TOPPADDING', (0, 0), (-1, -1), 4),
        ('BOTTOMPADDING', (0, 0), (-1, -1), 4),
    ] + row_colors))
    return tbl


# ── Image helper ─────────────────────────────────────────────
def list_photos_for(kind, eid):
    """
    Mirror of clinic_server's list_photos().
    Returns sorted list of full paths for files named {kind}_{eid}_{idx}.jpg
    (plus legacy {kind}_{eid}.jpg fallback), all in PHOTO_DIR.
    kind = 'patient' | 'session'
    eid  = integer id
    """
    paths = []
    if not os.path.isdir(PHOTO_DIR):
        return paths
    pattern = re.compile(rf'^{kind}_{eid}_(\d+)\.jpg$')
    numbered = []
    for fname in os.listdir(PHOTO_DIR):
        m = pattern.match(fname)
        if m:
            numbered.append((int(m.group(1)), os.path.join(PHOTO_DIR, fname)))
    numbered.sort(key=lambda x: x[0])
    paths = [p for _, p in numbered]
    # Legacy fallback: {kind}_{eid}.jpg
    if not paths:
        legacy = os.path.join(PHOTO_DIR, f'{kind}_{eid}.jpg')
        if os.path.exists(legacy):
            paths.append(legacy)
    return paths


def load_session_images(patient_id, session_id=None):
    """Return list of image paths.
    If session_id given → session photos for that session.
    Otherwise → patient-level photos for patient_id.
    """
    if session_id:
        return list_photos_for('session', session_id)
    else:
        return list_photos_for('patient', patient_id)


def embed_image(path, max_w_cm, max_h_cm):
    from reportlab.platypus import Image
    from reportlab.lib.units import cm
    try:
        img = Image(path, width=max_w_cm*cm, height=max_h_cm*cm)
        img.hAlign = 'RIGHT'
        return img
    except Exception:
        return None


# ── Session fields catalogue (matches actual sessions table columns) ──────────
SESSION_FIELDS = [
    ('start_datetime',   'تاريخ الجلسة'),
    ('treatment_type',   'نوع المعالجة'),
    ('endo_type',        'نوع علاج الجذر'),
    ('tooth_number',     'رقم السن'),
    ('teeth_count',      'عدد الأسنان'),
    ('clinic_number',    'رقم العيادة'),
    ('referring_doctor', 'الطبيب المحيل'),
    ('session_duration', 'مدة الجلسة (د)'),
    ('total_cost',       'التكلفة الكلية'),
    ('total_paid',       'المدفوع'),
    ('remaining',        'المتبقي'),
    ('discount',         'الحسم'),
    ('description',      'الوصف / الملاحظات'),
]

PATIENT_FIELDS = [
    ('patient_number', 'رقم المريض'),
    ('first_name',     'الاسم الكامل'),   # rendered as full name
    ('mother_name',    'اسم الأم'),
    ('phone',          'الهاتف'),
    ('dob',            'تاريخ الميلاد'),
    ('contact_info',   'معلومات الاتصال'),
]


# ══════════════════════════════════════════════════════════════
#  PATIENT REPORT BUILDER
# ══════════════════════════════════════════════════════════════

def build_patient_report(opts):
    """
    opts dict keys:
      patient_id        int
      patient_fields    list[str]  — which patient info fields to show
      session_fields    list[str]  — which session columns to show
      include_financial bool
      include_labs      bool
      report_desc       str        — overall report description
      grouping          'date'|'tooth'  — how to order/group sessions
      image_placement   'inline'|'end_group'|'end_report'|'none'
      sessions_opts     list[dict] — per-session: {session_id, desc, images:[{path,desc}]}
    """
    import io
    from reportlab.lib.pagesizes import A4
    from reportlab.lib import colors
    from reportlab.lib.units import cm
    from reportlab.platypus import (SimpleDocTemplate, Paragraph, Spacer,
                                    Table, TableStyle, HRFlowable, KeepTogether)

    font = setup_arabic_font()
    s    = make_styles(font)
    buf  = io.BytesIO()

    conn = get_db()
    p    = conn.execute("SELECT * FROM patients WHERE id=?", (opts['patient_id'],)).fetchone()
    if not p:
        conn.close()
        return None, "Patient not found"

    # fetch sessions
    order_by = 'tooth_number, start_datetime' if opts.get('grouping') == 'tooth' else 'start_datetime'
    sessions = conn.execute(
        f"SELECT * FROM sessions WHERE patient_number=? ORDER BY {order_by}",
        (p['patient_number'],)).fetchall()

    labs = conn.execute(
        "SELECT * FROM lab_orders WHERE patient_number=? ORDER BY send_date DESC",
        (p['patient_number'],)).fetchall() if opts.get('include_labs') else []

    conn.close()

    doc = SimpleDocTemplate(buf, pagesize=A4,
                            rightMargin=2*cm, leftMargin=2*cm,
                            topMargin=2*cm, bottomMargin=2*cm)
    story = []

    # ── Title ──────────────────────────────────────────────────
    story.append(Paragraph(ar('عيادة د. ماهر السحلي — تقرير مريض'), s['title_s']))
    story.append(HRFlowable(width='100%', thickness=2, color=colors.HexColor('#1a6b3c')))
    story.append(Spacer(1, 0.3*cm))

    # Overall description
    if opts.get('report_desc'):
        story.append(Paragraph(ar(opts['report_desc']), s['desc_s']))
        story.append(Spacer(1, 0.2*cm))

    # ── Patient info ───────────────────────────────────────────
    story.append(Paragraph(ar('بيانات المريض'), s['hdr_s']))
    pf = opts.get('patient_fields') or [k for k, _ in PATIENT_FIELDS]
    pf_labels = dict(PATIENT_FIELDS)
    info_rows = []
    for key in pf:
        if key not in pf_labels:
            continue
        if key == 'first_name':
            full = ' '.join(filter(None, [
                str(p['first_name']  or ''),
                str(p['father_name'] or ''),
                str(p['family_name'] or ''),
            ]))
            info_rows.append(('الاسم الكامل', full))
            continue
        try:
            val = p[key]
        except (IndexError, KeyError):
            continue
        info_rows.append((pf_labels[key], val))
    story.append(rtl_info_table(info_rows, font, s))
    story.append(Spacer(1, 0.4*cm))

    # ── Financial summary ──────────────────────────────────────
    if opts.get('include_financial'):
        total_cost = sum(_n(x['total_cost']) for x in sessions)
        total_paid = sum(_n(x['total_paid']) for x in sessions)
        total_rem  = sum(_n(x['remaining'])  for x in sessions)
        total_disc = sum(_n(x['discount'])   for x in sessions)
        total_lab  = sum(_n(l['total_price']) for l in labs)
        paid_lab   = sum(_n(l['paid'])        for l in labs)
        rem_lab    = total_lab - paid_lab

        story.append(Paragraph(ar('الملخص المالي'), s['hdr_s']))
        fin_rows = [
            ('إجمالي تكاليف الجلسات', f"{_i(total_cost):,} ل.س"),
            ('إجمالي المدفوع',         f"{_i(total_paid):,} ل.س"),
            ('إجمالي الحسم',           f"{_i(total_disc):,} ل.س"),
            ('المتبقي (جلسات)',         f"{_i(total_rem):,} ل.س"),
        ]
        if labs:
            fin_rows += [
                ('إجمالي أعمال المخبر', f"{total_lab:.2f}$"),
                ('المدفوع (مخبر)',       f"{paid_lab:.2f}$"),
                ('المتبقي (مخبر)',       f"{rem_lab:.2f}$"),
            ]
        story.append(rtl_info_table(fin_rows, font, s, col_widths=[8*cm, 8*cm]))
        story.append(Spacer(1, 0.4*cm))

    # ── Sessions ───────────────────────────────────────────────
    sf = opts.get('session_fields') or ['start_datetime', 'treatment_type', 'tooth_number',
                                         'total_cost', 'total_paid', 'remaining']
    sf_labels = dict(SESSION_FIELDS)

    # Build per-session options lookup
    sess_opts_map = {}
    for so in (opts.get('sessions_opts') or []):
        sess_opts_map[str(so.get('session_id', ''))] = so

    # Group sessions by tooth if needed
    if opts.get('grouping') == 'tooth':
        from itertools import groupby
        grouped = []
        key_fn  = lambda x: str(x['tooth_number'] or 'غير محدد')
        for tooth, grp in groupby(sessions, key=key_fn):
            grouped.append((tooth, list(grp)))
    else:
        grouped = [('all', list(sessions))]

    # Collect end-report images
    end_report_images = []

    story.append(Paragraph(ar(f'الجلسات ({len(sessions)})'), s['hdr_s']))

    for group_key, grp_sessions in grouped:
        grp_story = []
        if opts.get('grouping') == 'tooth' and group_key != 'all':
            grp_story.append(Paragraph(ar(f'السن: {group_key}'), s['subhdr_s']))

        # Build header row for session table
        hdr_row  = [Paragraph(ar(sf_labels.get(f, f)), s['hdr_cell']) for f in sf]
        tbl_rows = [hdr_row]
        col_w    = _auto_col_widths(sf)

        for sess in grp_sessions:
            row = []
            for f in sf:
                try:
                    val = sess[f]
                except (IndexError, KeyError):
                    val = ''
                if f == 'start_datetime':
                    val = str(val or '')[:16]
                elif f in ('total_cost', 'total_paid', 'discount'):
                    val = f"{_i(val):,} ل.س"
                elif f == 'remaining':
                    rem = _n(val)
                    val = f"{_i(rem):,} ل.س"
                    row.append(Paragraph(ar(str(val)),
                                s['cell_r'] if rem > 0 else s['cell_g']))
                    continue
                row.append(Paragraph(ar(str(val or '')), s['cell_s']))
            tbl_rows.append(row)

        tbl = Table(tbl_rows, colWidths=col_w)
        tbl.setStyle(TableStyle([
            ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#1a6b3c')),
            ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
            ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
            ('FONTNAME', (0, 0), (-1, -1), font),
            ('FONTSIZE', (0, 0), (-1, 0), 9),
            ('FONTSIZE', (0, 1), (-1, -1), 8),
            ('ROWBACKGROUND', (0, 1), (-1, -1), [colors.white, colors.HexColor('#f8f9fa')]),
            ('TOPPADDING', (0, 0), (-1, -1), 3),
            ('BOTTOMPADDING', (0, 0), (-1, -1), 3),
        ]))
        grp_story.append(tbl)

        # Per-session descriptions & inline images
        grp_end_images = []
        for sess in grp_sessions:
            sid  = str(sess['id'])
            sopt = sess_opts_map.get(sid, {})

            if sopt.get('desc'):
                grp_story.append(Spacer(1, 0.15*cm))
                grp_story.append(Paragraph(
                    ar(f"ملاحظة الجلسة {str(sess['start_datetime'] or '')[:10]}: {sopt['desc']}"),
                    s['desc_s']))

            imgs = sopt.get('images') or []
            if imgs:
                placement = opts.get('image_placement', 'inline')
                img_items = _build_image_items(imgs, s, font, placement == 'inline')
                if placement == 'inline':
                    grp_story.extend(img_items)
                elif placement == 'end_group':
                    grp_end_images.extend(img_items)
                elif placement == 'end_report':
                    end_report_images.extend(img_items)

        if grp_end_images:
            grp_story.append(Spacer(1, 0.3*cm))
            grp_story.append(Paragraph(ar('صور المجموعة'), s['subhdr_s']))
            grp_story.extend(grp_end_images)

        story.extend(grp_story)
        story.append(Spacer(1, 0.3*cm))

    # ── Lab orders ─────────────────────────────────────────────
    if opts.get('include_labs') and labs:
        story.append(Paragraph(ar(f'أعمال المخبر ({len(labs)})'), s['hdr_s']))
        l_hdr = [Paragraph(ar(h), s['hdr_cell']) for h in
                 ['التاريخ', 'المخبر', 'العمل', 'السن', 'السعر', 'المدفوع', 'الباقي']]
        l_rows = [l_hdr]
        for l in labs:
            rem_l = (l['total_price'] or 0) - (l['paid'] or 0)
            l_rows.append([
                Paragraph(ar(str(l['send_date'] or '')), s['cell_s']),
                Paragraph(ar(l['lab_name'] or ''), s['cell_s']),
                Paragraph(ar(l['work_type'] or ''), s['cell_s']),
                Paragraph(ar(str(l['tooth_number'] or '')), s['cell_s']),
                Paragraph(ar(f"{l['total_price'] or 0}$"), s['cell_s']),
                Paragraph(ar(f"{l['paid'] or 0}$"), s['cell_s']),
                Paragraph(ar(f"{round(rem_l, 2)}$"),
                          s['cell_r'] if rem_l > 0 else s['cell_g']),
            ])
        lt = Table(l_rows, colWidths=[2.5*cm, 2.5*cm, 3*cm, 1.2*cm, 2*cm, 2*cm, 2.8*cm])
        lt.setStyle(TableStyle([
            ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#2980b9')),
            ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
            ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
            ('FONTNAME', (0, 0), (-1, -1), font),
            ('FONTSIZE', (0, 0), (-1, -1), 8),
            ('ROWBACKGROUND', (0, 1), (-1, -1), [colors.white, colors.HexColor('#f0f8ff')]),
        ]))
        story.append(lt)
        story.append(Spacer(1, 0.4*cm))

    # ── End-report images ──────────────────────────────────────
    if end_report_images:
        story.append(HRFlowable(width='100%', thickness=1, color=colors.HexColor('#ccc')))
        story.append(Paragraph(ar('صور الجلسات'), s['hdr_s']))
        story.extend(end_report_images)

    # ── Footer ─────────────────────────────────────────────────
    story.append(Spacer(1, 0.5*cm))
    story.append(HRFlowable(width='100%', thickness=1, color=colors.HexColor('#ccc')))
    story.append(Paragraph(
        ar(f'تاريخ الطباعة: {datetime.now().strftime("%Y-%m-%d %H:%M")}'),
        s['footer_s']))

    doc.build(story)
    buf.seek(0)
    return buf.getvalue(), None


# ══════════════════════════════════════════════════════════════
#  FINANCIAL REPORT BUILDER
# ══════════════════════════════════════════════════════════════

def build_financial_report(opts=None):
    """opts: {month, year, report_desc, include_by_type, include_by_patient, include_details}"""
    import io
    from reportlab.lib.pagesizes import A4
    from reportlab.lib import colors
    from reportlab.lib.units import cm
    from reportlab.platypus import (SimpleDocTemplate, Paragraph, Spacer, Table, TableStyle, HRFlowable)

    if opts is None:
        opts = {}

    month = opts.get('month')
    year  = opts.get('year')

    font = setup_arabic_font()
    s    = make_styles(font)
    buf  = io.BytesIO()
    conn = get_db()

    if month and year:
        period   = f"{year}-{int(month):02d}"
        sessions = conn.execute(
            "SELECT * FROM sessions "
            "WHERE strftime('%Y-%m', start_datetime)=? ORDER BY start_datetime",
            (period,)).fetchall()
        title_str = f'تقرير شهر {month}/{year}'
    else:
        sessions = conn.execute(
            "SELECT * FROM sessions ORDER BY start_datetime").fetchall()
        title_str = 'التقرير المالي الإجمالي'

    conn.close()

    doc = SimpleDocTemplate(buf, pagesize=A4,
                            rightMargin=2*cm, leftMargin=2*cm,
                            topMargin=2*cm, bottomMargin=2*cm)
    story = []
    story.append(Paragraph(ar('عيادة د. ماهر السحلي — ' + title_str), s['title_s']))
    story.append(HRFlowable(width='100%', thickness=2, color=colors.HexColor('#1a6b3c')))
    story.append(Spacer(1, 0.3*cm))

    if opts.get('report_desc'):
        story.append(Paragraph(ar(opts['report_desc']), s['desc_s']))
        story.append(Spacer(1, 0.2*cm))

    # Summary
    total_cost = sum(_n(x['total_cost']) for x in sessions)
    total_paid = sum(_n(x['total_paid']) for x in sessions)
    total_disc = sum(_n(x['discount'])   for x in sessions)
    total_rem  = sum(_n(x['remaining'])  for x in sessions)

    story.append(Paragraph(ar('الملخص المالي'), s['hdr_s']))
    summary_rows = [
        ('عدد الجلسات',        str(len(sessions))),
        ('إجمالي التكاليف',    f"{_i(total_cost):,} ل.س"),
        ('إجمالي المدفوع',     f"{_i(total_paid):,} ل.س"),
        ('إجمالي الحسم',       f"{_i(total_disc):,} ل.س"),
        ('إجمالي المتبقي',     f"{_i(total_rem):,} ل.س"),
    ]
    story.append(rtl_info_table(summary_rows, font, s, col_widths=[8*cm, 8*cm]))
    story.append(Spacer(1, 0.4*cm))

    # By treatment type
    if opts.get('include_by_type', True):
        by_type = {}
        for sx in sessions:
            t = sx['treatment_type'] or 'غير محدد'
            if t not in by_type:
                by_type[t] = {'count': 0, 'cost': 0, 'paid': 0, 'rem': 0}
            by_type[t]['count'] += 1
            by_type[t]['cost']  += _n(sx['total_cost'])
            by_type[t]['paid']  += _n(sx['total_paid'])
            by_type[t]['rem']   += _n(sx['remaining'])

        if by_type:
            story.append(Paragraph(ar('توزيع حسب نوع المعالجة'), s['hdr_s']))
            t_hdr = [Paragraph(ar(h), s['hdr_cell']) for h in
                     ['نوع المعالجة', 'عدد الجلسات', 'التكلفة الكلية', 'المدفوع', 'المتبقي']]
            t_rows = [t_hdr]
            for t, v in sorted(by_type.items(), key=lambda x: -x[1]['cost']):
                t_rows.append([
                    Paragraph(ar(t), s['cell_s']),
                    Paragraph(ar(str(v['count'])), s['cell_s']),
                    Paragraph(ar(f"{_i(v['cost']):,} ل.س"), s['cell_s']),
                    Paragraph(ar(f"{_i(v['paid']):,} ل.س"), s['cell_s']),
                    Paragraph(ar(f"{_i(v['rem']):,} ل.س"), s['cell_r'] if v['rem'] > 0 else s['cell_g']),
                ])
            tt = Table(t_rows, colWidths=[5*cm, 2.5*cm, 3.5*cm, 3.5*cm, 3.5*cm])
            tt.setStyle(TableStyle([
                ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#1a6b3c')),
                ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
                ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
                ('FONTNAME', (0, 0), (-1, -1), font),
                ('FONTSIZE', (0, 0), (-1, -1), 9),
                ('ROWBACKGROUND', (0, 1), (-1, -1), [colors.white, colors.HexColor('#f8f9fa')]),
            ]))
            story.append(tt)
            story.append(Spacer(1, 0.4*cm))

    # By patient summary — uses patient_label which is stored directly in sessions
    if opts.get('include_by_patient', False):
        by_pt = {}
        for sx in sessions:
            pt_key = sx['patient_number'] or '?'
            # patient_label is stored in the sessions table (format: "123 اسم المريض")
            pt_label = sx['patient_label'] if 'patient_label' in sx.keys() else ''
            pt_name = str(pt_label or pt_key)
            if pt_key not in by_pt:
                by_pt[pt_key] = {'name': pt_name, 'count': 0, 'cost': 0, 'paid': 0, 'rem': 0}
            by_pt[pt_key]['count'] += 1
            by_pt[pt_key]['cost']  += _n(sx['total_cost'])
            by_pt[pt_key]['paid']  += _n(sx['total_paid'])
            by_pt[pt_key]['rem']   += _n(sx['remaining'])

        if by_pt:
            story.append(Paragraph(ar('توزيع حسب المريض'), s['hdr_s']))
            p_hdr = [Paragraph(ar(h), s['hdr_cell']) for h in
                     ['رقم المريض', 'الاسم', 'الجلسات', 'التكلفة', 'المدفوع', 'المتبقي']]
            p_rows = [p_hdr]
            for pt_key, v in sorted(by_pt.items(), key=lambda x: -x[1]['rem']):
                p_rows.append([
                    Paragraph(ar(str(pt_key)), s['cell_s']),
                    Paragraph(ar(v['name']), s['cell_s']),
                    Paragraph(ar(str(v['count'])), s['cell_s']),
                    Paragraph(ar(f"{_i(v['cost']):,}"), s['cell_s']),
                    Paragraph(ar(f"{_i(v['paid']):,}"), s['cell_s']),
                    Paragraph(ar(f"{_i(v['rem']):,}"),
                              s['cell_r'] if v['rem'] > 0 else s['cell_g']),
                ])
            pt = Table(p_rows, colWidths=[2*cm, 4.5*cm, 1.5*cm, 3*cm, 3*cm, 4*cm])
            pt.setStyle(TableStyle([
                ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#2980b9')),
                ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
                ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
                ('FONTNAME', (0, 0), (-1, -1), font),
                ('FONTSIZE', (0, 0), (-1, -1), 8),
                ('ROWBACKGROUND', (0, 1), (-1, -1), [colors.white, colors.HexColor('#f0f8ff')]),
            ]))
            story.append(pt)
            story.append(Spacer(1, 0.4*cm))

    # Detail rows
    if opts.get('include_details', True):
        story.append(Paragraph(ar('تفاصيل الجلسات'), s['hdr_s']))
        d_hdr = [Paragraph(ar(h), s['hdr_cell']) for h in
                 ['التاريخ', 'المريض', 'المعالجة', 'السن', 'التكلفة', 'المدفوع', 'الباقي']]
        d_rows = [d_hdr]
        for sx in sessions:
            rem_val = _n(sx['remaining'])
            # patient_label is stored directly in sessions table
            pt_name = str(sx['patient_label'] or sx['patient_number'] or '')
            d_rows.append([
                Paragraph(ar(str(sx['start_datetime'] or '')[:10]), s['cell_s']),
                Paragraph(ar(pt_name), s['cell_s']),
                Paragraph(ar(sx['treatment_type'] or ''), s['cell_s']),
                Paragraph(ar(str(sx['tooth_number'] or '')), s['cell_s']),
                Paragraph(ar(f"{_i(sx['total_cost']):,}"), s['cell_s']),
                Paragraph(ar(f"{_i(sx['total_paid']):,}"), s['cell_s']),
                Paragraph(ar(f"{_i(rem_val):,}"),
                          s['cell_r'] if rem_val > 0 else s['cell_g']),
            ])
        dt = Table(d_rows, colWidths=[2.5*cm, 4*cm, 3*cm, 1.2*cm, 2.3*cm, 2.3*cm, 2.7*cm])
        dt.setStyle(TableStyle([
            ('BACKGROUND', (0, 0), (-1, 0), colors.HexColor('#1a6b3c')),
            ('GRID', (0, 0), (-1, -1), 0.5, colors.HexColor('#ccc')),
            ('ALIGN', (0, 0), (-1, -1), 'RIGHT'),
            ('FONTNAME', (0, 0), (-1, -1), font),
            ('FONTSIZE', (0, 0), (-1, -1), 7),
            ('ROWBACKGROUND', (0, 1), (-1, -1), [colors.white, colors.HexColor('#f8f9fa')]),
        ]))
        story.append(dt)

    story.append(Spacer(1, 0.5*cm))
    story.append(HRFlowable(width='100%', thickness=1, color=colors.HexColor('#ccc')))
    story.append(Paragraph(
        ar(f'تاريخ الطباعة: {datetime.now().strftime("%Y-%m-%d %H:%M")}'),
        s['footer_s']))

    doc.build(story)
    buf.seek(0)
    return buf.getvalue(), None


# ── Helpers ──────────────────────────────────────────────────
def _auto_col_widths(fields):
    from reportlab.lib.units import cm
    total = 16  # usable cm
    wide   = {'description', 'treatment_type', 'endo_type', 'referring_doctor'}
    narrow = {'tooth_number', 'teeth_count', 'clinic_number', 'session_duration',
              'remaining', 'total_cost', 'total_paid', 'discount'}
    per = []
    for f in fields:
        if f in wide:     per.append(3.5)
        elif f in narrow: per.append(2.0)
        else:             per.append(2.8)
    if not per:
        per = [2.8]
    ratio = total / sum(per)
    return [x * ratio * cm for x in per]


def _build_image_items(images, s, font, with_labels=True):
    """Build list of flowables for a list of image dicts {path, desc}."""
    from reportlab.lib.units import cm
    from reportlab.platypus import Spacer, Paragraph
    items = []
    for img_info in images:
        path = img_info.get('path', '')
        desc = img_info.get('desc', '')
        if not path or not os.path.exists(path):
            continue
        img_flow = embed_image(path, max_w_cm=7, max_h_cm=6)
        if img_flow:
            items.append(Spacer(1, 0.2*cm))
            items.append(img_flow)
            if desc:
                items.append(Paragraph(ar(desc), s['small_s']))
    return items


# ══════════════════════════════════════════════════════════════
#  PDF STORAGE HELPERS
# ══════════════════════════════════════════════════════════════

def save_patient_report(patient_id, pdf_data, label=''):
    """
    Save a generated PDF to REPORTS_DIR/<patient_id>/<timestamp>_<label>.pdf
    Returns the saved filename on success, None on failure.
    """
    try:
        folder = os.path.join(REPORTS_DIR, str(patient_id))
        os.makedirs(folder, exist_ok=True)
        ts = datetime.now().strftime('%Y-%m-%d_%H-%M-%S')
        safe_label = re.sub(r'[^\w\u0600-\u06FF-]', '_', label)[:30] if label else 'تقرير'
        fname = f"{ts}_{safe_label}.pdf"
        fpath = os.path.join(folder, fname)
        with open(fpath, 'wb') as f:
            f.write(pdf_data)
        return fname
    except Exception as ex:
        print(f"[report save error] {ex}")
        return None


def list_patient_reports(patient_id):
    """Return list of dicts {filename, size_kb, date} sorted newest first."""
    folder = os.path.join(REPORTS_DIR, str(patient_id))
    if not os.path.isdir(folder):
        return []
    results = []
    for fname in os.listdir(folder):
        if not fname.lower().endswith('.pdf'):
            continue
        fpath = os.path.join(folder, fname)
        try:
            size_kb = round(os.path.getsize(fpath) / 1024, 1)
            mtime = os.path.getmtime(fpath)
            dt = datetime.fromtimestamp(mtime).strftime('%Y-%m-%d %H:%M')
        except Exception:
            size_kb = 0; dt = ''
        results.append({'filename': fname, 'size_kb': size_kb, 'date': dt})
    results.sort(key=lambda x: x['filename'], reverse=True)
    return results


def delete_patient_report(patient_id, filename):
    """Delete a saved report file. Returns True on success."""
    # Security: ensure filename has no path separators
    if '/' in filename or '\\' in filename or '..' in filename:
        return False
    fpath = os.path.join(REPORTS_DIR, str(patient_id), filename)
    if os.path.isfile(fpath):
        try:
            os.remove(fpath)
            return True
        except Exception:
            return False
    return False


# ══════════════════════════════════════════════════════════════
#  HTML INTERFACE
# ══════════════════════════════════════════════════════════════

HTML_PAGE = r'''<!DOCTYPE html>
<html dir="rtl" lang="ar">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>تقارير عيادة د. ماهر</title>
<style>
*{box-sizing:border-box;margin:0;padding:0}
body{font-family:Tahoma,Arial,sans-serif;background:#f0f4f0;direction:rtl;padding:16px;font-size:14px}
h1{color:#1a6b3c;margin-bottom:16px;font-size:20px}
h2{color:#1a6b3c;margin:0 0 12px;font-size:16px}
h3{color:#2c5f8a;margin:12px 0 8px;font-size:14px}
.tabs{display:flex;gap:8px;margin-bottom:16px;flex-wrap:wrap}
.tab-btn{padding:10px 18px;border:2px solid #1a6b3c;border-radius:8px;background:white;color:#1a6b3c;cursor:pointer;font-size:14px;font-weight:bold}
.tab-btn.active{background:#1a6b3c;color:white}
.panel{display:none}.panel.active{display:block}
.card{background:white;border-radius:10px;padding:16px;margin-bottom:14px;box-shadow:0 2px 8px rgba(0,0,0,.08)}
label{display:block;font-size:13px;color:#555;margin-bottom:4px}
select,input[type=text],input[type=number],textarea{width:100%;padding:8px;border:1px solid #ccc;border-radius:6px;font-size:14px;margin-bottom:10px;font-family:inherit}
textarea{min-height:60px;resize:vertical}
.btn{display:inline-block;padding:10px 20px;border-radius:8px;font-size:14px;font-weight:bold;cursor:pointer;border:none;color:white;text-align:center;margin-top:4px}
.btn-green{background:#1a6b3c}.btn-blue{background:#2980b9}.btn-red{background:#c0392b}
.btn-sm{padding:6px 12px;font-size:12px}
.btn-full{width:100%}
.cb-group{display:flex;flex-wrap:wrap;gap:6px;margin-bottom:10px}
.cb-item{display:flex;align-items:center;gap:4px;padding:4px 8px;background:#f0f4f0;border-radius:6px;cursor:pointer;font-size:13px}
.cb-item input{width:auto;margin:0}
.pt-row{display:flex;gap:8px;align-items:center;padding:8px;border-bottom:1px solid #f0f0f0;font-size:13px;cursor:pointer}
.pt-row:hover{background:#e8f5ee}
.pt-num{color:#1a6b3c;font-weight:bold;min-width:40px}
.sess-card{border:1px solid #ddd;border-radius:8px;padding:10px;margin-bottom:8px;background:#fafafa}
.sess-card-hdr{display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;font-size:13px;font-weight:bold;color:#1a6b3c}
.img-pick-row{display:flex;gap:6px;flex-wrap:wrap;margin-top:4px}
.img-thumb{position:relative;display:inline-block}
.img-thumb img{width:60px;height:60px;object-fit:cover;border-radius:6px;border:2px solid #ccc;cursor:pointer}
.img-thumb.selected img{border-color:#1a6b3c;box-shadow:0 0 0 2px #1a6b3c}
.img-desc-input{width:100%;padding:4px 6px;border:1px solid #ccc;border-radius:4px;font-size:12px;margin-top:4px}
.divider{border:none;border-top:1px solid #eee;margin:10px 0}
.info{background:#e8f5ee;border-radius:6px;padding:8px 12px;font-size:12px;color:#1a6b3c;margin-bottom:10px}
.loading{display:none;text-align:center;padding:20px;color:#1a6b3c;font-weight:bold}
</style>
</head>
<body>
<h1>🖨 تقارير عيادة د. ماهر</h1>

<div class="tabs">
  <button class="tab-btn active" onclick="switchTab('patient')">📋 تقرير مريض</button>
  <button class="tab-btn" onclick="switchTab('financial')">💰 التقرير المالي</button>
  <button class="tab-btn" onclick="switchTab('saved')">🗂 التقارير المحفوظة</button>
</div>

<!-- ══════ PATIENT REPORT PANEL ══════ -->
<div class="panel active" id="panel-patient">

  <div class="card">
    <h2>اختيار المريض</h2>
    <label>ابحث باسم أو رقم</label>
    <input type="text" id="pt_search" placeholder="اكتب اسم أو رقم..." oninput="filterPts(this.value)" autocomplete="off">
    <div id="pt_list" style="max-height:200px;overflow-y:auto;border:1px solid #eee;border-radius:6px;display:none"></div>
    <input type="hidden" id="sel_pid" value="">
    <div id="sel_name" style="color:#1a6b3c;font-weight:bold;padding:6px 0;min-height:24px"></div>
  </div>

  <div class="card">
    <h2>بيانات المريض المضمّنة</h2>
    <div class="cb-group" id="pt_fields">
      <label class="cb-item"><input type="checkbox" value="first_name" checked> الاسم الكامل</label>
      <label class="cb-item"><input type="checkbox" value="patient_number" checked> رقم المريض</label>
      <label class="cb-item"><input type="checkbox" value="phone" checked> الهاتف</label>
      <label class="cb-item"><input type="checkbox" value="dob"> تاريخ الميلاد</label>
      <label class="cb-item"><input type="checkbox" value="mother_name"> اسم الأم</label>
      <label class="cb-item"><input type="checkbox" value="contact_info"> معلومات الاتصال</label>
    </div>
  </div>

  <div class="card">
    <h2>حقول الجلسات</h2>
    <div class="cb-group" id="sess_fields">
      <label class="cb-item"><input type="checkbox" value="start_datetime" checked> التاريخ</label>
      <label class="cb-item"><input type="checkbox" value="treatment_type" checked> نوع المعالجة</label>
      <label class="cb-item"><input type="checkbox" value="endo_type"> نوع علاج الجذر</label>
      <label class="cb-item"><input type="checkbox" value="tooth_number" checked> رقم السن</label>
      <label class="cb-item"><input type="checkbox" value="teeth_count"> عدد الأسنان</label>
      <label class="cb-item"><input type="checkbox" value="clinic_number"> رقم العيادة</label>
      <label class="cb-item"><input type="checkbox" value="referring_doctor"> الطبيب المحيل</label>
      <label class="cb-item"><input type="checkbox" value="session_duration"> مدة الجلسة</label>
      <label class="cb-item"><input type="checkbox" value="total_cost" checked> التكلفة</label>
      <label class="cb-item"><input type="checkbox" value="total_paid" checked> المدفوع</label>
      <label class="cb-item"><input type="checkbox" value="remaining" checked> الباقي</label>
      <label class="cb-item"><input type="checkbox" value="discount"> الحسم</label>
      <label class="cb-item"><input type="checkbox" value="description"> الوصف / الملاحظات</label>
    </div>
  </div>

  <div class="card">
    <h2>خيارات التقرير</h2>
    <label class="cb-item" style="margin-bottom:8px"><input type="checkbox" id="inc_financial" checked> تضمين الملخص المالي</label>
    <label class="cb-item" style="margin-bottom:12px"><input type="checkbox" id="inc_labs" checked> تضمين أعمال المخبر</label>

    <label>ترتيب وتجميع الجلسات</label>
    <select id="grouping">
      <option value="date">حسب التاريخ</option>
      <option value="tooth">حسب السن (مجموعات)</option>
    </select>

    <label>وضع الصور</label>
    <select id="img_placement">
      <option value="none">بدون صور</option>
      <option value="inline">بجانب الجلسة المقابلة</option>
      <option value="end_group">في نهاية كل مجموعة</option>
      <option value="end_report">في نهاية التقرير</option>
    </select>

    <label>وصف عام للتقرير (اختياري)</label>
    <textarea id="report_desc" placeholder="مثال: تقرير شامل لمتابعة علاج جذور السن..."></textarea>
  </div>

  <div class="card" id="sessions_panel" style="display:none">
    <h2>الجلسات — وصف وصور</h2>
    <div class="info">بعد اختيار المريض، تظهر جلساته هنا. يمكنك إضافة وصف لكل جلسة واختيار صور من ألبوم المريض.</div>
    <div id="sessions_list"></div>
  </div>

    <label class="cb-item" style="margin-bottom:8px"><input type="checkbox" id="save_report" checked> حفظ التقرير في ملف المريض تلقائياً</label>

    <div class="loading" id="loading_pt">⏳ جاري إنشاء التقرير...</div>
    <button class="btn btn-green btn-full" onclick="genPatient()">📄 إنشاء تقرير PDF</button>
</div>

<!-- ══════ FINANCIAL REPORT PANEL ══════ -->
<div class="panel" id="panel-financial">
  <div class="card">
    <h2>التقرير المالي</h2>
    <label>الفترة الزمنية</label>
    <select id="sel_month">
      <option value="">— إجمالي كل الفترات —</option>
      {month_opts}
    </select>

    <label class="cb-item" style="margin-bottom:8px"><input type="checkbox" id="fin_by_type" checked> توزيع حسب نوع المعالجة</label>
    <label class="cb-item" style="margin-bottom:8px"><input type="checkbox" id="fin_by_pt"> توزيع حسب المريض</label>
    <label class="cb-item" style="margin-bottom:12px"><input type="checkbox" id="fin_details" checked> تفاصيل جلسات فردية</label>

    <label>وصف عام للتقرير (اختياري)</label>
    <textarea id="fin_report_desc" placeholder="مثال: تقرير مالي لمراجعة الحسابات الشهرية..."></textarea>

    <div class="loading" id="loading_fin">⏳ جاري إنشاء التقرير...</div>
    <button class="btn btn-blue btn-full" onclick="genFinancial()">📊 إنشاء التقرير المالي</button>
  </div>
</div>

<div class="card" style="font-size:12px;color:#666;margin-top:8px">
  <p>لعرض الخط العربي بشكل صحيح تأكد من وجود ملف الخط: <code>~/NotoNaskhArabic-Regular.ttf</code></p>
  <p style="margin-top:4px">تحميل الخط: <code>wget -q https://github.com/googlefonts/noto-fonts/raw/main/hinted/ttf/NotoNaskhArabic/NotoNaskhArabic-Regular.ttf -P ~/</code></p>
</div>

<!-- ══════ SAVED REPORTS PANEL ══════ -->
<div class="panel" id="panel-saved">
  <div class="card">
    <h2>📁 التقارير المحفوظة</h2>
    <label>ابحث عن مريض</label>
    <input type="text" id="saved_search" placeholder="اكتب اسم أو رقم..." oninput="filterSavedPts(this.value)" autocomplete="off">
    <div id="saved_pt_list" style="max-height:200px;overflow-y:auto;border:1px solid #eee;border-radius:6px;display:none;margin-bottom:10px"></div>
    <div id="saved_pt_name" style="color:#1a6b3c;font-weight:bold;padding:6px 0;min-height:24px"></div>
  </div>
  <div id="saved_reports_box" style="display:none">
    <div class="card">
      <h2>📄 التقارير المتوفرة <button class="btn btn-gray btn-sm" onclick="loadSavedReports()" style="margin-right:8px">🔄 تحديث</button></h2>
      <div id="saved_reports_list"><p style="color:#999;text-align:center;padding:16px">اختر مريضاً لعرض تقاريره</p></div>
    </div>
  </div>
</div>

<script>
var PTS   = {pts_json};
var SESS  = {sess_json};   // {patient_id: [{id,date,treatment,tooth,images:[path,...]}]}
var CUR_PID = null;

// ── Tabs ──────────────────────────────────────────────────
function switchTab(name) {
  document.querySelectorAll('.tab-btn').forEach(function(b){ b.classList.remove('active'); });
  document.querySelectorAll('.panel').forEach(function(p){ p.classList.remove('active'); });
  event.target.classList.add('active');
  document.getElementById('panel-' + name).classList.add('active');
}

// ── Patient search ────────────────────────────────────────
function filterPts(q) {
  var ql  = q.trim().toLowerCase();
  var box = document.getElementById('pt_list');
  if (!ql) { box.style.display='none'; return; }
  var res = PTS.filter(function(p) {
    return p.n.toLowerCase().includes(ql) || String(p.num).startsWith(ql);
  }).slice(0,15);
  if (!res.length) { box.style.display='none'; return; }
  box.innerHTML = '';
  res.forEach(function(p) {
    var d = document.createElement('div');
    d.className = 'pt-row';
    d.innerHTML = '<span class="pt-num">' + p.num + '</span>' + p.n;
    d.onclick = function() {
      document.getElementById('sel_pid').value   = p.id;
      document.getElementById('sel_name').textContent = p.num + ' — ' + p.n;
      document.getElementById('pt_search').value = p.n;
      box.style.display = 'none';
      CUR_PID = p.id;
      renderSessions(p.id);
    };
    box.appendChild(d);
  });
  box.style.display = 'block';
}

document.addEventListener('click', function(e) {
  if (e.target.id !== 'pt_search') document.getElementById('pt_list').style.display = 'none';
});

// ── Sessions render ───────────────────────────────────────
function renderSessions(pid) {
  var panel    = document.getElementById('sessions_panel');
  var listEl   = document.getElementById('sessions_list');
  var placement = document.getElementById('img_placement').value;
  panel.style.display = 'block';
  listEl.innerHTML    = '';
  var sessions = SESS[pid] || [];
  if (!sessions.length) {
    listEl.innerHTML = '<p style="color:#999;font-size:13px">لا توجد جلسات مسجلة لهذا المريض</p>';
    return;
  }
  sessions.forEach(function(s) {
    var showImgs = (placement !== 'none') && s.images && s.images.length > 0;
    var html = '<div class="sess-card" data-sid="' + s.id + '">';
    html += '<div class="sess-card-hdr">';
    html += '<span>' + (s.date||'').substring(0,10) + ' — ' + (s.treatment||'') + ' — سن ' + (s.tooth||'') + '</span>';
    html += '</div>';
    html += '<textarea class="img-desc-input" placeholder="وصف هذه الجلسة (اختياري)" data-role="sess-desc" rows="2"></textarea>';
    if (showImgs) {
      html += '<div style="font-size:12px;color:#888;margin-bottom:4px">اختر الصور المراد تضمينها:</div>';
      html += '<div class="img-pick-row">';
      s.images.forEach(function(imgPath, idx) {
        html += '<div class="img-thumb" data-path="' + imgPath + '" data-idx="' + idx + '" onclick="toggleImg(this)">';
        html += '<img src="/thumb?path=' + encodeURIComponent(imgPath) + '" title="' + imgPath + '">';
        html += '<input class="img-desc-input" placeholder="وصف الصورة" data-role="img-desc" style="display:none" onclick="event.stopPropagation()">';
        html += '</div>';
      });
      html += '</div>';
    }
    html += '</div>';
    listEl.insertAdjacentHTML('beforeend', html);
  });
}

function toggleImg(el) {
  el.classList.toggle('selected');
  var descInput = el.querySelector('[data-role="img-desc"]');
  descInput.style.display = el.classList.contains('selected') ? 'block' : 'none';
}

// Re-render when placement changes
document.addEventListener('DOMContentLoaded', function() {
  document.getElementById('img_placement').addEventListener('change', function() {
    if (CUR_PID) renderSessions(CUR_PID);
  });
});

// ── Collect form data ─────────────────────────────────────
function collectPatientOpts() {
  var pid = document.getElementById('sel_pid').value;
  if (!pid) { alert('الرجاء اختيار مريض أولاً'); return null; }

  var ptFields   = Array.from(document.querySelectorAll('#pt_fields input:checked')).map(function(x){ return x.value; });
  var sessFields = Array.from(document.querySelectorAll('#sess_fields input:checked')).map(function(x){ return x.value; });
  var grouping   = document.getElementById('grouping').value;
  var placement  = document.getElementById('img_placement').value;
  var reportDesc = document.getElementById('report_desc').value.trim();
  var incFin     = document.getElementById('inc_financial').checked;
  var incLabs    = document.getElementById('inc_labs').checked;

  // Per-session opts
  var sessOpts = [];
  document.querySelectorAll('.sess-card').forEach(function(card) {
    var sid  = card.getAttribute('data-sid');
    var desc = (card.querySelector('[data-role="sess-desc"]') || {}).value || '';
    var imgs = [];
    card.querySelectorAll('.img-thumb.selected').forEach(function(th) {
      var imgPath = th.getAttribute('data-path');
      var imgDesc = (th.querySelector('[data-role="img-desc"]') || {}).value || '';
      imgs.push({path: imgPath, desc: imgDesc});
    });
    if (desc || imgs.length) {
      sessOpts.push({session_id: sid, desc: desc, images: imgs});
    }
  });

  return {
    patient_id:      parseInt(pid),
    patient_fields:  ptFields,
    session_fields:  sessFields,
    include_financial: incFin,
    include_labs:    incLabs,
    grouping:        grouping,
    image_placement: placement,
    report_desc:     reportDesc,
    sessions_opts:   sessOpts
  };
}

function genPatient() {
  var opts = collectPatientOpts();
  if (!opts) return;
  opts.save_report = document.getElementById('save_report') ? document.getElementById('save_report').checked : true;
  document.getElementById('loading_pt').style.display = 'block';
  fetch('/report/patient', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify(opts)
  }).then(function(r) {
    if (!r.ok) return r.text().then(function(t){ throw new Error(t); });
    return r.blob();
  }).then(function(blob) {
    document.getElementById('loading_pt').style.display = 'none';
    var url = URL.createObjectURL(blob);
    window.open(url, '_blank');
  }).catch(function(e) {
    document.getElementById('loading_pt').style.display = 'none';
    alert('خطأ: ' + e.message);
  });
}

// ── Saved Reports Tab ─────────────────────────────────────
var SAVED_PID = null;

function filterSavedPts(q) {
  var ql = q.trim().toLowerCase();
  var box = document.getElementById('saved_pt_list');
  if (!ql) { box.style.display='none'; return; }
  var res = PTS.filter(function(p) {
    return p.n.toLowerCase().includes(ql) || String(p.num).startsWith(ql);
  }).slice(0,15);
  if (!res.length) { box.style.display='none'; return; }
  box.innerHTML = '';
  res.forEach(function(p) {
    var d = document.createElement('div');
    d.className = 'pt-row';
    d.innerHTML = '<span class="pt-num">' + p.num + '</span>' + p.n;
    d.onclick = function() {
      SAVED_PID = p.id;
      document.getElementById('saved_pt_name').textContent = p.num + ' — ' + p.n;
      document.getElementById('saved_search').value = p.n;
      box.style.display = 'none';
      loadSavedReports();
    };
    box.appendChild(d);
  });
  box.style.display = 'block';
}

document.addEventListener('click', function(e) {
  if (e.target.id !== 'saved_search') document.getElementById('saved_pt_list').style.display = 'none';
});

function loadSavedReports() {
  if (!SAVED_PID) return;
  var box = document.getElementById('saved_reports_box');
  var list = document.getElementById('saved_reports_list');
  box.style.display = 'block';
  list.innerHTML = '<p style="color:#999;text-align:center;padding:16px">⏳ جاري التحميل...</p>';
  fetch('/reports/list/' + SAVED_PID)
    .then(function(r){ return r.json(); })
    .then(function(data) {
      if (!data.reports || !data.reports.length) {
        list.innerHTML = '<p style="color:#999;text-align:center;padding:16px">لا توجد تقارير محفوظة لهذا المريض</p>';
        return;
      }
      var html = '<table style="width:100%;border-collapse:collapse;font-size:13px">' +
        '<tr><th style="text-align:right;padding:8px;background:#1a6b3c;color:white">اسم الملف</th>' +
        '<th style="text-align:right;padding:8px;background:#1a6b3c;color:white">التاريخ</th>' +
        '<th style="text-align:right;padding:8px;background:#1a6b3c;color:white">الحجم</th>' +
        '<th style="padding:8px;background:#1a6b3c"></th></tr>';
      data.reports.forEach(function(r, i) {
        var bg = i % 2 === 0 ? '#fff' : '#f8f9fa';
        html += '<tr style="background:' + bg + '">' +
          '<td style="padding:7px 10px">' + r.filename + '</td>' +
          '<td style="padding:7px 10px">' + r.date + '</td>' +
          '<td style="padding:7px 10px">' + r.size_kb + ' KB</td>' +
          '<td style="padding:7px 10px;white-space:nowrap">' +
            '<a href="/reports/get/' + SAVED_PID + '/' + encodeURIComponent(r.filename) + '" target="_blank" class="btn btn-blue btn-sm">فتح</a> ' +
            '<a href="/reports/get/' + SAVED_PID + '/' + encodeURIComponent(r.filename) + '" download="' + r.filename + '" class="btn btn-green btn-sm">تحميل</a> ' +
            '<button onclick="delReport(' + SAVED_PID + ',\'' + r.filename.replace(/'/g,"\\'") + '\')" class="btn btn-red btn-sm">حذف</button>' +
          '</td></tr>';
      });
      html += '</table>';
      list.innerHTML = html;
    })
    .catch(function(e) {
      list.innerHTML = '<p style="color:red;padding:16px">خطأ: ' + e.message + '</p>';
    });
}

function delReport(pid, filename) {
  if (!confirm('حذف هذا التقرير نهائياً؟')) return;
  fetch('/reports/delete/' + pid + '/' + encodeURIComponent(filename), {method: 'POST'})
    .then(function(r){ return r.json(); })
    .then(function(d) {
      if (d.ok) loadSavedReports();
      else alert('خطأ في الحذف: ' + (d.error || ''));
    });
}


function genFinancial() {
  var m    = document.getElementById('sel_month').value;
  var opts = {
    report_desc:      document.getElementById('fin_report_desc').value.trim(),
    include_by_type:  document.getElementById('fin_by_type').checked,
    include_by_patient: document.getElementById('fin_by_pt').checked,
    include_details:  document.getElementById('fin_details').checked
  };
  if (m) {
    var parts = m.split('-');
    opts.year  = parseInt(parts[0]);
    opts.month = parseInt(parts[1]);
  }
  document.getElementById('loading_fin').style.display = 'block';
  fetch('/report/financial', {
    method: 'POST',
    headers: {'Content-Type': 'application/json'},
    body: JSON.stringify(opts)
  }).then(function(r) {
    if (!r.ok) return r.text().then(function(t){ throw new Error(t); });
    return r.blob();
  }).then(function(blob) {
    document.getElementById('loading_fin').style.display = 'none';
    var url = URL.createObjectURL(blob);
    window.open(url, '_blank');
  }).catch(function(e) {
    document.getElementById('loading_fin').style.display = 'none';
    alert('خطأ: ' + e.message);
  });
}
</script>
</body>
</html>'''


# ── HTTP Handler ─────────────────────────────────────────────
class ReportHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args): pass

    def send_pdf(self, data):
        self.send_response(200)
        self.send_header('Content-Type', 'application/pdf')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Content-Disposition', 'inline; filename="report.pdf"')
        self.end_headers()
        self.wfile.write(data)

    def send_json_error(self, code, msg):
        body = json.dumps({'error': msg}).encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        parsed = urlparse(self.path)
        path   = parsed.path.rstrip('/')

        try:
            # Thumbnail endpoint
            if path == '/thumb':
                qs    = parse_qs(parsed.query)
                fpath = qs.get('path', [''])[0]
                if os.path.exists(fpath) and fpath.lower().endswith(('.jpg','.jpeg','.png')):
                    with open(fpath, 'rb') as f:
                        data = f.read()
                    self.send_response(200)
                    self.send_header('Content-Type', 'image/jpeg')
                    self.send_header('Content-Length', str(len(data)))
                    self.end_headers()
                    self.wfile.write(data)
                else:
                    self.send_error(404, 'Image not found')
                return

            # ── Saved reports: list ──────────────────────────────
            m = re.match(r'^/reports/list/(\d+)$', path)
            if m:
                pid = int(m.group(1))
                reports = list_patient_reports(pid)
                body = json.dumps({'reports': reports}, ensure_ascii=False).encode('utf-8')
                self.send_response(200)
                self.send_header('Content-Type', 'application/json; charset=utf-8')
                self.send_header('Content-Length', str(len(body)))
                self.end_headers()
                self.wfile.write(body)
                return

            # ── Saved reports: serve/download ────────────────────
            m = re.match(r'^/reports/get/(\d+)/(.+)$', path)
            if m:
                pid = int(m.group(1))
                from urllib.parse import unquote as _uq
                fname = _uq(m.group(2))
                # Security: no path traversal
                if '/' in fname or '\\' in fname or '..' in fname:
                    self.send_error(400, 'Invalid filename')
                    return
                fpath = os.path.join(REPORTS_DIR, str(pid), fname)
                if not os.path.isfile(fpath):
                    self.send_error(404, 'Report not found')
                    return
                with open(fpath, 'rb') as f:
                    data = f.read()
                self.send_response(200)
                self.send_header('Content-Type', 'application/pdf')
                self.send_header('Content-Length', str(len(data)))
                self.send_header('Content-Disposition', f'inline; filename="{fname}"')
                self.end_headers()
                self.wfile.write(data)
                return

            # Main page
            conn = get_db()
            pts  = conn.execute(
                "SELECT id, patient_number, first_name, family_name FROM patients "
                "ORDER BY patient_number+0 DESC LIMIT 500").fetchall()
            pts_list = [{"id": p['id'], "num": p['patient_number'],
                         "n": f"{p['first_name'] or ''} {p['family_name'] or ''}".strip()} for p in pts]

            # Build session map {patient_id: [...]}
            sess_map = {}
            pt_photos_map = {}  # patient_id -> [paths]
            sessions_all = conn.execute(
                "SELECT s.id, s.patient_number, s.start_datetime, s.treatment_type, s.tooth_number, "
                "       p.id as pid "
                "FROM sessions s LEFT JOIN patients p ON s.patient_number=p.patient_number "
                "ORDER BY s.start_datetime DESC").fetchall()
            for sx in sessions_all:
                pid = str(sx['pid']) if sx['pid'] else None
                if not pid: continue
                if pid not in sess_map:
                    sess_map[pid] = []
                    # Patient-level photos (once per patient)
                    pt_photos_map[pid] = load_session_images(int(pid))
                # Session-level photos
                img_paths = load_session_images(int(pid), sx['id'])
                sess_map[pid].append({
                    "id":        sx['id'],
                    "date":      sx['start_datetime'] or '',
                    "treatment": sx['treatment_type'] or '',
                    "tooth":     sx['tooth_number'] or '',
                    "images":    img_paths
                })

            months = conn.execute(
                "SELECT DISTINCT strftime('%Y-%m', start_datetime) as m "
                "FROM sessions WHERE start_datetime IS NOT NULL ORDER BY m DESC").fetchall()
            month_opts = '\n'.join(f'<option value="{r["m"]}">{r["m"]}</option>' for r in months)
            conn.close()

            html = HTML_PAGE.replace('{pts_json}',   json.dumps(pts_list,  ensure_ascii=False)) \
                            .replace('{sess_json}',  json.dumps(sess_map,  ensure_ascii=False)) \
                            .replace('{month_opts}', month_opts)

            body = html.encode('utf-8')
            self.send_response(200)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        except Exception as ex:
            err = f'<h2>خطأ: {ex}</h2>'.encode('utf-8')
            self.send_response(500)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.end_headers()
            self.wfile.write(err)

    def do_POST(self):
        path = urlparse(self.path).path.rstrip('/')
        length = int(self.headers.get('Content-Length', 0))
        body   = self.rfile.read(length)

        # ── Saved reports: delete ────────────────────────────────
        m = re.match(r'^/reports/delete/(\d+)/(.+)$', path)
        if m:
            pid = int(m.group(1))
            from urllib.parse import unquote as _uq
            fname = _uq(m.group(2))
            ok = delete_patient_report(pid, fname)
            resp = json.dumps({'ok': ok}).encode('utf-8')
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Content-Length', str(len(resp)))
            self.end_headers()
            self.wfile.write(resp)
            return

        try:
            opts = json.loads(body.decode('utf-8'))
        except Exception:
            self.send_json_error(400, 'Invalid JSON')
            return

        try:
            if path == '/report/patient':
                pdf_data, err = build_patient_report(opts)
                if err:
                    self.send_json_error(400, err)
                    return
                # Auto-save to patient folder if requested
                if opts.get('save_report', True) and pdf_data:
                    pid = opts.get('patient_id')
                    label = opts.get('report_desc', '')
                    if pid:
                        save_patient_report(pid, pdf_data, label)
                self.send_pdf(pdf_data)
            elif path == '/report/financial':
                pdf_data, err = build_financial_report(opts)
                if err:
                    self.send_json_error(400, err)
                else:
                    self.send_pdf(pdf_data)
            else:
                self.send_json_error(404, 'Unknown endpoint')

        except Exception as ex:
            self.send_json_error(500, str(ex))


# ── Entry point ──────────────────────────────────────────────
def run_report_server():

    requirements = {
        'reportlab':       'reportlab',
        'arabic_reshaper': 'arabic-reshaper',
        'bidi':            'python-bidi'
    }
    missing = []
    for mod, pkg in requirements.items():
        try:
            __import__(mod)
        except ImportError:
            missing.append(pkg)
    if missing:
        print("[Reports] Required packaged modules are missing: " + ", ".join(missing))
        return

    srv = ThreadingHTTPServer(('0.0.0.0', REPORT_PORT), ReportHandler)
    print(f"[Reports] Report server running at http://127.0.0.1:{REPORT_PORT}")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")



# ══════════════════════════════════════════════════════════════════
# mDNS RESPONDER (merged from mdns_server.py — best-effort clinic.local
# advertising, started as a background thread from main())
# ══════════════════════════════════════════════════════════════════
HOSTNAME     = "clinic"          # advertised as clinic.local
CLINIC_PORT  = 5000              # for SRV/PTR records (informational)
MDNS_ADDR    = "224.0.0.251"
MDNS_PORT    = 5353
TTL          = 120               # seconds for DNS records

# ── DNS helpers ──────────────────────────────────────────────

def encode_name(name):
    """Encode a DNS name (e.g. 'clinic.local') into wire format."""
    parts = []
    for label in name.split('.'):
        enc = label.encode('utf-8')
        parts.append(bytes([len(enc)]) + enc)
    parts.append(b'\x00')
    return b''.join(parts)


def build_a_record(hostname_fqdn, ip_str):
    """Build a DNS A record response packet."""
    # Transaction ID=0, Flags=0x8400 (response, authoritative)
    # Questions=0, Answers=1, Authority=0, Additional=0
    header = struct.pack('!HHHHHH', 0, 0x8400, 0, 1, 0, 0)

    name   = encode_name(hostname_fqdn)
    rtype  = 1   # A
    rclass = 0x8001  # IN + cache-flush bit
    rddata = socket.inet_aton(ip_str)
    rdata  = struct.pack('!HHI', rtype, rclass, TTL) + struct.pack('!H', len(rddata)) + rddata

    return header + name + rdata


def parse_mdns_query(data):
    """
    Minimally parse an mDNS query packet.
    Returns list of queried names (strings) or [] on failure.
    """
    try:
        if len(data) < 12:
            return []
        flags = struct.unpack('!H', data[2:4])[0]
        if flags & 0x8000:   # it's a response, not a query
            return []
        qcount = struct.unpack('!H', data[4:6])[0]
        pos = 12
        names = []
        for _ in range(qcount):
            labels = []
            while pos < len(data):
                length = data[pos]
                pos += 1
                if length == 0:
                    break
                if length & 0xC0 == 0xC0:  # pointer
                    pos += 1
                    break
                labels.append(data[pos:pos+length].decode('utf-8', 'replace'))
                pos += length
            names.append('.'.join(labels).lower())
            pos += 4  # skip QTYPE + QCLASS
        return names
    except Exception:
        return []


def get_local_ips():
    """Return list of non-loopback IPv4 addresses."""
    ips = []
    # Try ifconfig first (Termux)
    try:
        out = subprocess.run(['ifconfig'], capture_output=True, text=True, timeout=5).stdout
        for m in re.finditer(r'inet (?:addr:)?(\d+\.\d+\.\d+\.\d+)', out):
            ip = m.group(1)
            if not ip.startswith('127.'):
                ips.append(ip)
    except Exception:
        pass
    # Fallback: ip addr
    if not ips:
        try:
            out = subprocess.run(['ip', 'addr'], capture_output=True, text=True, timeout=5).stdout
            for m in re.finditer(r'inet (\d+\.\d+\.\d+\.\d+)', out):
                ip = m.group(1)
                if not ip.startswith('127.'):
                    ips.append(ip)
        except Exception:
            pass
    # Last resort
    if not ips:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(('8.8.8.8', 80))
            ips.append(s.getsockname()[0])
            s.close()
        except Exception:
            pass
    return list(dict.fromkeys(ips))  # deduplicate preserving order


# ── mDNS listener ────────────────────────────────────────────

class MDNSResponder(threading.Thread):
    def __init__(self):
        super().__init__(daemon=True)
        self.running = True
        self.fqdn    = f"{HOSTNAME}.local"
        self.sock    = None

    def _make_socket(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        except AttributeError:
            pass
        sock.bind(('', MDNS_PORT))
        # Join multicast group on all interfaces
        mreq = struct.pack('4s4s', socket.inet_aton(MDNS_ADDR), socket.inet_aton('0.0.0.0'))
        sock.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
        sock.settimeout(2.0)
        return sock

    def announce(self):
        """Send unsolicited announcement so devices discover us immediately."""
        ips = get_local_ips()
        if not ips or not self.sock:
            return
        for ip in ips:
            pkt = build_a_record(self.fqdn, ip)
            try:
                self.sock.sendto(pkt, (MDNS_ADDR, MDNS_PORT))
            except Exception:
                pass

    def run(self):
        while self.running:
            try:
                self.sock = self._make_socket()
                print(f"[mDNS] Listening on port {MDNS_PORT} — advertising {self.fqdn}")
                self.announce()
                last_announce = time.time()

                while self.running:
                    # Periodic re-announcement every TTL/2 seconds
                    if time.time() - last_announce > TTL / 2:
                        self.announce()
                        last_announce = time.time()

                    try:
                        data, addr = self.sock.recvfrom(4096)
                    except socket.timeout:
                        continue
                    except Exception:
                        break

                    queried = parse_mdns_query(data)
                    fqdn_lower = self.fqdn.lower()
                    if any(fqdn_lower in q or q in fqdn_lower for q in queried):
                        ips = get_local_ips()
                        for ip in ips:
                            pkt = build_a_record(self.fqdn, ip)
                            try:
                                # Respond both to querier and multicast
                                self.sock.sendto(pkt, addr)
                                self.sock.sendto(pkt, (MDNS_ADDR, MDNS_PORT))
                            except Exception:
                                pass

            except Exception as ex:
                print(f"[mDNS] Socket error: {ex} — retrying in 5s")
                time.sleep(5)
            finally:
                try:
                    if self.sock:
                        self.sock.close()
                except Exception:
                    pass

    def stop(self):
        self.running = False


# ── Main ─────────────────────────────────────────────────────

def start_mdns_responder():
    """Start the mDNS responder as a background daemon thread (best-effort — .local
    resolution support varies by Android/Chrome version, so this is a bonus, not
    the primary way to reach the clinic server from other devices)."""
    ips = get_local_ips()
    print("[mDNS]", f"advertising {HOSTNAME}.local", ("-> " + ", ".join(ips)) if ips else "(no IP yet)")
    responder = MDNSResponder()
    responder.start()
    return responder



# ══════════════════════════════════════════════════════════════════
# NETWORK / STARTUP HELPERS (original clinic_server.py code below)
# ══════════════════════════════════════════════════════════════════
def get_ifconfig_ips():
    import subprocess, re
    results = []
    EXCLUDED = {"10.2.0.1", "10.2.0.2", "10.2.0.3"}
    HOTSPOT_IFACES = {"ap0", "swlan0", "wlan1", "rndis0", "softap0"}
    HOTSPOT_PREFIXES = ("172.29.", "192.168.43.", "10.241.")
    try:
        out = subprocess.run(["ifconfig"], capture_output=True, text=True).stdout
        current_iface = ""
        for line in out.splitlines():
            iface_m = re.match(r'^(\S+)', line)
            if iface_m and not line.startswith(' ') and not line.startswith('\t'):
                current_iface = iface_m.group(1).rstrip(':')
            ip_m = re.search(r'inet (\d+\.\d+\.\d+\.\d+)', line)
            if ip_m:
                ip = ip_m.group(1)
                if ip.startswith("127.") or ip in EXCLUDED:
                    continue
                is_hotspot = (current_iface in HOTSPOT_IFACES or
                              any(ip.startswith(p) for p in HOTSPOT_PREFIXES))
                results.append((ip, current_iface, is_hotspot))
    except Exception:
        pass
    return results

def get_all_ips():
    """Return all usable non-loopback IPs with their interface names."""
    import subprocess, re, socket
    EXCLUDED = {"10.2.0.1", "10.2.0.2", "10.2.0.3"}
    # Android hotspot interfaces: ap0, swlan0, wlan1, rndis0, softap0
    HOTSPOT_IFACES = {"ap0", "swlan0", "wlan1", "rndis0", "softap0", "wlan0:1"}
    results = get_ifconfig_ips()
    if results: return results
    results = []  # list of (ip, iface, is_hotspot)
    try:
        out = subprocess.run(["ip", "addr"], capture_output=True, text=True).stdout
        # Parse blocks: each interface starts with a number and name
        current_iface = ""
        for line in out.splitlines():
            m = re.match(r'^\d+:\s+(\S+?)[@:]', line)
            if m:
                current_iface = m.group(1).rstrip(':')
            ip_m = re.search(r'inet (\d+\.\d+\.\d+\.\d+)', line)
            if ip_m:
                ip = ip_m.group(1)
                if ip.startswith("127.") or ip in EXCLUDED:
                    continue
                is_hotspot = current_iface in HOTSPOT_IFACES or ip.startswith("172.29.")
                results.append((ip, current_iface, is_hotspot))
    except Exception:
        pass
    # Fallback via socket
    if not results:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("8.8.8.8", 80))
            ip = s.getsockname()[0]; s.close()
            if not ip.startswith("127."):
                results.append((ip, "default", False))
        except Exception:
            pass
    return results

def get_ip():
    """Return the best single IP for display — prefers hotspot/WiFi."""
    all_ips = get_all_ips()
    # Prefer hotspot interfaces first
    for ip, iface, is_hotspot in all_ips:
        if is_hotspot:
            return ip
    # Then 192.168.x.x (connected WiFi)
    for ip, iface, is_hotspot in all_ips:
        if ip.startswith("192.168."):
            return ip
    # Then anything else
    for ip, iface, is_hotspot in all_ips:
        return ip
    return "10.241.32.59"

def bootstrap_core_tables(c):
    """Create the core tables if this is a brand-new install with no database yet.
    This is the exact schema from the original setup_clinic.py (now folded into this
    single file — that script is no longer needed). Uses IF NOT EXISTS everywhere,
    so on an existing clinic.db (with real patient data) this is a complete no-op —
    it never alters or touches a table that already exists. Newer columns added since
    setup_clinic.py was written are added afterwards by the ALTER TABLE migration loop
    below, which already tolerates 'duplicate column' errors."""
    c.executescript("""
    CREATE TABLE IF NOT EXISTS patients (
        id              INTEGER PRIMARY KEY AUTOINCREMENT,
        patient_number  INTEGER UNIQUE,
        first_name      TEXT NOT NULL,
        father_name     TEXT,
        mother_name     TEXT,
        family_name     TEXT,
        phone           TEXT,
        contact_info    TEXT,
        dob             TEXT,
        created_at      TEXT DEFAULT (datetime('now')),
        updated_at      TEXT DEFAULT (datetime('now'))
    );

    CREATE TABLE IF NOT EXISTS sessions (
        id                      INTEGER PRIMARY KEY AUTOINCREMENT,
        row_hash                TEXT UNIQUE,
        patient_number          INTEGER,
        patient_label           TEXT,
        start_datetime          TEXT,
        referring_doctor        TEXT,
        tooth_number            INTEGER,
        teeth_count             INTEGER,
        treatment_type          TEXT,
        endo_type               TEXT,
        endo_stage              TEXT,
        canal_count             INTEGER,
        canals_present          TEXT,
        len_b TEXT, ref_b TEXT, len_l TEXT, ref_l TEXT,
        len_p TEXT, ref_p TEXT, len_m TEXT, ref_m TEXT,
        len_d TEXT, ref_d TEXT, len_mb TEXT, ref_mb TEXT,
        len_ml TEXT, ref_ml TEXT, len_db TEXT, ref_db TEXT,
        len_dl TEXT, ref_dl TEXT, len_mb2 TEXT, ref_mb2 TEXT,
        len_mm TEXT, ref_mm TEXT, len_md TEXT, len_db2 TEXT, len_p2 TEXT,
        resto_type              TEXT,
        resto_material          TEXT,
        cavity_size             TEXT,
        prosthetic_stage        TEXT,
        prosthetic_work         TEXT,
        color                   TEXT,
        extraction_type         TEXT,
        surgery_type            TEXT,
        child_treatment_type    TEXT,
        child_treatment_stage   TEXT,
        features                TEXT,
        session_duration        TEXT,
        manual_cost             REAL,
        extra_costs             REAL,
        discount                REAL,
        paid_endo               REAL,
        paid_resto              REAL,
        paid_prosthetic         REAL,
        paid_extraction         REAL,
        paid_child              REAL,
        paid_surgery            REAL,
        paid_perio              REAL,
        paid_exam               REAL,
        total_cost               REAL,
        total_paid               REAL,
        remaining                REAL,
        description              TEXT,
        photo                    TEXT,
        auto_cost_endo          REAL,
        auto_cost_resto         REAL,
        auto_cost_crown         REAL,
        auto_cost_surgery       REAL,
        auto_cost_extraction    REAL,
        auto_cost_child         REAL,
        auto_cost_perio         REAL,
        created_at              TEXT DEFAULT (datetime('now')),
        updated_at              TEXT DEFAULT (datetime('now'))
    );

    CREATE TABLE IF NOT EXISTS lab_pricelist (
        id          INTEGER PRIMARY KEY AUTOINCREMENT,
        work_name   TEXT UNIQUE NOT NULL,
        cost_usd    REAL,
        created_at  TEXT DEFAULT (datetime('now')),
        updated_at  TEXT DEFAULT (datetime('now'))
    );

    CREATE TABLE IF NOT EXISTS lab_orders (
        id              INTEGER PRIMARY KEY AUTOINCREMENT,
        row_hash        TEXT UNIQUE,
        order_number    INTEGER,
        lab_name        TEXT,
        patient_label   TEXT,
        patient_number  INTEGER,
        work_type       TEXT,
        pieces_count    INTEGER,
        tooth_number    INTEGER,
        send_date       TEXT,
        session_ref     TEXT,
        price_yasser    REAL,
        paid_yasser     REAL,
        paid            REAL,
        total_price     REAL,
        created_at      TEXT DEFAULT (datetime('now')),
        updated_at      TEXT DEFAULT (datetime('now'))
    );

    CREATE TABLE IF NOT EXISTS sync_queue (
        id          INTEGER PRIMARY KEY AUTOINCREMENT,
        device_id   TEXT,
        action      TEXT,
        table_name  TEXT,
        row_data    TEXT,
        queued_at   TEXT DEFAULT (datetime('now')),
        synced      INTEGER DEFAULT 0
    );

    CREATE TABLE IF NOT EXISTS import_log (
        id            INTEGER PRIMARY KEY AUTOINCREMENT,
        filename      TEXT,
        rows_imported INTEGER,
        rows_skipped  INTEGER,
        imported_at   TEXT DEFAULT (datetime('now'))
    );

    CREATE INDEX IF NOT EXISTS idx_sessions_patient ON sessions(patient_number);
    CREATE INDEX IF NOT EXISTS idx_sessions_date ON sessions(start_datetime);
    CREATE INDEX IF NOT EXISTS idx_lab_patient ON lab_orders(patient_number);

    -- Remembers doctor names an admin deliberately deleted from /doctors, so the
    -- auto-import-from-sessions step doesn't silently bring them back.
    CREATE TABLE IF NOT EXISTS doctor_exclusions (name TEXT PRIMARY KEY, excluded_at TEXT);

    -- Official working-hour shifts per clinic per weekday. Multiple rows per day are
    -- allowed (e.g. a morning shift and an evening shift). day_of_week follows
    -- Python's date.weekday(): 0=Monday ... 6=Sunday. If a clinic has ZERO rows here
    -- at all, it is treated as fully open with no restriction (nothing is auto-closed).
    -- This table ONLY constrains the "find free slot" search — it never blocks manually
    -- entering a session/appointment at any time, including outside these hours.
    CREATE TABLE IF NOT EXISTS clinic_hours (
        id             INTEGER PRIMARY KEY AUTOINCREMENT,
        clinic_number  INTEGER NOT NULL,
        day_of_week    INTEGER NOT NULL,
        start_time     TEXT NOT NULL,
        end_time       TEXT NOT NULL
    );
    """)
    c.commit()


def migrate_db():
    """Add new columns to existing DB without breaking old data."""
    try:
        import sqlite3 as _sq
        c = _sq.connect(DB_PATH)
        bootstrap_core_tables(c)
        for sql in [
            # Existing columns
            "ALTER TABLE sessions ADD COLUMN resto_category TEXT",
            "ALTER TABLE sessions ADD COLUMN child_treatment_type TEXT",
            "ALTER TABLE sessions ADD COLUMN child_treatment_stage TEXT",
            # Features/tags columns
            "ALTER TABLE sessions ADD COLUMN features TEXT",
            "ALTER TABLE sessions ADD COLUMN photo_tag TEXT",
            "ALTER TABLE lab_orders ADD COLUMN features TEXT",
            "ALTER TABLE lab_orders ADD COLUMN photo_tag TEXT",
            "ALTER TABLE patients ADD COLUMN features TEXT",
            "ALTER TABLE patients ADD COLUMN photo_tag TEXT",
            # Canal detail columns (one per canal, stored as JSON blob)
            "ALTER TABLE sessions ADD COLUMN canal_details TEXT",
            # Session status: upcoming / completed / cancelled
            "ALTER TABLE sessions ADD COLUMN session_status TEXT",
            # Fix sessions that were accidentally set to 'upcoming' by a bad DEFAULT migration:
            # restore them to 'completed' if their datetime is already in the past
            "UPDATE sessions SET session_status='completed' WHERE session_status='upcoming' AND start_datetime IS NOT NULL AND start_datetime < datetime('now')",
            # Auto-compute status for ALL NULL-status sessions based on business logic:
            # - edited after start time → completed
            # - start in the past, never edited after start → cancelled
            # - start in the future → upcoming
            """UPDATE sessions SET session_status = CASE
                WHEN start_datetime IS NULL THEN 'completed'
                WHEN start_datetime > datetime('now') THEN 'upcoming'
                WHEN last_edited_at IS NOT NULL AND last_edited_at >= start_datetime THEN 'completed'
                WHEN start_datetime <= datetime('now') THEN 'cancelled'
                ELSE 'upcoming' END
               WHERE session_status IS NULL""",
            # Clinic number and session period
            "ALTER TABLE sessions ADD COLUMN clinic_number INTEGER DEFAULT 1",
            "ALTER TABLE sessions ADD COLUMN session_period INTEGER DEFAULT 30",
            "ALTER TABLE sessions ADD COLUMN reminder_sms_count INTEGER DEFAULT 0",
            "ALTER TABLE sessions ADD COLUMN payment_sms_sent INTEGER DEFAULT 0",
            "ALTER TABLE sessions ADD COLUMN doctor_reminder_sms_count INTEGER DEFAULT 0",
            "ALTER TABLE lab_orders ADD COLUMN lab_id INTEGER",
            "ALTER TABLE lab_orders ADD COLUMN lab_sms_sent_count INTEGER DEFAULT 0",
            "ALTER TABLE lab_pricelist ADD COLUMN lab_id INTEGER",
            "CREATE TABLE IF NOT EXISTS lab_accounts (id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL UNIQUE, phone TEXT, created_at TEXT DEFAULT (datetime('now')))",
            # Audit columns
            "ALTER TABLE sessions ADD COLUMN import_hash TEXT",
            "ALTER TABLE sessions ADD COLUMN created_by TEXT",
            "ALTER TABLE sessions ADD COLUMN created_at TEXT",
            "ALTER TABLE sessions ADD COLUMN last_edited_by TEXT",
            "ALTER TABLE sessions ADD COLUMN last_edited_at TEXT",
            "ALTER TABLE patients ADD COLUMN created_by TEXT",
            "ALTER TABLE patients ADD COLUMN created_at TEXT",
            "ALTER TABLE patients ADD COLUMN last_edited_by TEXT",
            "ALTER TABLE patients ADD COLUMN last_edited_at TEXT",
            "ALTER TABLE lab_orders ADD COLUMN created_by TEXT",
            "ALTER TABLE lab_orders ADD COLUMN created_at TEXT",
            "ALTER TABLE lab_orders ADD COLUMN last_edited_by TEXT",
            "ALTER TABLE lab_orders ADD COLUMN last_edited_at TEXT",
            # Supporting tables
            "CREATE TABLE IF NOT EXISTS choice_lists (list_key TEXT PRIMARY KEY, items_json TEXT)",
            """CREATE TABLE IF NOT EXISTS audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                action TEXT NOT NULL, table_name TEXT NOT NULL,
                record_id TEXT, user_name TEXT, details TEXT, ts TEXT NOT NULL
            )""",
            """CREATE TABLE IF NOT EXISTS import_hashes (
                hash TEXT PRIMARY KEY, imported_at TEXT NOT NULL, source_file TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                username TEXT UNIQUE NOT NULL,
                password_hash TEXT NOT NULL,
                display_name TEXT,
                role TEXT DEFAULT 'assistant',
                active INTEGER DEFAULT 1,
                created_at TEXT
            )""",
            "ALTER TABLE users ADD COLUMN role TEXT DEFAULT 'assistant'",
            """CREATE TABLE IF NOT EXISTS clinic_numbers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                clinic_number INTEGER UNIQUE NOT NULL,
                label TEXT,
                created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS inventory_entries (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                item_name TEXT NOT NULL,
                quantity TEXT,
                total_price REAL,
                paid REAL,
                entry_date TEXT,
                notes TEXT,
                supplier_id INTEGER,
                created_by TEXT, created_at TEXT,
                last_edited_by TEXT, last_edited_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS suppliers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                phone TEXT,
                address TEXT,
                notes TEXT,
                credit_limit REAL,
                created_at TEXT
            )""",
            "ALTER TABLE inventory_entries ADD COLUMN supplier_id INTEGER",
            """CREATE TABLE IF NOT EXISTS treasury_entries (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                entry_type TEXT NOT NULL,
                amount REAL NOT NULL,
                description TEXT,
                is_dev_purpose INTEGER DEFAULT 0,
                entry_date TEXT,
                created_by TEXT, created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS inventory_needed_items (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                item_text TEXT NOT NULL,
                created_by TEXT, created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS doctors (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL UNIQUE,
                created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS supplier_phones (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                supplier_id INTEGER NOT NULL,
                phone TEXT NOT NULL,
                label TEXT,
                created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS patient_photos (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                patient_id INTEGER NOT NULL,
                filename TEXT NOT NULL,
                caption TEXT,
                features TEXT,
                created_by TEXT, created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS inventory_contacts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                phone TEXT NOT NULL,
                created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS statistics_snapshots (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                period_type TEXT NOT NULL,
                period_key TEXT NOT NULL,
                data_json TEXT NOT NULL,
                created_by TEXT, created_at TEXT,
                UNIQUE(period_type, period_key)
            )""",
            """CREATE TABLE IF NOT EXISTS import_conflicts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                table_name TEXT NOT NULL,
                row_data_json TEXT NOT NULL,
                import_hash TEXT,
                reason TEXT,
                status TEXT DEFAULT 'pending',
                source_file TEXT,
                created_at TEXT,
                resolved_by TEXT, resolved_at TEXT, resolved_action TEXT
            )""",
            # ── Doctor commission accounts ──
            "ALTER TABLE doctors ADD COLUMN commission_percent REAL DEFAULT 0",
            "ALTER TABLE sessions ADD COLUMN commission_percent REAL",
            "ALTER TABLE sessions ADD COLUMN commission_amount REAL",
            """CREATE TABLE IF NOT EXISTS doctor_ledger (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                doctor_name TEXT NOT NULL,
                entry_type TEXT NOT NULL,
                amount REAL NOT NULL,
                session_id INTEGER,
                description TEXT,
                entry_date TEXT,
                created_by TEXT, created_at TEXT
            )""",
            "ALTER TABLE doctors ADD COLUMN phone TEXT",
            "ALTER TABLE doctors ADD COLUMN address TEXT",
            "ALTER TABLE doctors ADD COLUMN sort_order INTEGER DEFAULT 0",
            "ALTER TABLE lab_accounts ADD COLUMN sort_order INTEGER DEFAULT 0",
            "ALTER TABLE users ADD COLUMN linked_doctor_name TEXT",
            """CREATE TABLE IF NOT EXISTS app_settings (
                key TEXT PRIMARY KEY,
                value TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS staff_members (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                position TEXT,
                monthly_salary REAL DEFAULT 0,
                phone TEXT,
                notes TEXT,
                linked_username TEXT,
                active INTEGER DEFAULT 1,
                created_at TEXT
            )""",
            """CREATE TABLE IF NOT EXISTS staff_ledger (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                staff_id INTEGER NOT NULL,
                entry_type TEXT NOT NULL,
                amount REAL NOT NULL,
                period TEXT,
                description TEXT,
                entry_date TEXT,
                created_by TEXT, created_at TEXT
            )""",
            # المخطط السني: تشخيصات بطاقة المريض (مستقلة عن الجلسات، مؤرَّخة).
            # المعالجات الفعلية تبقى مخزَّنة في جدول sessions كما هي؛ هذا الجدول
            # يغطي فقط ما لم يكن له تمثيل سابق في قاعدة البيانات: التشخيص قبل العلاج.
            """CREATE TABLE IF NOT EXISTS tooth_diagnoses (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                patient_number INTEGER NOT NULL,
                tooth_number INTEGER NOT NULL,
                surface TEXT,
                status TEXT NOT NULL,
                event_date TEXT NOT NULL,
                created_by TEXT,
                created_at TEXT DEFAULT (datetime('now'))
            )""",
            # مزامنة المواعيد المستقبلية عبر SMS بين عدة أجهزة (بديل/تكميلي
            # لمزامنة sync_engine عبر الشبكة المحلية — يعمل حتى لو الجهاز الآخر
            # غير متصل بنفس الشبكة، طالما لديه استقبال شبكة الهاتف).
            """CREATE TABLE IF NOT EXISTS sms_sync_devices (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                phone_number TEXT NOT NULL,
                label TEXT,
                selected INTEGER DEFAULT 1,
                device_id TEXT,
                created_at TEXT
            )""",
            # يمنع إعادة معالجة نفس رسالة SMS (سواء وردت أثناء تشغيل البرنامج
            # أو كانت موجودة مسبقاً في صندوق الوارد قبل تشغيله).
            """CREATE TABLE IF NOT EXISTS sms_sync_seen (
                sms_key TEXT PRIMARY KEY,
                processed_at TEXT
            )""",
            # صندوق إرسال SMS: يُستخدم عندما لا يملك هذا الجهاز شريحة SIM —
            # يُخزَّن الطلب هنا بانتظار جهاز آخر (على نفس الواي فاي) يملك SIM
            # ليُرسل الرسالة بالنيابة، أو بانتظار توفر الواي فاي أصلاً.
            """CREATE TABLE IF NOT EXISTS sms_outbox (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                feature TEXT NOT NULL,
                phone_number TEXT NOT NULL,
                message TEXT NOT NULL,
                status TEXT DEFAULT 'pending',
                attempts INTEGER DEFAULT 0,
                created_at TEXT,
                last_attempt_at TEXT
            )""",
            # للتنصيبات القديمة التي أُنشئ فيها جدول sms_sync_devices قبل إضافة
            # عمود device_id — الآن التأكد من وجوده (يُتجاهَل الخطأ إن كان موجوداً أصلاً)
            "ALTER TABLE sms_sync_devices ADD COLUMN device_id TEXT",
        ]:
            try: c.execute(sql)
            except Exception: pass
        c.commit()
        # One-time migration from the former shared laboratory price list.
        try:
            _done = c.execute("SELECT 1 FROM app_settings WHERE key='lab_accounts_migrated'").fetchone()
        except Exception:
            _done = None
        if not _done:
            try:
                _old_prices = [dict(zip([x[1] for x in c.execute("PRAGMA table_info(lab_pricelist)").fetchall()], row)) for row in c.execute("SELECT * FROM lab_pricelist").fetchall()]
                _old_labs = [str(r[0]).strip() for r in c.execute("SELECT DISTINCT lab_name FROM lab_orders WHERE lab_name IS NOT NULL AND TRIM(lab_name)!=''").fetchall()]
                for _nm in _old_labs: c.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES(?)", (_nm,))
                c.execute("ALTER TABLE lab_pricelist RENAME TO lab_pricelist_old_shared")
                c.execute("CREATE TABLE lab_pricelist (id INTEGER PRIMARY KEY AUTOINCREMENT, lab_id INTEGER NOT NULL, work_name TEXT NOT NULL, cost_usd REAL, created_at TEXT DEFAULT (datetime('now')), updated_at TEXT DEFAULT (datetime('now')), UNIQUE(lab_id,work_name))")
                for _nm in _old_labs:
                    _acc = c.execute("SELECT id FROM lab_accounts WHERE name=?", (_nm,)).fetchone()
                    if not _acc: continue
                    c.execute("UPDATE lab_orders SET lab_id=? WHERE lab_id IS NULL AND TRIM(lab_name)=?", (_acc[0],_nm))
                    for _pr in _old_prices:
                        c.execute("INSERT OR IGNORE INTO lab_pricelist(lab_id,work_name,cost_usd) VALUES(?,?,?)", (_acc[0],_pr.get('work_name'),_pr.get('cost_usd')))
                # Preserve a legacy list even when no historical lab names exist.
                if not _old_labs and _old_prices:
                    c.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES('مخبر غير محدد')")
                    _acc=c.execute("SELECT id FROM lab_accounts WHERE name='مخبر غير محدد'").fetchone()
                    for _pr in _old_prices: c.execute("INSERT OR IGNORE INTO lab_pricelist(lab_id,work_name,cost_usd) VALUES(?,?,?)",(_acc[0],_pr.get('work_name'),_pr.get('cost_usd')))
                c.execute("INSERT OR REPLACE INTO app_settings(key,value) VALUES('lab_accounts_migrated','1')")
                c.commit()
            except Exception as _migration_error:
                print('[Lab account migration]', _migration_error)
                c.rollback()
        # Seed default admin user
        try:
            if c.execute("SELECT COUNT(*) FROM users").fetchone()[0] == 0:
                import hashlib as _hl
                c.execute(
                    "INSERT INTO users (username,password_hash,display_name,role,active,created_at) VALUES (?,?,?,?,1,datetime('now'))",
                    ('admin', _hl.md5('admin123'.encode()).hexdigest(), 'المدير', 'admin'))
                c.commit()
        except Exception: pass
        # Backfill role=admin for existing admin user
        try:
            c.execute("UPDATE users SET role='admin', active=1 WHERE username='admin'")
            c.commit()
        except Exception: pass
        # Seed default clinic number
        try:
            if c.execute("SELECT COUNT(*) FROM clinic_numbers").fetchone()[0] == 0:
                c.execute("INSERT INTO clinic_numbers (clinic_number,label,created_at) VALUES (1,'عيادة 1',datetime('now'))")
                c.commit()
        except Exception: pass
        c.close()
    except Exception: pass

# ══════════════════════════════════════════════════════════════════
# FIRST-RUN CSV IMPORT (merged from setup_clinic.py — that separate
# script is no longer needed; this runs automatically once, only when
# the database is brand new AND matching CSV files sit next to this
# script). Uses INSERT OR IGNORE against the UNIQUE constraints in the
# schema above, so it's safe to leave the CSVs in place / re-run.
# ══════════════════════════════════════════════════════════════════
import csv as _csv

def _csv_v(row, key):
    val = (row.get(key) or '').strip()
    return val if val else None

def _csv_vf(row, key):
    val = (row.get(key) or '').strip().replace(',', '')
    try: return float(val) if val else None
    except Exception: return None

def _csv_vi(row, key):
    val = (row.get(key) or '').strip().replace(',', '')
    try: return int(float(val)) if val else None
    except Exception: return None

def _read_csv(csv_dir, filename):
    fpath = os.path.join(csv_dir, filename)
    if not os.path.exists(fpath):
        return None, f"File not found: {fpath}"
    for enc in ['utf-8-sig', 'utf-8', 'utf-16', 'cp1256']:
        try:
            with open(fpath, 'r', encoding=enc) as f:
                rows = list(_csv.DictReader(f))
            return rows, None
        except Exception:
            continue
    return None, f"Could not read {filename}"

def _make_session_hash(row):
    key = f"{row.get('العيادة','').strip()}|{row.get('Start','').strip()}|{row.get('رقم السن المعالج','').strip()}"
    return hashlib.md5(key.encode('utf-8')).hexdigest()

def _import_patients_csv(conn, csv_dir):
    rows, err = _read_csv(csv_dir, "patients.csv")
    if err: print(f"[Import] SKIP patients: {err}"); return
    imported = skipped = 0
    for row in rows:
        try:
            conn.execute("""INSERT OR IGNORE INTO patients
                (patient_number, first_name, father_name, mother_name,
                 family_name, phone, contact_info, dob) VALUES (?,?,?,?,?,?,?,?)""",
                (_csv_vi(row,'رقم المريض'), _csv_v(row,'الاسم') or '', _csv_v(row,'اسم الأب'),
                 _csv_v(row,'اسم الأم'), _csv_v(row,'الكنية'), _csv_v(row,'رقم الهاتف'),
                 _csv_v(row,'معلومات الاتصال'), _csv_v(row,'تاريخ الميلاد')))
            if conn.execute("SELECT changes()").fetchone()[0]: imported += 1
            else: skipped += 1
        except Exception: skipped += 1
    conn.commit()
    conn.execute("INSERT INTO import_log(filename,rows_imported,rows_skipped) VALUES(?,?,?)",
                 ("patients.csv", imported, skipped)); conn.commit()
    print(f"[Import] Patients: {imported} imported, {skipped} skipped")

def _import_sessions_csv(conn, csv_dir):
    rows, err = _read_csv(csv_dir, "sessions.csv")
    if err: print(f"[Import] SKIP sessions: {err}"); return
    imported = skipped = errors = 0
    for row in rows:
        label = _csv_v(row, 'العيادة') or ''
        try: pnum = int(label.split()[0])
        except Exception: pnum = None
        row_hash = _make_session_hash(row)
        try:
            conn.execute("""INSERT OR IGNORE INTO sessions
                (row_hash, patient_number, patient_label, start_datetime,
                 referring_doctor, tooth_number, teeth_count, treatment_type,
                 endo_type, endo_stage, canal_count, canals_present,
                 len_b, ref_b, len_l, ref_l, len_p, ref_p, len_m, ref_m,
                 len_d, ref_d, len_mb, ref_mb, len_ml, ref_ml,
                 len_db, ref_db, len_dl, ref_dl, len_mb2, ref_mb2,
                 len_mm, ref_mm, len_md, len_db2, len_p2,
                 resto_type, resto_material, cavity_size,
                 prosthetic_stage, prosthetic_work, color,
                 extraction_type, surgery_type,
                 child_treatment_type, child_treatment_stage,
                 features, session_duration,
                 manual_cost, extra_costs, discount,
                 paid_endo, paid_resto, paid_prosthetic, paid_extraction,
                 paid_child, paid_surgery, paid_perio, paid_exam,
                 total_cost, total_paid, remaining, description, photo,
                 auto_cost_endo, auto_cost_resto, auto_cost_crown,
                 auto_cost_surgery, auto_cost_extraction,
                 auto_cost_child, auto_cost_perio)
                VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,
                        ?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,
                        ?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (row_hash, pnum, label, _csv_v(row,'Start'), _csv_v(row,'الطبيب المحول'),
                 _csv_vi(row,'رقم السن المعالج'), _csv_vi(row,'عدد الأسنان المعالجة'),
                 _csv_v(row,'المعالجة'), _csv_v(row,'نوع المعالجة اللبية'),
                 _csv_v(row,'مرحلة المعالجة اللبية'), _csv_vi(row,'عدد الأقنية'),
                 _csv_v(row,'الأقنية الموجودة'),
                 _csv_v(row,'طول B'), _csv_v(row,'النقطة المرجعية B'),
                 _csv_v(row,'طول L'), _csv_v(row,'النقطة المرجعية L'),
                 _csv_v(row,'طول P'), _csv_v(row,'النقطة المرجعية P'),
                 _csv_v(row,'طول M'), _csv_v(row,'النقطة المرجعية M'),
                 _csv_v(row,'طول D'), _csv_v(row,'النقطة المرجعية D'),
                 _csv_v(row,'طول MB'), _csv_v(row,'النقطة المرجعية MB'),
                 _csv_v(row,'طول ML'), _csv_v(row,'النقطة المرجعية ML'),
                 _csv_v(row,'طول DB'), _csv_v(row,'النقطة المرجعية DB'),
                 _csv_v(row,'طول DL'), _csv_v(row,'النقطة المرجعية DL'),
                 _csv_v(row,'طول MB2'), _csv_v(row,'النقطة المرجعية MB2'),
                 _csv_v(row,'طول MM'), _csv_v(row,'النقطة المرجعية MM'),
                 _csv_v(row,'طول MD'), _csv_v(row,'طول DB2'), _csv_v(row,'طول P2'),
                 _csv_v(row,'نوع المعالجة الترميمية'), _csv_v(row,'نوع المادة الترميمية'),
                 _csv_v(row,'حجم الحفرة الترميمية'), _csv_v(row,'مرحلة التعويض'),
                 _csv_v(row,'التعويض'), _csv_v(row,'اللون'), _csv_v(row,'نوع القلع'),
                 _csv_v(row,'نوع الجراحة'), _csv_v(row,'نوع معالجة الطفل'),
                 _csv_v(row,'مرحلة معالجة الطفل'), _csv_v(row,'سمات'),
                 _csv_v(row,'مدة الجلسة'), _csv_vf(row,'التكلفة اليدوية'),
                 _csv_vf(row,'تكاليف إضافية'), _csv_vf(row,'حسم'),
                 _csv_vf(row,'المدفوع للمعالجة اللبية'),
                 _csv_vf(row,'المدفوع للمعالجة الترميمية'),
                 _csv_vf(row,'المدفوع للمعالجة التعويضية'),
                 _csv_vf(row,'المدفوع للقلع'),
                 _csv_vf(row,'المدفوع للمعالجة للطفل'),
                 _csv_vf(row,'المدفوع للمعالجة الجراحية'),
                 _csv_vf(row,'المدفوع للمعالجة حول السنية'),
                 _csv_vf(row,'المدفوع للفحص'),
                 _csv_vf(row,'التكاليف'), _csv_vf(row,'المدفوع'), _csv_vf(row,'الباقي'),
                 _csv_v(row,'Description'), _csv_v(row,'صورة'),
                 _csv_vf(row,'تكلفة المعالجة اللبية المؤتمتة'),
                 _csv_vf(row,'تكلفة المعالجة الترميمية المؤتمتة'),
                 _csv_vf(row,'تكلفة المعالجة الترميميةالتيجانية المؤتمتة'),
                 _csv_vf(row,'تكلفة المعالجة الجراحية المؤتمتة'),
                 _csv_vf(row,'تكلفة معالجة القلع المؤتمتة'),
                 _csv_vf(row,'تكلفة معالجة الأطفال المؤتمتة'),
                 _csv_vf(row,'تكلفة المعالجة حول السنية المؤتمتة')))
            if conn.execute("SELECT changes()").fetchone()[0]: imported += 1
            else: skipped += 1
        except Exception: errors += 1
    conn.commit()
    conn.execute("INSERT INTO import_log(filename,rows_imported,rows_skipped) VALUES(?,?,?)",
                 ("sessions.csv", imported, skipped)); conn.commit()
    print(f"[Import] Sessions: {imported} imported, {skipped} skipped, {errors} errors")

def _import_lab_pricelist_csv(conn, csv_dir):
    rows, err = _read_csv(csv_dir, "lab_pricing.csv")
    if err: print(f"[Import] SKIP lab pricelist: {err}"); return
    imported = skipped = 0
    conn.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES('مخبر غير محدد')")
    _legacy_lab_id = conn.execute("SELECT id FROM lab_accounts WHERE name='مخبر غير محدد'").fetchone()[0]
    for row in rows:
        try:
            conn.execute("INSERT OR IGNORE INTO lab_pricelist (lab_id,work_name,cost_usd) VALUES (?,?,?)",
                         (_legacy_lab_id, _csv_v(row,'العمل'), _csv_vf(row,'التكلفة')))
            if conn.execute("SELECT changes()").fetchone()[0]: imported += 1
            else: skipped += 1
        except Exception: skipped += 1
    conn.commit()
    conn.execute("INSERT INTO import_log(filename,rows_imported,rows_skipped) VALUES(?,?,?)",
                 ("lab_pricing.csv", imported, skipped)); conn.commit()
    print(f"[Import] Lab prices: {imported} imported, {skipped} skipped")

def _import_lab_orders_csv(conn, csv_dir):
    rows, err = _read_csv(csv_dir, "lab_work.csv")
    if err: print(f"[Import] SKIP lab orders: {err}"); return
    imported = skipped = 0
    for row in rows:
        label = _csv_v(row,'العيادة') or ''
        try: pnum = int(label.split()[0])
        except Exception: pnum = None
        row_hash = hashlib.md5(
            f"{_csv_v(row,'المخبر')}|{label}|{_csv_v(row,'رقم السن')}|{_csv_v(row,'تاريخ الإرسال')}|{_csv_v(row,'العمل مخبر ياسر')}".encode()
        ).hexdigest()
        try:
            _lab_name = _csv_v(row,'المخبر') or 'مخبر غير محدد'
            conn.execute("INSERT OR IGNORE INTO lab_accounts(name) VALUES(?)", (_lab_name,))
            _lab_id = conn.execute("SELECT id FROM lab_accounts WHERE name=?", (_lab_name,)).fetchone()[0]
            conn.execute("""INSERT OR IGNORE INTO lab_orders
                (row_hash, order_number, lab_name, lab_id, patient_label, patient_number,
                 work_type, pieces_count, tooth_number, send_date,
                 session_ref, price_yasser, paid_yasser, paid, total_price)
                VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (row_hash, _csv_vi(row,'رقم الطلب'), _lab_name, _lab_id, label, pnum,
                 _csv_v(row,'العمل مخبر ياسر'), _csv_vi(row,'عدد القطع'), _csv_vi(row,'رقم السن'),
                 _csv_v(row,'تاريخ الإرسال'), _csv_v(row,'الجلسات 2026'),
                 _csv_vf(row,'السعر ياسر'), _csv_vf(row,'المدفوع لمخبر ياسر'),
                 _csv_vf(row,'المدفوع'), _csv_vf(row,'السعر مجموع')))
            if conn.execute("SELECT changes()").fetchone()[0]: imported += 1
            else: skipped += 1
        except Exception: skipped += 1
    conn.commit()
    conn.execute("INSERT INTO import_log(filename,rows_imported,rows_skipped) VALUES(?,?,?)",
                 ("lab_work.csv", imported, skipped)); conn.commit()
    print(f"[Import] Lab orders: {imported} imported, {skipped} skipped")

def run_csv_import_if_present():
    """If patients/sessions/lab_pricing/lab_work CSVs sit next to this script, import
    them (INSERT OR IGNORE, so already-imported rows are skipped safely). Replaces
    having to run setup_clinic.py by hand."""
    csv_dir = os.path.dirname(os.path.abspath(__file__))
    names = ("patients.csv", "sessions.csv", "lab_pricing.csv", "lab_work.csv")
    if not any(os.path.exists(os.path.join(csv_dir, n)) for n in names):
        return
    print(f"[Import] CSV files detected in {csv_dir} — importing...")
    conn = sqlite3.connect(DB_PATH)
    _import_patients_csv(conn, csv_dir)
    _import_sessions_csv(conn, csv_dir)
    _import_lab_pricelist_csv(conn, csv_dir)
    _import_lab_orders_csv(conn, csv_dir)
    conn.close()


# ══════════════════════════════════════════════════════════════════
# --clear-data CLI (merged from clear_db_data.py — interactive CONFIRM
# safety prompt preserved; NEVER runs automatically on normal startup)
# ══════════════════════════════════════════════════════════════════
def clear_db_data_cli():
    import shutil
    data_tables = ["sessions", "patients", "lab_orders", "import_hashes", "audit_log"]
    protected_tables = ["lab_pricelist", "users", "doctors", "sqlite_master"]
    print("\n" + "=" * 60)
    print("  DATABASE CLEAR TOOL")
    print("  This will DELETE all data rows from the clinic database.")
    print("  Schema/structure will be preserved.")
    print("=" * 60)
    print(f"\n  Database: {DB_PATH}")
    print("\n  Tables that will be cleared:")
    for t in data_tables: print(f"    - {t}")
    print("\n  Tables that will NOT be touched:")
    for t in protected_tables: print(f"    - {t}")
    print("\n  Type  CONFIRM  to proceed (anything else cancels):")
    if input("  > ").strip() != "CONFIRM":
        print("\n  Cancelled. No changes made."); return
    if not os.path.exists(DB_PATH):
        print(f"\n  ERROR: Database not found at {DB_PATH}"); return
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_path = os.path.expanduser(f"~/clinic_db_backup_{ts}.sqlite")
    shutil.copy2(DB_PATH, backup_path)
    print(f"  [BACKUP] Saved to: {backup_path}")
    conn = sqlite3.connect(DB_PATH)
    actual_tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    cleared, skipped = [], []
    for table in data_tables:
        if table in actual_tables:
            count = conn.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0]
            conn.execute(f"DELETE FROM {table}")
            conn.execute(f"DELETE FROM sqlite_sequence WHERE name='{table}'")
            cleared.append((table, count))
        else:
            skipped.append(table)
    conn.commit(); conn.execute("VACUUM"); conn.close()
    print("\n  Results:")
    for table, count in cleared: print(f"    cleared {table}: {count} rows deleted")
    for table in skipped: print(f"    skipped {table}: table not found in DB")
    print(f"\n  Backup saved at: {backup_path}")
    print("  Done. Database structure preserved, all data cleared.")


def main():
    if '--clear-data' in sys.argv:
        clear_db_data_cli(); return

    # First-run bootstrap: create ~/.termux/clinic and the DB itself if missing.
    # No separate setup_clinic.py needed any more — everything lives in this one file.
    os.makedirs(os.path.dirname(DB_PATH), exist_ok=True)
    os.makedirs(PHOTO_DIR, exist_ok=True)
    os.makedirs(REPORTS_DIR, exist_ok=True)
    ensure_embedded_font()
    is_first_run = not os.path.exists(DB_PATH)
    migrate_db()
    if is_first_run:
        print(f"[Setup] New database created at {DB_PATH}")
        print("[Setup] Default login → username: admin   password: admin123  (change this from /users)")
        run_csv_import_if_present()

    all_ips = get_all_ips()
    print(f"Clinic server starting on port {PORT}...")
    print(f"  This device : http://127.0.0.1:{PORT}")
    if not all_ips:
        print("  WARNING: No network interfaces found.")
        print("  Make sure hotspot/WiFi is ON before starting the server.")
    for ip, iface, is_hotspot in all_ips:
        label = f"[hotspot: {iface}]" if is_hotspot else f"[{iface}]"
        print(f"  Other devices: http://{ip}:{PORT}  {label}")
    if not any(is_hotspot for _, _, is_hotspot in all_ips):
        print()
        print("  TIP: No hotspot interface detected.")
        print("  Enable Android hotspot FIRST, then restart this server.")
        print("  If hotspot is on, try: su -c 'iptables -I INPUT -p tcp --dport 5000 -j ACCEPT'")

    # ── Start the merged background services (report generator + mDNS) ──
    # Both run inside this same process now — nothing else needs to be launched.
    try:
        threading.Thread(target=run_report_server, daemon=True).start()
        print(f"  Reports     : http://127.0.0.1:{REPORT_PORT}  (and same IPs above on :{REPORT_PORT})")
    except Exception as ex:
        print(f"  [Reports] failed to start: {ex}")

    try:
        start_mdns_responder()
    except Exception as ex:
        print(f"  [mDNS] failed to start: {ex}")

    # ── Unified sync engine: LAN + Email + offline queue + app-owned SMS transports ──
    try:
        import sync_engine
        # SMS appointment sync and SMS relay remain backed by the existing Termux/SIM
        # functions, but their lifecycle is now orchestrated by the unified engine.
        sync_engine.register_auxiliary_transport('SMS appointment sync', start_sms_sync_poller)
        sync_engine.register_auxiliary_transport('SMS relay', start_sms_relay_system)
        sync_engine.start_sync_engine(DB_PATH)
        print(f"  Sync Engine : LAN {sync_engine.SYNC_PORT} / UDP {sync_engine.DISCOVERY_PORT} / Email {sync_engine.EMAIL_POLL_SECONDS}s")
    except Exception as ex:
        print(f"  [Sync Engine] failed to start: {ex}")
        # Keep the existing SIM-dependent SMS services available even if another
        # synchronization channel cannot initialize.
        try: start_sms_sync_poller()
        except Exception as sms_ex: print(f"  [SMS Sync] failed to start: {sms_ex}")
        try: start_sms_relay_system()
        except Exception as relay_ex: print(f"  [SMS Relay] failed to start: {relay_ex}")

    print("Ctrl+C to stop")
    srv = ThreadingHTTPServer(('0.0.0.0', PORT), ClinicHandler)
    try: srv.serve_forever()
    except KeyboardInterrupt: print("\nStopped.")

if __name__ == "__main__": main()
