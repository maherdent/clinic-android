"""Android lifecycle adapter for the user's final clinic_server.py + sync_engine.py."""
import os
import threading
import traceback

_server = None
_server_thread = None
_report_thread = None
_mdns = None
_started = False
_lock = threading.RLock()


def start_server(data_dir):
    global _server, _server_thread, _report_thread, _mdns, _started
    with _lock:
        if _started:
            return {"ok": True, "url": "http://127.0.0.1:5000/", "already_running": True}

        data_dir = os.path.abspath(str(data_dir))
        os.makedirs(data_dir, exist_ok=True)
        os.environ["CLINIC_DATA_DIR"] = data_dir
        os.environ["CLINIC_ANDROID_APP"] = "1"

        import clinic_server as clinic
        import sync_engine

        # Explicitly pin every data path to Android's app-private storage.
        clinic._DATA_ROOT = data_dir
        clinic.DB_PATH = os.path.join(data_dir, "clinic.db")
        clinic.PHOTO_DIR = os.path.join(data_dir, "photos")
        clinic.REPORTS_DIR = os.path.join(data_dir, "patient_reports")
        clinic.FONT_DIR = os.path.join(data_dir, "fonts")
        for path in (clinic.PHOTO_DIR, clinic.REPORTS_DIR, clinic.FONT_DIR,
                     os.path.join(data_dir, "patient_photos")):
            os.makedirs(path, exist_ok=True)

        is_first_run = not os.path.exists(clinic.DB_PATH)
        clinic.ensure_embedded_font()
        clinic.migrate_db()
        if is_first_run:
            clinic.run_csv_import_if_present()

        # Reports are packaged into the APK; the server no longer runs pip on-device.
        _report_thread = threading.Thread(target=clinic.run_report_server,
                                          name="ClinicReports", daemon=True)
        _report_thread.start()

        # mDNS is best-effort. The direct LAN IP and port remain the primary route.
        try:
            _mdns = clinic.start_mdns_responder()
        except Exception as exc:
            print("[Android] mDNS unavailable:", exc)

        # Preserve LAN, Email, browser queue and SMS appointment/relay channels.
        # SMS is routed through the small native Android bridge in this APK.
        sync_engine.register_auxiliary_transport('SMS appointment sync', clinic.start_sms_sync_poller)
        sync_engine.register_auxiliary_transport('SMS relay', clinic.start_sms_relay_system)
        sync_engine.start_sync_engine(clinic.DB_PATH)

        _server = clinic.ThreadingHTTPServer(("0.0.0.0", clinic.PORT), clinic.ClinicHandler)
        _server_thread = threading.Thread(target=_server.serve_forever,
                                          name="ClinicHTTP", daemon=True)
        _server_thread.start()
        _started = True
        print("[Android] Clinic server ready at http://127.0.0.1:5000/")
        return {"ok": True, "url": "http://127.0.0.1:5000/", "database": clinic.DB_PATH}


def stop_server():
    global _server, _started, _mdns
    with _lock:
        if _server is not None:
            try:
                _server.shutdown()
                _server.server_close()
            except Exception:
                pass
            _server = None
        if _mdns is not None:
            try:
                _mdns.stop()
            except Exception:
                pass
            _mdns = None
        _started = False
        return {"ok": True}


def get_status():
    return {"running": bool(_started), "url": "http://127.0.0.1:5000/"}


def create_backup(archive_path):
    """Create a consistent SQLite snapshot plus all clinic image/report folders."""
    import sqlite3
    import tempfile
    import zipfile
    from datetime import datetime
    data_dir = os.path.abspath(os.environ.get("CLINIC_DATA_DIR", os.path.join(os.environ.get("HOME", "."), "clinic")))
    db_path = os.path.join(data_dir, "clinic.db")
    if not os.path.isfile(db_path):
        raise FileNotFoundError("قاعدة بيانات العيادة غير موجودة")
    os.makedirs(os.path.dirname(os.path.abspath(archive_path)), exist_ok=True)
    fd, snapshot_path = tempfile.mkstemp(prefix="clinic_snapshot_", suffix=".db")
    os.close(fd)
    try:
        src = sqlite3.connect(db_path, timeout=30)
        dst = sqlite3.connect(snapshot_path)
        try:
            src.backup(dst)
        finally:
            dst.close()
            src.close()
        with zipfile.ZipFile(archive_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
            zf.write(snapshot_path, "clinic.db")
            for root, dirs, files in os.walk(data_dir):
                dirs[:] = [d for d in dirs if d not in ("__pycache__",)]
                for name in files:
                    full = os.path.join(root, name)
                    rel = os.path.relpath(full, data_dir).replace(os.sep, "/")
                    if rel in ("clinic.db", "clinic.db-wal", "clinic.db-shm"):
                        continue
                    if os.path.isfile(full):
                        zf.write(full, rel)
        return {"ok": True, "path": archive_path}
    finally:
        try: os.remove(snapshot_path)
        except OSError: pass


def restore_backup(archive_path, data_dir):
    """Safely restore a ZIP created by create_backup, preserving current data as a rollback copy."""
    import shutil
    import sqlite3
    import tempfile
    import zipfile
    from datetime import datetime
    data_dir = os.path.abspath(data_dir)
    parent = os.path.dirname(data_dir)
    os.makedirs(parent, exist_ok=True)
    staging = tempfile.mkdtemp(prefix="clinic_restore_", dir=parent)
    try:
        with zipfile.ZipFile(archive_path, "r") as zf:
            for info in zf.infolist():
                name = info.filename.replace("\\", "/")
                if name.startswith("/") or any(part in ("..", "") for part in name.split("/")):
                    if name.endswith("/") and all(part not in ("..",) for part in name.split("/") if part):
                        pass
                    else:
                        raise ValueError("ملف النسخة الاحتياطية يحتوي على مسار غير آمن")
                target = os.path.abspath(os.path.join(staging, *name.split("/")))
                if os.path.commonpath([staging, target]) != staging:
                    raise ValueError("مسار ملف غير آمن داخل النسخة الاحتياطية")
                if info.is_dir():
                    os.makedirs(target, exist_ok=True)
                else:
                    os.makedirs(os.path.dirname(target), exist_ok=True)
                    with zf.open(info, "r") as source, open(target, "wb") as dest:
                        shutil.copyfileobj(source, dest)
        db_path = os.path.join(staging, "clinic.db")
        if not os.path.isfile(db_path):
            raise ValueError("الملف المضغوط لا يحتوي clinic.db في المجلد الرئيسي")
        with open(db_path, "rb") as f:
            if f.read(16) != b"SQLite format 3\x00":
                raise ValueError("قاعدة البيانات داخل النسخة الاحتياطية غير صالحة")
        check = sqlite3.connect(db_path)
        try:
            result = check.execute("PRAGMA quick_check").fetchone()
            if not result or result[0] != "ok":
                raise ValueError("فشل فحص سلامة قاعدة البيانات داخل النسخة الاحتياطية")
        finally:
            check.close()
        old = None
        if os.path.exists(data_dir):
            stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            old = data_dir + ".before_restore_" + stamp
            os.replace(data_dir, old)
        try:
            os.replace(staging, data_dir)
            staging = None
        except Exception:
            if old and os.path.exists(old) and not os.path.exists(data_dir):
                os.replace(old, data_dir)
            raise
        return {"ok": True, "restored": True, "previous_data_backup": old}
    finally:
        if staging and os.path.isdir(staging):
            shutil.rmtree(staging, ignore_errors=True)
