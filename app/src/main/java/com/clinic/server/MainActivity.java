package com.clinic.server;

import android.app.Activity;
import android.Manifest;
import android.content.pm.PackageManager;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.view.Gravity;
import android.view.View;
import android.webkit.ValueCallback;
import android.webkit.WebChromeClient;
import android.webkit.WebSettings;
import android.webkit.WebView;
import android.webkit.WebViewClient;
import android.widget.Button;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.TextView;
import android.widget.Toast;

import com.chaquo.python.Python;
import com.chaquo.python.android.AndroidPlatform;

import java.io.File;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.Locale;

public class MainActivity extends Activity {
    private static final int REQUEST_IMPORT_DB = 4101;
    private static final int REQUEST_WEB_FILE = 4102;
    private static final int REQUEST_EXPORT_BACKUP = 4103;
    private LinearLayout root;
    private TextView status;
    private WebView webView;
    private ProgressBar progress;
    private ValueCallback<Uri[]> uploadCallback;
    private boolean receiverRegistered = false;

    private final BroadcastReceiver serverReceiver = new BroadcastReceiver() {
        @Override public void onReceive(Context context, Intent intent) {
            if (ClinicServerService.ACTION_READY.equals(intent.getAction())) {
                showWebView();
            } else if (ClinicServerService.ACTION_FAILED.equals(intent.getAction())) {
                String error = intent.getStringExtra("error");
                showHome("تعذّر تشغيل الخادم: " + (error == null ? "خطأ غير محدد" : error));
            }
        }
    };

    @Override protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        registerServerReceiver();
        File db = databaseFile();
        if (db.exists() && db.length() > 0) {
            startServer();
        } else {
            showHome("لم نعثر على قاعدة بيانات بعد. يمكنك إنشاء قاعدة جديدة أو استيراد قاعدة موجودة.");
        }
    }

    private File dataDir() { return new File(getFilesDir(), "clinic"); }
    private File databaseFile() { return new File(dataDir(), "clinic.db"); }

    private void registerServerReceiver() {
        IntentFilter filter = new IntentFilter();
        filter.addAction(ClinicServerService.ACTION_READY);
        filter.addAction(ClinicServerService.ACTION_FAILED);
        if (Build.VERSION.SDK_INT >= 33) {
            registerReceiver(serverReceiver, filter, Context.RECEIVER_NOT_EXPORTED);
        } else {
            registerReceiver(serverReceiver, filter);
        }
        receiverRegistered = true;
    }

    private void startServer() {
        if (!dataDir().exists()) dataDir().mkdirs();
        status = new TextView(this);
        showHome("يجري تشغيل خادم العيادة...");
        Intent service = new Intent(this, ClinicServerService.class);
        if (Build.VERSION.SDK_INT >= 26) startForegroundService(service); else startService(service);
    }

    private void showHome(String message) {
        root = new LinearLayout(this);
        root.setOrientation(LinearLayout.VERTICAL);
        root.setPadding(28, 36, 28, 24);
        root.setGravity(Gravity.CENTER_HORIZONTAL);
        root.setLayoutDirection(View.LAYOUT_DIRECTION_RTL);
        root.setBackgroundColor(0xFFF5F6F4);

        TextView title = new TextView(this);
        title.setText("إدارة عيادة الأسنان");
        title.setTextSize(25);
        title.setTextColor(0xFF263B35);
        title.setGravity(Gravity.CENTER);
        title.setPadding(0, 18, 0, 18);
        root.addView(title, new LinearLayout.LayoutParams(-1, -2));

        status = new TextView(this);
        status.setText(message);
        status.setTextSize(16);
        status.setTextColor(0xFF34433E);
        status.setGravity(Gravity.CENTER);
        status.setPadding(8, 20, 8, 24);
        root.addView(status, new LinearLayout.LayoutParams(-1, -2));

        Button create = makeButton("إنشاء قاعدة بيانات جديدة");
        create.setOnClickListener(v -> {
            if (databaseFile().exists()) {
                Toast.makeText(this, "توجد قاعدة بيانات بالفعل", Toast.LENGTH_LONG).show();
            } else {
                startServer();
            }
        });
        root.addView(create, buttonParams());

        Button importDb = makeButton("استيراد قاعدة موجودة (.db أو ZIP)");
        importDb.setOnClickListener(v -> chooseDatabaseFile());
        root.addView(importDb, buttonParams());

        TextView note = new TextView(this);
        note.setText("تُحفظ البيانات داخل مساحة التطبيق الخاصة. لا تحذف التطبيق قبل أخذ نسخة احتياطية من قاعدة البيانات.");
        note.setTextSize(13);
        note.setTextColor(0xFF65736D);
        note.setGravity(Gravity.CENTER);
        note.setPadding(8, 28, 8, 8);
        root.addView(note, new LinearLayout.LayoutParams(-1, -2));
        setContentView(root);
    }

    private Button makeButton(String label) {
        Button b = new Button(this);
        b.setText(label);
        b.setAllCaps(false);
        b.setTextSize(15);
        return b;
    }

    private LinearLayout.LayoutParams buttonParams() {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(-1, -2);
        p.setMargins(0, 8, 0, 8);
        return p;
    }

    private void chooseDatabaseFile() {
        Intent intent = new Intent(Intent.ACTION_OPEN_DOCUMENT);
        intent.addCategory(Intent.CATEGORY_OPENABLE);
        intent.setType("*/*");
        startActivityForResult(intent, REQUEST_IMPORT_DB);
    }

    private void copyFile(File source, File destination) throws Exception {
        try (java.io.FileInputStream in = new java.io.FileInputStream(source);
             FileOutputStream out = new FileOutputStream(destination)) {
            byte[] buffer = new byte[64 * 1024];
            int n;
            while ((n = in.read(buffer)) != -1) out.write(buffer, 0, n);
            out.getFD().sync();
        }
    }

    private void ensurePythonRuntime() {
        if (!Python.isStarted()) Python.start(new AndroidPlatform(this));
    }

    private void importDatabase(Uri uri) {
        File temp = new File(getCacheDir(), "clinic_import.tmp");
        try (InputStream in = getContentResolver().openInputStream(uri)) {
            if (in == null) throw new IllegalStateException("تعذّر فتح الملف المحدد");
            try (FileOutputStream out = new FileOutputStream(temp)) {
                byte[] buffer = new byte[64 * 1024];
                int n;
                while ((n = in.read(buffer)) != -1) out.write(buffer, 0, n);
                out.getFD().sync();
            }
            byte[] header = new byte[16];
            int read;
            try (java.io.FileInputStream check = new java.io.FileInputStream(temp)) {
                read = check.read(header);
            }
            if (read >= 2 && header[0] == 'P' && header[1] == 'K') {
                ensurePythonRuntime();
                Python.getInstance().getModule("android_server")
                        .callAttr("restore_backup", temp.getAbsolutePath(), dataDir().getAbsolutePath());
                Toast.makeText(this, "تمت استعادة النسخة الاحتياطية الكاملة", Toast.LENGTH_LONG).show();
            } else if (read == 16 && new String(header, "US-ASCII").startsWith("SQLite format 3")) {
                if (!dataDir().exists()) dataDir().mkdirs();
                File current = databaseFile();
                if (current.exists()) {
                    String stamp = new SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(new Date());
                    copyFile(current, new File(dataDir(), "clinic_before_import_" + stamp + ".db"));
                }
                for (String suffix : new String[]{"-wal", "-shm"}) {
                    File sidecar = new File(dataDir(), "clinic.db" + suffix);
                    if (sidecar.exists()) sidecar.delete();
                }
                if (current.exists() && !current.delete()) throw new IllegalStateException("تعذّر استبدال قاعدة البيانات الحالية");
                copyFile(temp, current);
                temp.delete();
                Toast.makeText(this, "تم استيراد قاعدة البيانات. لاستعادة الصور أيضاً استخدم ملف ZIP الاحتياطي.", Toast.LENGTH_LONG).show();
            } else {
                throw new IllegalArgumentException("اختر ملف clinic.db أو نسخة احتياطية ZIP صادرة من التطبيق");
            }
            startServer();
        } catch (Exception e) {
            showHome("فشل الاستيراد: " + e.getMessage());
        } finally {
            if (temp.exists()) temp.delete();
        }
    }

    private void chooseBackupDestination() {
        Intent intent = new Intent(Intent.ACTION_CREATE_DOCUMENT);
        intent.addCategory(Intent.CATEGORY_OPENABLE);
        intent.setType("application/zip");
        String stamp = new SimpleDateFormat("yyyyMMdd_HHmm", Locale.US).format(new Date());
        intent.putExtra(Intent.EXTRA_TITLE, "clinic_backup_" + stamp + ".zip");
        startActivityForResult(intent, REQUEST_EXPORT_BACKUP);
    }

    private void exportBackup(Uri destination) {
        File archive = new File(getCacheDir(), "clinic_backup_export.zip");
        try {
            ensurePythonRuntime();
            Python.getInstance().getModule("android_server").callAttr("create_backup", archive.getAbsolutePath());
            try (java.io.FileInputStream in = new java.io.FileInputStream(archive);
                 java.io.OutputStream out = getContentResolver().openOutputStream(destination, "w")) {
                if (out == null) throw new IllegalStateException("تعذّر إنشاء ملف النسخة الاحتياطية");
                byte[] buffer = new byte[64 * 1024];
                int n;
                while ((n = in.read(buffer)) != -1) out.write(buffer, 0, n);
                out.flush();
            }
            Toast.makeText(this, "اكتمل إنشاء النسخة الاحتياطية بما فيها الصور والملفات", Toast.LENGTH_LONG).show();
        } catch (Exception e) {
            Toast.makeText(this, "فشل إنشاء النسخة الاحتياطية: " + e.getMessage(), Toast.LENGTH_LONG).show();
        } finally {
            if (archive.exists()) archive.delete();
        }
    }

    private void showWebView() {
        root = new LinearLayout(this);
        root.setOrientation(LinearLayout.VERTICAL);
        root.setBackgroundColor(0xFFFFFFFF);

        LinearLayout bar = new LinearLayout(this);
        bar.setOrientation(LinearLayout.HORIZONTAL);
        bar.setGravity(Gravity.CENTER_VERTICAL);
        bar.setPadding(8, 2, 8, 2);
        bar.setBackgroundColor(0xFF263B35);

        TextView label = new TextView(this);
        label.setText("العيادة • الخادم يعمل");
        label.setTextColor(0xFFFFFFFF);
        label.setTextSize(14);
        label.setPadding(8, 8, 8, 8);
        bar.addView(label, new LinearLayout.LayoutParams(0, -2, 1));

        Button backup = makeButton("نسخة احتياطية");
        backup.setOnClickListener(v -> chooseBackupDestination());
        bar.addView(backup, new LinearLayout.LayoutParams(-2, -2));

        Button smsPermissions = makeButton("صلاحيات SMS");
        smsPermissions.setOnClickListener(v -> requestSmsPermissions());
        bar.addView(smsPermissions, new LinearLayout.LayoutParams(-2, -2));

        Button reload = makeButton("تحديث");
        reload.setOnClickListener(v -> { if (webView != null) webView.reload(); });
        bar.addView(reload, new LinearLayout.LayoutParams(-2, -2));
        root.addView(bar, new LinearLayout.LayoutParams(-1, -2));

        progress = new ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal);
        root.addView(progress, new LinearLayout.LayoutParams(-1, 4));
        webView = new WebView(this);
        WebSettings settings = webView.getSettings();
        settings.setJavaScriptEnabled(true);
        settings.setDomStorageEnabled(true);
        settings.setDatabaseEnabled(true);
        settings.setAllowFileAccess(false);
        settings.setAllowContentAccess(true);
        settings.setLoadsImagesAutomatically(true);
        settings.setMixedContentMode(WebSettings.MIXED_CONTENT_NEVER_ALLOW);
        webView.setWebViewClient(new WebViewClient());
        webView.setWebChromeClient(new WebChromeClient() {
            @Override public void onProgressChanged(WebView view, int newProgress) {
                progress.setProgress(newProgress);
                progress.setVisibility(newProgress >= 100 ? View.GONE : View.VISIBLE);
            }
            @Override public boolean onShowFileChooser(WebView view, ValueCallback<Uri[]> callback,
                                                       FileChooserParams params) {
                if (uploadCallback != null) uploadCallback.onReceiveValue(null);
                uploadCallback = callback;
                Intent pick = new Intent(Intent.ACTION_GET_CONTENT);
                pick.addCategory(Intent.CATEGORY_OPENABLE);
                pick.setType("*/*");
                startActivityForResult(Intent.createChooser(pick, "اختيار ملف"), REQUEST_WEB_FILE);
                return true;
            }
        });
        root.addView(webView, new LinearLayout.LayoutParams(-1, 0, 1));
        setContentView(root);
        webView.loadUrl("http://127.0.0.1:5000/");
    }

    private void requestSmsPermissions() {
        if (Build.VERSION.SDK_INT >= 23) {
            boolean send = checkSelfPermission(Manifest.permission.SEND_SMS) == PackageManager.PERMISSION_GRANTED;
            boolean read = checkSelfPermission(Manifest.permission.READ_SMS) == PackageManager.PERMISSION_GRANTED;
            if (!send || !read) {
                requestPermissions(new String[]{Manifest.permission.SEND_SMS, Manifest.permission.READ_SMS}, 4201);
            } else {
                Toast.makeText(this, "صلاحيات SMS مفعّلة", Toast.LENGTH_SHORT).show();
            }
        }
    }

    @Override public void onRequestPermissionsResult(int requestCode, String[] permissions, int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        if (requestCode == 4201) {
            boolean all = grantResults.length >= 2;
            for (int result : grantResults) all &= result == PackageManager.PERMISSION_GRANTED;
            Toast.makeText(this, all ? "تم تفعيل صلاحيات SMS" : "بقيت وظائف SMS محدودة حتى منح الصلاحيات",
                    Toast.LENGTH_LONG).show();
        }
    }

    @Override protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        super.onActivityResult(requestCode, resultCode, data);
        if (requestCode == REQUEST_IMPORT_DB) {
            if (resultCode == RESULT_OK && data != null && data.getData() != null) importDatabase(data.getData());
        } else if (requestCode == REQUEST_EXPORT_BACKUP) {
            if (resultCode == RESULT_OK && data != null && data.getData() != null) exportBackup(data.getData());
        } else if (requestCode == REQUEST_WEB_FILE && uploadCallback != null) {
            Uri[] result = null;
            if (resultCode == RESULT_OK && data != null && data.getData() != null) result = new Uri[]{data.getData()};
            uploadCallback.onReceiveValue(result);
            uploadCallback = null;
        }
    }

    @Override public void onBackPressed() {
        if (webView != null && webView.canGoBack()) webView.goBack();
        else super.onBackPressed();
    }

    @Override protected void onDestroy() {
        if (receiverRegistered) {
            try { unregisterReceiver(serverReceiver); } catch (Exception ignored) { }
        }
        if (uploadCallback != null) uploadCallback.onReceiveValue(null);
        super.onDestroy();
    }
}
