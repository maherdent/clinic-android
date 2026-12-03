package com.clinic.server;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.content.Intent;
import android.content.pm.ServiceInfo;
import android.net.wifi.WifiManager;
import android.os.Build;
import android.os.IBinder;

import com.chaquo.python.PyException;
import com.chaquo.python.Python;
import com.chaquo.python.android.AndroidPlatform;

import java.io.File;

public class ClinicServerService extends Service {
    public static final String ACTION_READY = "com.clinic.server.READY";
    public static final String ACTION_FAILED = "com.clinic.server.FAILED";
    private static final String CHANNEL_ID = "clinic_server_channel";
    private static final int NOTIFICATION_ID = 501;
    private WifiManager.MulticastLock multicastLock;
    private volatile boolean starting = false;
    private volatile boolean ready = false;

    @Override public void onCreate() {
        super.onCreate();
        createNotificationChannel();
        WifiManager wifi = (WifiManager) getApplicationContext().getSystemService(WIFI_SERVICE);
        if (wifi != null) {
            multicastLock = wifi.createMulticastLock("ClinicServerMulticast");
            multicastLock.setReferenceCounted(false);
            try { multicastLock.acquire(); } catch (Exception ignored) { }
        }
    }

    @Override public int onStartCommand(Intent intent, int flags, int startId) {
        startAsForeground();
        if (!starting) {
            starting = true;
            new Thread(() -> startPythonServer(), "ClinicPythonBootstrap").start();
        } else if (ready) {
            sendBroadcast(new Intent(ACTION_READY).setPackage(getPackageName()));
        }
        return START_STICKY;
    }

    private void startAsForeground() {
        Intent openIntent = new Intent(this, MainActivity.class);
        PendingIntent pending = PendingIntent.getActivity(this, 0, openIntent,
                PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE);
        Notification.Builder builder = Build.VERSION.SDK_INT >= 26
                ? new Notification.Builder(this, CHANNEL_ID)
                : new Notification.Builder(this);
        Notification notification = builder
                .setContentTitle("خادم العيادة يعمل")
                .setContentText("قاعدة البيانات والمزامنة المحلية قيد التشغيل")
                .setSmallIcon(android.R.drawable.stat_notify_sync_noanim)
                .setContentIntent(pending)
                .setOngoing(true)
                .build();
        if (Build.VERSION.SDK_INT >= 34) {
            startForeground(NOTIFICATION_ID, notification,
                    ServiceInfo.FOREGROUND_SERVICE_TYPE_SPECIAL_USE);
        } else {
            startForeground(NOTIFICATION_ID, notification);
        }
    }

    private void startPythonServer() {
        try {
            SmsBridge.init(getApplicationContext());
            if (!Python.isStarted()) Python.start(new AndroidPlatform(this));
            File dataDir = new File(getFilesDir(), "clinic");
            if (!dataDir.exists() && !dataDir.mkdirs()) {
                throw new IllegalStateException("تعذّر إنشاء مجلد بيانات العيادة");
            }
            Python.getInstance().getModule("android_server")
                    .callAttr("start_server", dataDir.getAbsolutePath());
            ready = true;
            sendBroadcast(new Intent(ACTION_READY).setPackage(getPackageName()));
        } catch (Throwable error) {
            String message = error.getMessage();
            if (error instanceof PyException) message = error.toString();
            Intent failed = new Intent(ACTION_FAILED).setPackage(getPackageName());
            failed.putExtra("error", message == null ? error.toString() : message);
            sendBroadcast(failed);
            stopSelf();
        }
    }

    private void createNotificationChannel() {
        if (Build.VERSION.SDK_INT >= 26) {
            NotificationChannel channel = new NotificationChannel(CHANNEL_ID,
                    "خادم العيادة", NotificationManager.IMPORTANCE_LOW);
            channel.setDescription("إشعار دائم أثناء تشغيل خادم العيادة المحلي");
            NotificationManager manager = getSystemService(NotificationManager.class);
            if (manager != null) manager.createNotificationChannel(channel);
        }
    }

    @Override public void onDestroy() {
        try {
            if (Python.isStarted()) {
                Python.getInstance().getModule("android_server").callAttr("stop_server");
            }
        } catch (Exception ignored) { }
        if (multicastLock != null && multicastLock.isHeld()) {
            try { multicastLock.release(); } catch (Exception ignored) { }
        }
        super.onDestroy();
    }

    @Override public IBinder onBind(Intent intent) { return null; }
}
