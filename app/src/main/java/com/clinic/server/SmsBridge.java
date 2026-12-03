package com.clinic.server;

import android.Manifest;
import android.content.Context;
import android.content.pm.PackageManager;
import android.database.Cursor;
import android.net.Uri;
import android.telephony.SmsManager;
import android.telephony.TelephonyManager;

import org.json.JSONArray;
import org.json.JSONObject;

public final class SmsBridge {
    private static Context appContext;
    private SmsBridge() { }

    public static void init(Context context) {
        appContext = context.getApplicationContext();
    }

    public static boolean hasSim() {
        if (appContext == null) return false;
        try {
            TelephonyManager tm = (TelephonyManager) appContext.getSystemService(Context.TELEPHONY_SERVICE);
            return tm != null && tm.getSimState() == TelephonyManager.SIM_STATE_READY;
        } catch (Exception e) { return false; }
    }

    public static boolean sendSms(String number, String message) {
        if (appContext == null || appContext.checkSelfPermission(Manifest.permission.SEND_SMS)
                != PackageManager.PERMISSION_GRANTED) return false;
        try {
            SmsManager manager = SmsManager.getDefault();
            if (message != null && message.length() > 150) {
                for (String part : manager.divideMessage(message)) manager.sendTextMessage(number, null, part, null, null);
            } else {
                manager.sendTextMessage(number, null, message, null, null);
            }
            return true;
        } catch (Exception e) { return false; }
    }

    public static String listInboxJson() {
        JSONArray rows = new JSONArray();
        if (appContext == null || appContext.checkSelfPermission(Manifest.permission.READ_SMS)
                != PackageManager.PERMISSION_GRANTED) return rows.toString();
        Cursor cursor = null;
        try {
            cursor = appContext.getContentResolver().query(Uri.parse("content://sms/inbox"),
                    new String[]{"_id", "address", "body", "date", "thread_id"},
                    null, null, "date DESC LIMIT 100");
            if (cursor != null) {
                while (cursor.moveToNext()) {
                    JSONObject item = new JSONObject();
                    item.put("_id", cursor.getString(0));
                    item.put("number", cursor.getString(1));
                    item.put("body", cursor.getString(2));
                    item.put("date", cursor.getString(3));
                    item.put("threadid", cursor.getString(4));
                    rows.put(item);
                }
            }
        } catch (Exception ignored) {
        } finally {
            if (cursor != null) cursor.close();
        }
        return rows.toString();
    }
}
