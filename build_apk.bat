@echo off
setlocal
cd /d "%~dp0"
echo ===============================================
echo  Clinic Server Android - APK build
echo ===============================================
where java >nul 2>nul || (echo ERROR: Install JDK 17 first.& pause & exit /b 1)
where gradle >nul 2>nul || (echo ERROR: Install Gradle 8.13 or open this project in Android Studio.& pause & exit /b 1)
if not defined ANDROID_HOME if not defined ANDROID_SDK_ROOT (
  echo ERROR: Android SDK is not configured. Install Android SDK Platform 35 and Build Tools 35.0.0.
  pause
  exit /b 1
)
gradle --no-daemon clean assembleDebug
if errorlevel 1 (
  echo APK build failed. Review the Gradle output above.
  pause
  exit /b 1
)
echo.
echo APK created at:
echo %CD%\app\build\outputs\apk\debug\app-debug.apk
pause
