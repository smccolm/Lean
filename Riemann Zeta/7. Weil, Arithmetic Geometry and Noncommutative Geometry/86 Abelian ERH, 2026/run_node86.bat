@echo off
setlocal
if /i "%~1"=="--no-pause" goto unattended
powershell.exe -NoProfile -ExecutionPolicy Bypass -File "%~dp0run_node86.ps1" %*
set "node86_exit=%ERRORLEVEL%"
if "%~1"=="" pause
exit /b %node86_exit%
:unattended
powershell.exe -NoProfile -ExecutionPolicy Bypass -File "%~dp0run_node86.ps1" -NoPause
exit /b %ERRORLEVEL%
