# Recheck the pinned node 91 package using its isolated, offline Linux build.
$ErrorActionPreference = 'Stop'
$box = 'node91-check'
$proof = Join-Path $PSScriptRoot 'Proof'
$logs = Join-Path $PSScriptRoot 'logs'
$null = [IO.Directory]::CreateDirectory($logs)
$log = Join-Path $logs ('node91-' + (Get-Date -Format 'yyyyMMdd-HHmmss') + '.txt')
$utf8 = New-Object Text.UTF8Encoding($false)
[Console]::OutputEncoding = $utf8
$manifest = '1548cd783ff6ef9a60ca79b4ec23c24f5b471687de7aee8aa8909f0f2d116de6'
function Confirm-NodeFile([string]$RelativeName, [string]$ExpectedHash) {
    $p = Join-Path $proof $RelativeName
    if ((Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash -ne $ExpectedHash) {
        throw "Checksum mismatch for $RelativeName"
    }
}
Confirm-NodeFile 'LocalFiles.sha256' $manifest
foreach ($list in @('LocalFiles.sha256', 'SHA256SUMS')) {
    foreach ($line in [IO.File]::ReadAllLines((Join-Path $proof $list), $utf8)) {
        if ($line -notmatch '^([0-9a-f]{64})  (.+)$') { throw "Invalid entry in $list" }
        Confirm-NodeFile $Matches[2] $Matches[1]
    }
}
if (@(Get-ChildItem -LiteralPath (Join-Path $proof 'OAI') -Recurse -File -Filter '*.lean').Count -ne 13810) {
    throw 'Unexpected number of node 91 proof modules.'
}
$state = & docker.exe inspect --format '{{.State.Running}}' $box
if ($LASTEXITCODE -ne 0) { throw 'Local verification container unavailable. See README.md for the portable check.' }
$started = $state -eq 'false'
try {
    if ($started) {
        & docker.exe start $box
        if ($LASTEXITCODE -ne 0) { throw 'Could not start the node 91 verifier.' }
    }
    $digest = & docker.exe exec -w /build/check4 $box sha256sum LocalFiles.sha256
    if ($LASTEXITCODE -ne 0 -or $digest -ne "$manifest  LocalFiles.sha256") { throw 'Linux manifest differs from the repository.' }
    & docker.exe exec -w /build/check4 $box bash verify.sh --local --fresh | Tee-Object -FilePath $log
    if ($LASTEXITCODE -ne 0) { throw "Verification failed. See $log" }
    Write-Output "Verified files and fresh replay. Log saved in $log"
} finally {
    if ($started) { & docker.exe stop $box | Out-Null }
}
