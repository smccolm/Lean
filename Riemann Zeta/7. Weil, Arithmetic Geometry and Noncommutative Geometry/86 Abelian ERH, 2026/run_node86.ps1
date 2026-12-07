[CmdletBinding()]
param([switch]$NoPause)
$ErrorActionPreference = 'Stop'
$container = 'node86-erh-verify'
$volume = 'node86-erh-proof'
$stamp = [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssZ') + '-' + [Guid]::NewGuid().ToString('N').Substring(0,8)
$run = "/work/node86-runs/$stamp"
$hostEvidence = Join-Path $PSScriptRoot "logs\$stamp"
$null = [IO.Directory]::CreateDirectory($hostEvidence)
$null = [IO.Directory]::CreateDirectory((Join-Path $PSScriptRoot '.lake'))
$lock = [IO.File]::Open((Join-Path $PSScriptRoot '.lake\run.lock'), 'OpenOrCreate', 'ReadWrite', 'None')
$stopContainer = $false
$oldMap = $null
$swapPath = $null
$swapActive = $false
$swapCreated = $false
$swapName = ".node86-swap-$stamp"
$exitCode = 1
function Docker {
    & docker.exe @args
    if ($LASTEXITCODE -ne 0) { throw "Docker exited $LASTEXITCODE during $($args[0])." }
}
function WslRoot {
    & wsl.exe -d docker-desktop -u root --exec @args
    if ($LASTEXITCODE -ne 0) { throw "WSL exited $LASTEXITCODE during $($args[0])." }
}
try {
    $names = @(Docker ps -a --format '{{.Names}}')
    if ($names -notcontains $container) {
        Docker build -t node86-lean:4.36.0 -f (Join-Path $PSScriptRoot 'Verification\Dockerfile') (Join-Path $PSScriptRoot 'Verification')
        Docker volume create $volume
        Docker create --name $container --ulimit nofile=1048576:1048576 -v "${volume}:/work" node86-lean:4.36.0
    }
    $details = (Docker inspect $container | Out-String | ConvertFrom-Json)
    $mounted = ($details.Mounts | Where-Object Destination -eq '/work').Name
    if ($mounted -ne $volume) { throw "Unexpected volume mounted at /work in $container." }
    if ((Docker inspect --format '{{.State.Running}}' $container) -ne 'true') {
        Docker start $container
        $stopContainer = $true
    }
    $map = [int](Docker exec $container cat /proc/sys/vm/max_map_count)
    if ($map -lt 2097152) {
        $oldMap = $map
        WslRoot /sbin/sysctl -w vm.max_map_count=2097152
    }
    $mem = Docker exec $container cat /proc/meminfo
    $ramKB = [long]([regex]::Match(($mem -join "`n"), '(?m)^MemTotal:\s+(\d+)').Groups[1].Value)
    $swapKB = [long]([regex]::Match(($mem -join "`n"), '(?m)^SwapTotal:\s+(\d+)').Groups[1].Value)
    $neededKB = 48 * 1024 * 1024 - $ramKB - $swapKB
    if ($neededKB -gt 0) {
        $size = [string][int][Math]::Ceiling($neededKB / (1024 * 1024)) + 'G'
        Docker exec $container python3 -c 'import os,sys; f=os.open(sys.argv[1],os.O_WRONLY|os.O_EXCL|os.O_CREAT,0o600); os.close(f)' "/work/$swapName"
        $swapCreated = $true
        Docker exec $container fallocate -l $size "/work/$swapName"
        Docker exec $container mkswap "/work/$swapName"
        foreach ($base in @('/mnt/docker-desktop-disk/data/docker/volumes','/var/lib/docker/volumes')) {
            $candidate = "$base/$volume/_data/$swapName"
            & wsl.exe -d docker-desktop -u root --exec test -f $candidate
            if ($LASTEXITCODE -eq 0) { $swapPath = $candidate; break }
        }
        if (!$swapPath) { throw 'Could not resolve this Docker volume in the Docker Desktop WSL VM.' }
        WslRoot /sbin/swapon $swapPath
        $swapActive = $true
    }
    Docker exec $container mkdir -p $run
    foreach ($item in @('Proof','Sources','Extension','Verification','lean-toolchain','lakefile.toml','lake-manifest.json')) {
        Docker cp (Join-Path $PSScriptRoot $item) "${container}:${run}/$item"
    }
    Write-Host "Local proof run $stamp. Logs will be copied to $hostEvidence"
    & docker.exe exec -w $run -e NODE86_STORE=/work -e LEAN_NUM_THREADS=4 $container bash -c 'export PATH=/work/tools/lean-4.36.0-linux/bin:$PATH; mkdir -p .lake; set -o pipefail; python3 -B -u Verification/verify.py --evidence .lake/evidence 2>&1 | tee .lake/session.log'
    $proofCode = $LASTEXITCODE
    Docker cp "${container}:${run}/.lake/session.log" (Join-Path $hostEvidence 'session.log')
    Docker cp "${container}:${run}/.lake/evidence/." $hostEvidence
    if ($proofCode -ne 0) { throw "Verification failed with exit $proofCode. See $hostEvidence." }
    $receipt = Get-Content -Raw (Join-Path $hostEvidence 'result.json') | ConvertFrom-Json
    if ($receipt.status -ne 'PASS') { throw 'The verifier did not issue a passing receipt.' }
    $exitCode = 0
} catch {
    [Console]::Error.WriteLine($_.Exception.Message)
} finally {
    try {
        if ($swapActive) { WslRoot /sbin/swapoff $swapPath; $swapActive = $false }
        if ($swapCreated -and !$swapActive) { Docker exec $container unlink "/work/$swapName" }
    } catch { [Console]::Error.WriteLine($_.Exception.Message); $exitCode = 1 }
    try { if ($null -ne $oldMap) { WslRoot /sbin/sysctl -w "vm.max_map_count=$oldMap" } }
    catch { [Console]::Error.WriteLine($_.Exception.Message); $exitCode = 1 }
    try { if ($stopContainer) { Docker stop $container } }
    catch { [Console]::Error.WriteLine($_.Exception.Message); $exitCode = 1 }
    $lock.Dispose()
}
if ($exitCode -eq 0) { Write-Host "PASS. Local evidence in $hostEvidence" }
exit $exitCode
