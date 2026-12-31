#requires -Version 7.0
# Manual local check. No installation or permanent PATH changes.
[CmdletBinding()]
param(
    [switch] $Replay,
    [switch] $Test,
    [switch] $Demo,
    [ValidatePattern('^[0-9]+$')]
    [string] $Heap,
    [switch] $Div235,
    [ValidateRange(1,64)]
    [int] $Threads
)

$ErrorActionPreference = 'Stop'
$oldPath = $env:Path
$oldThreads = $env:LEAN_NUM_THREADS
$localBin = Join-Path $PSScriptRoot '.tools\lean-4.37.1-windows\bin'
function Invoke-IMarkLake {
    param([string[]] $Arguments)
    & lake @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Lake 检查未通过，退出码为 $LASTEXITCODE。" }
}
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($Threads) { $env:LEAN_NUM_THREADS = [string]$Threads }
    elseif (-not $oldThreads) { $env:LEAN_NUM_THREADS = '3' }
    if (Test-Path -LiteralPath (Join-Path $localBin 'lake.exe')) {
        $env:Path = "$localBin;$env:Path"
    }
    if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
        throw '没有找到 Lake。请参考 https://lean-lang.org/install/ 安装 elan。'
    }
    Invoke-IMarkLake @('build')
    Invoke-IMarkLake @('env', 'lean', '-DwarningAsError=true', 'Audit.lean')
    if ($Replay) { Invoke-IMarkLake @('env', 'leanchecker', 'IMark', '--verbose') }
    if ($Test) { Invoke-IMarkLake @('env', 'lean', '--run', 'Tests.lean') }
    if ($Div235 -and -not $Heap) { $Heap = '1000000000000000000' }
    if ($Demo -or $Heap) {
        $demoArgs = @('env', 'lean', '--run', 'Demo.lean')
        if ($Div235) { $demoArgs += '235' }
        if ($Heap) { $demoArgs += $Heap }
        Invoke-IMarkLake $demoArgs
    }
} finally {
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:Path = $oldPath
    Pop-Location
}
