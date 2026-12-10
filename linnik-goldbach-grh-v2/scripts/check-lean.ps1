param(
    [string[]] $Files,
    [string] $Lean,
    [string] $Packages,
    [int] $MemoryMiB = 1450,
    [int] $WorkingSetMiB = 640
)

$ErrorActionPreference = 'Stop'
$project = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
if (-not $Files) {
    $Files = @(
        'Linnik/CellTable.lean',
        'Linnik/Checkpoints.lean',
        'Linnik/Enclosures.lean',
        'Linnik/Selberg.lean',
        'Linnik/Splitting.lean',
        'Linnik/Bridge.lean',
        'Linnik/DirichletGRH.lean',
        'Linnik/Budget.lean',
        'Linnik/ArcErrors.lean',
        'Linnik/Weights.lean',
        'Linnik/FourierKernel.lean',
        'Linnik/Transfer.lean',
        'Linnik/ArithmeticBounds.lean',
        'Linnik/Composition.lean',
        'Linnik.lean'
    ) | Where-Object { Test-Path -LiteralPath (Join-Path $project $_) }
}
if (-not $Lean) {
    $Lean = (Get-Command lean -ErrorAction Stop).Source
}

$oleanDir = '.lake/build/lib/lean'
if (-not $Packages) { $Packages = Join-Path $project '.lake/packages' }
$paths = @($oleanDir)
if (Test-Path -LiteralPath $Packages) {
    foreach ($package in Get-ChildItem -LiteralPath $Packages -Directory) {
        $libdir = Join-Path $package.FullName '.lake/build/lib/lean'
        if (Test-Path -LiteralPath $libdir) { $paths += $libdir }
    }
}
if ($env:LEAN_PATH) { $paths += $env:LEAN_PATH }

if ($WorkingSetMiB -gt 0 -and -not ('LinnikWorkingSet' -as [type])) {
    Add-Type @'
using System;
using System.Runtime.InteropServices;
public static class LinnikWorkingSet {
    [DllImport("kernel32.dll", SetLastError = true)]
    public static extern bool SetProcessWorkingSetSizeEx(
        IntPtr process, UIntPtr min, UIntPtr max, uint flags);
}
'@
}

$previousPath = $env:LEAN_PATH
$previousThreads = $env:LEAN_NUM_THREADS
$lock = [Threading.Mutex]::new($false, 'Global\LinnikLeanCompile')
$locked = $false
Push-Location -LiteralPath $project
try {
    try { $locked = $lock.WaitOne() }
    catch [Threading.AbandonedMutexException] { $locked = $true }
    $env:LEAN_PATH = $paths -join [IO.Path]::PathSeparator
    $env:LEAN_NUM_THREADS = '1'
    foreach ($file in $Files) {
        if (-not (Test-Path -LiteralPath $file -PathType Leaf)) { throw "Missing Lean file: $file" }
        $module = [IO.Path]::ChangeExtension($file, 'olean')
        $out = Join-Path $oleanDir $module
        New-Item -ItemType Directory -Force -Path (Split-Path -Parent $out) | Out-Null
        Write-Host "Checking $file"
        $argsForLean = @('-j1', "-M$MemoryMiB", '-o', "`"$out`"", "`"$file`"")
        $process = Start-Process -FilePath $Lean -ArgumentList $argsForLean -NoNewWindow -PassThru
        if ($WorkingSetMiB -gt 0) {
            $maxBytes = [UIntPtr]::new([UInt64]($WorkingSetMiB * 1MB))
            $minBytes = [UIntPtr]::new([UInt64](64MB))
            if (-not $process.HasExited -and -not [LinnikWorkingSet]::SetProcessWorkingSetSizeEx(
                    $process.Handle, $minBytes, $maxBytes, 6)) {
                Write-Host 'Using the OS-managed working set and the Lean memory limit.'
            }
        }
        $process.WaitForExit()
        if ($process.ExitCode -ne 0) { throw "Lean failed for $file (exit $($process.ExitCode))" }
    }
} finally {
    if ($locked) { $lock.ReleaseMutex() }
    $lock.Dispose()
    $env:LEAN_PATH = $previousPath
    $env:LEAN_NUM_THREADS = $previousThreads
    Pop-Location
}
