param(
    [string[]] $Files,
    [string] $Lean,
    [string] $Packages,
    [int] $MemoryMiB = 1500,
    [int] $WorkingSetMiB = 640
)

$ErrorActionPreference = 'Stop'
$project = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '..')).Path
if (-not $Files) {
    $Files = @(
        'GaussianLinnik/Gaussian.lean',
        'GaussianLinnik/LocalCertificate.lean',
        'GaussianLinnik/Romanov.lean',
        'GaussianLinnik/ZeroWaves.lean',
        'GaussianLinnik/Deviations.lean',
        'GaussianLinnik/MomentConstants.lean',
        'GaussianLinnik/Region.lean',
        'GaussianLinnik/Fourier.lean',
        'GaussianLinnik/Circle.lean',
        'GaussianLinnik.lean',
        'GaussianLinnik/Audit.lean'
    )
}
if (-not $Lean) { $Lean = (Get-Command lean -ErrorAction Stop).Source }
if (-not $Packages) { $Packages = Join-Path $project '.lake/packages' }

$output = '.lean-build'
$paths = @($output)
foreach ($package in Get-ChildItem -LiteralPath $Packages -Directory) {
    $library = Join-Path $package.FullName '.lake/build/lib/lean'
    if (Test-Path -LiteralPath $library) { $paths += $library }
}
if ($env:LEAN_PATH) { $paths += $env:LEAN_PATH }

if ($WorkingSetMiB -gt 0 -and -not ('GaussianLeanWorkingSet' -as [type])) {
    Add-Type @'
using System;
using System.Runtime.InteropServices;
public static class GaussianLeanWorkingSet {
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
        $olean = Join-Path $output ([IO.Path]::ChangeExtension($file, 'olean'))
        New-Item -ItemType Directory -Force -Path (Split-Path -Parent $olean) | Out-Null
        Write-Host "Checking $file"
        $arguments = @('-j1', "-M$MemoryMiB", '-o', "`"$olean`"", "`"$file`"")
        $process = Start-Process -FilePath $Lean -ArgumentList $arguments -NoNewWindow -PassThru
        if ($WorkingSetMiB -gt 0 -and -not $process.HasExited) {
            $maximum = [UIntPtr]::new([UInt64]($WorkingSetMiB * 1MB))
            $minimum = [UIntPtr]::new([UInt64](64MB))
            if ([GaussianLeanWorkingSet]::SetProcessWorkingSetSizeEx($process.Handle, $minimum, $maximum, 6)) {
                Write-Host "Windows working-set limit: $WorkingSetMiB MiB"
            } else {
                Write-Host 'Windows is managing the process working set; the Lean memory limit is active.'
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
