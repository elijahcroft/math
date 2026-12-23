# Re-checks the whole proof, one file at a time, using a Mathlib v4.37.1 that is already built.
# The Mathlib folder is only read, never written to.
# Memory: Lean gets the cap -M, any program that grows beyond the cap by 500 MB is stopped,
# nothing starts while another Lean program runs or less than 2.2 GB of memory is free, and a program above 2 GB is stopped if less than 1 GB is free.
# Usage: check.ps1               everything
#        check.ps1 -Only Core   one file (the files it imports must have been checked before)
param([string]$Packages = "$env:USERPROFILE\lean\laplacian-energy\.lake\packages",
  [string[]]$Only = @(), [int]$MaxMB = 3000, [int]$Seconds = 600, [int]$WaitSeconds = 480)
$ErrorActionPreference = 'Continue'
[Console]::OutputEncoding = New-Object System.Text.UTF8Encoding $false
Set-Location $PSScriptRoot
$out = Join-Path $PSScriptRoot '.lake\build\lib\lean'
New-Item -ItemType Directory -Force (Join-Path $out 'BoldPlay') | Out-Null
$libs = Get-ChildItem $Packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } | Where-Object { Test-Path $_ }
if (-not $libs) { Write-Output "No built Mathlib found in $Packages"; exit 1 }
$env:LEAN_PATH = (@($libs) + $out) -join ';'
$version = (Get-Content (Join-Path $PSScriptRoot 'lean-toolchain') -TotalCount 1).Trim()
$bin = "$env:USERPROFILE\.elan\toolchains\" + $version.Replace('/', '--').Replace(':', '---') + '\bin'
$tmp = Join-Path $PSScriptRoot ('.lake\run_' + $PID)

function Wait-Memory {
  $t = Get-Date
  while ((Get-Process lean, leanchecker -ErrorAction SilentlyContinue) -or (Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory / 1KB -lt 2200) {
    if (((Get-Date) - $t).TotalSeconds -gt $WaitSeconds) { Write-Output 'Another Lean program is running or less than 2.2 GB of memory is free; stopped waiting.'; exit 2 }
    Start-Sleep -Seconds 5
  }
}

function Invoke-Capped([string]$Exe, [string[]]$Arguments) {
  $p = Start-Process -FilePath "$bin\$Exe" -ArgumentList $Arguments -NoNewWindow -PassThru -RedirectStandardOutput "$tmp.out" -RedirectStandardError "$tmp.err"
  $null = $p.Handle; $peak = 0; $t0 = Get-Date; $killed = $false
  while (-not $p.HasExited) {
    Start-Sleep -Milliseconds 300; $p.Refresh()
    if (-not $p.HasExited) { $peak = [math]::Max($peak, $p.WorkingSet64 / 1MB) }
    $low = $false
    if (-not $p.HasExited -and $p.WorkingSet64 / 1MB -gt 2000) { $low = (Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory / 1KB -lt 1000 }
    if ($low -or $peak -gt $MaxMB + 500 -or ((Get-Date) - $t0).TotalSeconds -gt $Seconds) { $p.Kill(); $killed = $true; break }
  }
  $p.WaitForExit()
  $script:text = @(Get-Content "$tmp.out" -Encoding UTF8) + @(Get-Content "$tmp.err" -Encoding UTF8)
  $script:code = if ($killed) { 99 } else { $p.ExitCode }
  $script:note = '{0:N0} s, peak {1:N0} MB' -f ((Get-Date) - $t0).TotalSeconds, $peak
  Remove-Item "$tmp.out", "$tmp.err" -ErrorAction SilentlyContinue
}

$modules = 'Statement', 'Value', 'OnlyIf', 'Cost', 'Common', 'Small', 'Classic', 'Large', 'Inverse', 'Main', 'Model', 'Examples'
$todo = if ($Only.Count) { $Only } else { $modules + 'Audit' }
foreach ($m in $todo) {
  Wait-Memory
  Invoke-Capped 'lean.exe' @('-M', "$MaxMB", '-o', "`"$out\BoldPlay\$m.olean`"", "BoldPlay\$m.lean")
  Write-Output "lean: $m ($note)"; $text
  if ($code -ne 0) { Write-Output "FAILED in $m (code $code)"; exit 1 }
}
if ($Only.Count) { exit 0 }
$bad = Select-String -Path 'BoldPlay\*.lean' -Pattern '\b(sorry|admit|native_decide|axiom)\b' | Where-Object { $_.Path -notmatch 'Audit' }
if ($bad) { Write-Output 'FAILED: forbidden words found'; $bad; exit 1 }
$axioms = [regex]::Matches(($text -join ' '), 'depends on axioms: \[([^\]]*)\]') | ForEach-Object { $_.Groups[1].Value -split ',\s*' } | Sort-Object -Unique
Write-Output ('axioms used: ' + ($axioms -join ', '))
if ($axioms | Where-Object { $_ -notin 'propext', 'Classical.choice', 'Quot.sound' }) { Write-Output 'FAILED: other axioms'; exit 1 }
Write-Output 'second check with leanchecker, one module at a time'
foreach ($m in $modules + 'Audit') {
  Wait-Memory
  Invoke-Capped 'leanchecker.exe' @("BoldPlay.$m")
  if ($code -ne 0) { Write-Output "FAILED in leanchecker, $m (code $code, $note)"; $text; exit 1 }
  Write-Output "leanchecker: $m ok ($note)"
}
Write-Output 'All good.'
exit 0
