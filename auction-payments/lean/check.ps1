# Re-checks the whole proof, one file at a time, using a Mathlib v4.37.1 that is already built.
# The Mathlib folder is only read, never written to.
# Memory: Lean gets the cap -M, and any program that grows beyond the cap by 500 MB is stopped.
# Usage: check.ps1            everything
#        check.ps1 -Only Bound   one file (the files it imports must have been checked before)
param([string]$Packages = "$env:USERPROFILE\lean\laplacian-energy\.lake\packages",
  [string[]]$Only = @(), [int]$MaxMB = 3000, [int]$Seconds = 600)
$ErrorActionPreference = 'Continue'
[Console]::OutputEncoding = New-Object System.Text.UTF8Encoding $false
Set-Location $PSScriptRoot
$out = Join-Path $PSScriptRoot '.lake\build\lib\lean'
New-Item -ItemType Directory -Force (Join-Path $out 'CoreAuction') | Out-Null
$libs = Get-ChildItem $Packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } | Where-Object { Test-Path $_ }
if (-not $libs) { Write-Output "No built Mathlib found in $Packages"; exit 1 }
$env:LEAN_PATH = (@($libs) + $out) -join ';'
$version = (Get-Content (Join-Path $PSScriptRoot 'lean-toolchain') -TotalCount 1).Trim()
$bin = "$env:USERPROFILE\.elan\toolchains\" + $version.Replace('/', '--').Replace(':', '---') + '\bin'
$tmp = Join-Path $env:TEMP ('core_auction_' + $PID)

function Invoke-Capped([string]$Exe, [string[]]$Arguments) {
  $p = Start-Process -FilePath "$bin\$Exe" -ArgumentList $Arguments -NoNewWindow -PassThru -RedirectStandardOutput "$tmp.out" -RedirectStandardError "$tmp.err"
  $null = $p.Handle; $peak = 0; $t0 = Get-Date; $killed = $false
  while (-not $p.HasExited) {
    Start-Sleep -Milliseconds 300; $p.Refresh()
    if (-not $p.HasExited) { $peak = [math]::Max($peak, $p.WorkingSet64 / 1MB) }
    if ($peak -gt $MaxMB + 500 -or ((Get-Date) - $t0).TotalSeconds -gt $Seconds) { $p.Kill(); $killed = $true; break }
  }
  $p.WaitForExit()
  $script:text = @(Get-Content "$tmp.out" -Encoding UTF8) + @(Get-Content "$tmp.err" -Encoding UTF8)
  $script:code = if ($killed) { 99 } else { $p.ExitCode }
  $script:note = '{0:N0} s, peak {1:N0} MB' -f ((Get-Date) - $t0).TotalSeconds, $peak
  Remove-Item "$tmp.out", "$tmp.err" -ErrorAction SilentlyContinue
}

$modules = 'Defs', 'General', 'Example', 'Main', 'Bound', 'Sanity', 'Certificate', 'MinRevenue', 'Padding',
  'SixWinners', 'Threshold', 'TenWinners', 'MinRevThreshold', 'SanityThreshold'
$todo = if ($Only.Count) { $Only } else { $modules + 'Audit' + 'AuditThreshold' }
foreach ($m in $todo) {
  Invoke-Capped 'lean.exe' @('-M', "$MaxMB", '-o', "`"$out\CoreAuction\$m.olean`"", "CoreAuction\$m.lean")
  Write-Output "lean: $m ($note)"; $text
  if ($code -ne 0) { Write-Output "FAILED in $m (code $code)"; exit 1 }
}
if ($Only.Count) { exit 0 }
Write-Output 'checking that wrong numbers are rejected (Lean must report an error in these files)'
foreach ($m in 'WrongNumber', 'WrongThreshold') {
  Invoke-Capped 'lean.exe' @('-M', "$MaxMB", "CoreAuction\$m.lean")
  $errors = @($text | Where-Object { $_ -match 'error' })
  if ($code -ne 1 -or -not $errors.Count) { Write-Output "PROBLEM: $m did not fail as expected (code $code)"; $text; exit 1 }
  Write-Output "$m rejected, as it should be:"; $errors
}
Write-Output 'second check with leanchecker, one module at a time'
foreach ($m in $modules) {
  Invoke-Capped 'leanchecker.exe' @("CoreAuction.$m")
  if ($code -ne 0) { Write-Output "FAILED in leanchecker, $m (code $code, $note)"; $text; exit 1 }
  Write-Output "leanchecker: $m ok ($note)"
}
Write-Output 'All good.'
exit 0
