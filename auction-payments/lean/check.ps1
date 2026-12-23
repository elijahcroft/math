# Re-checks the whole proof, one file at a time, using a Mathlib v4.37.1 that is already built.
# The Mathlib folder is only read, never written to.
param([string]$Packages = "$env:USERPROFILE\lean\laplacian-energy\.lake\packages", [string[]]$Only = @())
$ErrorActionPreference = 'Continue'
Set-Location $PSScriptRoot
$out = Join-Path $PSScriptRoot '.lake\build\lib\lean'
New-Item -ItemType Directory -Force (Join-Path $out 'CoreAuction') | Out-Null
$libs = Get-ChildItem $Packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } | Where-Object { Test-Path $_ }
if (-not $libs) { Write-Output "No built Mathlib found in $Packages"; exit 1 }
$env:LEAN_PATH = (@($libs) + $out) -join ';'
$bin = "$env:USERPROFILE\.elan\bin"
$tc = '+' + (Get-Content (Join-Path $PSScriptRoot 'lean-toolchain') -TotalCount 1).Trim()
$all = 'Defs', 'General', 'Example', 'Main', 'Bound', 'Sanity', 'Audit'
$todo = if ($Only.Count) { $Only } else { $all }
foreach ($m in $todo) {
  Write-Output "checking $m"
  & "$bin\lean.exe" $tc -o "$out\CoreAuction\$m.olean" "CoreAuction\$m.lean"
  if ($LASTEXITCODE -ne 0) { Write-Output "FAILED in $m"; exit 1 }
}
if ($Only.Count) { exit 0 }
Write-Output 'checking that a wrong number is rejected (Lean must report an error here)'
$log = & "$bin\lean.exe" $tc 'CoreAuction\WrongNumber.lean'
if ($LASTEXITCODE -eq 0) { Write-Output 'PROBLEM: the wrong number was accepted'; exit 1 }
$log | Select-Object -First 4
Write-Output 'rejected, as it should be'
Write-Output 'second check with leanchecker, one module at a time to keep memory low'
foreach ($m in 'Defs', 'General', 'Example', 'Main', 'Bound', 'Sanity') {
  & "$bin\leanchecker.exe" $tc "CoreAuction.$m"
  if ($LASTEXITCODE -ne 0) { Write-Output "FAILED in leanchecker, $m"; exit 1 }
  Write-Output "leanchecker: $m ok"
}
Write-Output 'All good.'
