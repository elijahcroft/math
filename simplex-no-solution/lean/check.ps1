# Re-checks the whole proof, one file at a time, using a Mathlib v4.37.1 that is already built.
# The Mathlib folder is only read, never written to.
param([string]$Packages = "$env:USERPROFILE\lean\laplacian-energy\.lake\packages")
$ErrorActionPreference = 'Continue'
Set-Location $PSScriptRoot
$out = Join-Path $PSScriptRoot '.lake\build\lib\lean'
New-Item -ItemType Directory -Force (Join-Path $out 'SimplexMissing') | Out-Null
$libs = Get-ChildItem $Packages -Directory | ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } | Where-Object { Test-Path $_ }
if (-not $libs) { Write-Output "No built Mathlib found in $Packages"; exit 1 }
$env:LEAN_PATH = (@($libs) + $out) -join ';'
$bin = "$env:USERPROFILE\.elan\bin"
$tc = '+' + (Get-Content (Join-Path $PSScriptRoot 'lean-toolchain') -TotalCount 1).Trim()
foreach ($m in 'Defs', 'Arith', 'Geometry', 'Main', 'Sanity', 'Audit') {
  Write-Output "checking $m"
  & "$bin\lean.exe" $tc -o "$out\SimplexMissing\$m.olean" "SimplexMissing\$m.lean"
  if ($LASTEXITCODE -ne 0) { Write-Output "FAILED in $m"; exit 1 }
}
Write-Output 'second check with leanchecker'
& "$bin\leanchecker.exe" $tc SimplexMissing.Defs SimplexMissing.Arith SimplexMissing.Geometry SimplexMissing.Main SimplexMissing.Sanity
if ($LASTEXITCODE -ne 0) { Write-Output 'FAILED in leanchecker'; exit 1 }
Write-Output 'All good.'
