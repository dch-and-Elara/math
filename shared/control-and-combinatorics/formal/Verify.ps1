[CmdletBinding()]
param([switch]$CompleteOnly, [switch]$ReplayCombinatorics,
      [string]$SerialDir, [switch]$UseLake)

$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
  $env:LEAN_PATH = $null
  $env:LEAN_NUM_THREADS = '1'
  $version = lean --version
  if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.37\.1,') { throw "Expected Lean 4.37.1. Found $version" }
  Write-Output $version
  $manifest = Get-Content -LiteralPath 'lake-manifest.json' -Raw | ConvertFrom-Json
  $rev = ($manifest.packages | Where-Object name -eq 'mathlib').rev
  if ($rev -ne '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf') { throw "Unexpected mathlib revision $rev" }
  if (!(Test-Path -LiteralPath '.lake\packages\mathlib\.lake\build\lib\lean\Mathlib')) {
    lake exe cache get
    if ($LASTEXITCODE -ne 0) { throw "Dependency cache retrieval failed" }
  }
  $actual = git -C .lake/packages/mathlib rev-parse HEAD
  if ($LASTEXITCODE -ne 0 -or $actual -ne $rev) { throw "mathlib mismatch $actual" }
  Write-Output "mathlib $actual"
  $roots = @('Weights','Determinant','Design','Blocks','Forests','Ordinary','Tree','LongEars','ExtendEars')
  $target = '+Complete'
  $checker = 'AuditComplete.lean'
  $expected = @('Complete')
  if (!$CompleteOnly) {
    $target = 'Journal'
    $checker = 'Audit.lean'
    $roots += @('Achieve','ActiveBins','AllPolicies','Annulus','AxisCode','AxisGain','BinEffort','BinTail','CapPacking','CapsReady','Cell','CentralReadout','CentralReceiver','ClassicalAchieve','ClassicalSets','Clipping','ClusterTest','Coarse','Comparison','ComparisonBound','Concentration','Correction','CostErrors','Ensembles','ExactSteering','Exclusion','FineCaps','FineLoss','FineTests','FineWindows','Fractional','GainExponent','Gaussian','GeneralRate','GeneralSteering','HigherNS','InnerCorrection','KernelBound','Lenses','LiftReadout','LinearControl','Localization','ModeCharge','ModeDirections','ModeEffort','ModeGroups','ModeReplace','ModeUpper','NSGain','NSMiss','NSTracking','OuterReceiver','OuterSource','PackedSum','Partition','Planar','PlanarNS','Posterior','Profitable','PureFive','QuantumBins','QuantumCaps','QuantumConclusion','QuantumCost','QuantumGeometry','QuantumOrder','QuantumScalar','QuantumTest','QuantumWindows','RareReadout','RateBridge','Readout','ReadoutSum','Receiver','Replacement','ResidualBound','SectorEffort','SectorGrid','SeparatedCells','Separation','Shorting','SignalGrid','SourceBins','SourceDecay','SourceUpper','SteeringGain','Testing','ThreePoint','Threshold','TotalEffort','TripleSum','UniformScatter','Window','WindowProjection','WindowSeparation','WindowSum','Zonal','Zonal3')
    $expected += 'Journal'
  }
  $files = foreach ($dir in $roots) { Get-ChildItem -LiteralPath $dir -Filter '*.lean' -File }
  foreach ($f in $files) { $expected += "$($f.Directory.Name).$($f.BaseName)" }
  $paths = @($files.FullName) + @('Complete.lean',$checker)
  if (!$CompleteOnly) {
    $paths += @('Journal.lean','Statements.lean')
    $allSources = @(Get-ChildItem -Path './*/*.lean' -File | ForEach-Object { $_.FullName })
    if (Compare-Object $allSources $files.FullName) {throw 'Unlisted source directory'}
  }
  $unsafeLines = Select-String -LiteralPath $paths -Pattern '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|extern|exact\?|apply\?)\b' -CaseSensitive |
    Where-Object { $_.Line -notmatch '^\s*(--|/-)' -and $_.Line -notmatch 'Unexpected axiom' }
  if ($unsafeLines) { $unsafeLines | ForEach-Object { Write-Output "$($_.Path) $($_.LineNumber) $($_.Line)" }; throw 'Source check failed' }
  $serial = !$UseLake -and (!$CompleteOnly -or $SerialDir)
  if ($serial) {
    if (!$SerialDir) { $SerialDir = Join-Path $PSScriptRoot '.lake/serial' }
    $SerialDir = [IO.Path]::GetFullPath($SerialDir,$PSScriptRoot)
    & "$PSScriptRoot/Serial.ps1" -OutputDir $SerialDir -Resume
    if (!$?) {throw 'Serial build failed'}
    Write-Output "Serial Lean build with isolated project outputs"
  } else {
    lake --log-level=error build $target
    if ($LASTEXITCODE -ne 0) { throw 'Lake build failed' }
    $env:LEAN_PATH = (lake env pwsh -NoProfile -Command '$env:LEAN_PATH')
    if ($LASTEXITCODE -ne 0) {throw 'Lake search path failed'}
  }
  Write-Output "Build completed successfully for $target"
  $summary = lean -j1 $checker
  $exit = $LASTEXITCODE
  $summary | ForEach-Object { Write-Output $_ }
  if ($exit -ne 0 -or !($summary -match '^AXIOM AUDIT FINISHED')) { throw 'Axiom audit failed' }
  $checked = @($summary | Where-Object { $_ -match '^CHECKED ' } | ForEach-Object { ($_ -split ' ')[1] })
  $diff = Compare-Object -ReferenceObject $expected -DifferenceObject $checked
  if ($diff) { $diff | Format-Table | Out-String | Write-Output; throw 'Module coverage mismatch' }
  if (!$CompleteOnly) {
    $types = lean -j1 Statements.lean
    $rc = $LASTEXITCODE
    $types | Write-Output
    if ($rc -ne 0 -or !$types -or ($types -match 'sorryAx')) {throw 'Statement verification failed'}
    Write-Output 'STATEMENTS VERIFIED'
    $file = Join-Path $PSScriptRoot '.lake/replay-modules.txt'
    $checked | Set-Content -LiteralPath $file -Encoding ascii
    $replayed = lean -j1 --run Replay.lean $file
    $rc = $LASTEXITCODE
    $replayed | Write-Output
    if ($rc -ne 0 -or !($replayed -match '^KERNEL REPLAY FINISHED')) { throw 'Kernel replay failed' }
    $counts = @{}
    foreach ($line in $replayed) {
      if ($line -match '^REPLAYED (\S+) (\d+)$') { $counts[$Matches[1]] = [int]$Matches[2] }
    }
    if (Compare-Object $checked @($counts.Keys)) {throw 'Kernel module mismatch'}
    foreach ($line in $replayed) {
      if ($line -match '^COMPILER COMPANION (\S+) (\S+)$') {
        $key = $Matches[1]
        $auxName = $Matches[2]
        if ($auxName -notmatch '(\._unsafe_rec|\.ctorIdx\._impl)$') {throw "Unexpected executable companion $auxName"}
        $counts[$key] += 1
      }
    }
    foreach ($line in $summary) {
      if ($line -match '^CHECKED (\S+) (\d+)$' -and $counts[$Matches[1]] -ne [int]$Matches[2]) {
        throw "Kernel declaration count differs for $line"
      }
    }
  }
  if ($ReplayCombinatorics) {
    $env:LEAN_NUM_THREADS = '1'
    leanchecker -v Weights Determinant Design Blocks Forests Ordinary Tree LongEars ExtendEars Complete
    if ($LASTEXITCODE -ne 0) { throw 'Kernel replay failed' }
  }
  Write-Output "VERIFIED $target with $($checked.Count) imported project modules"
} finally {
  Pop-Location
}
