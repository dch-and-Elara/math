param([string]$OutputDir, [switch]$Resume)
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot
$dest = [IO.Path]::GetFullPath($OutputDir)
if ((Test-Path -LiteralPath $dest) -and !$Resume) { throw 'Use an empty new directory for a clean run' }
[void][IO.Directory]::CreateDirectory($dest)
$lib=Get-ChildItem -Directory -LiteralPath '.lake/packages' | ForEach-Object {Join-Path $_.FullName '.lake/build/lib/lean'}
$env:LEAN_PATH=(@($dest)+$lib) -join [IO.Path]::PathSeparator
$env:LEAN_NUM_THREADS = '1'
$sourceFiles = @{}
foreach ($file in Get-ChildItem -Path './*/*.lean' -File) {
  $sourceFiles["$($file.Directory.Name).$($file.BaseName)"] = "$($file.Directory.Name)/$($file.Name)"
}
$sourceFiles['Complete']='Complete.lean'
$sourceFiles['Journal']='Journal.lean'
$finished=@{}
$lock=[Threading.Mutex]::new($false,'Local\Journal3LeanA')
function Build-ProofModule([string]$ModuleName) {
  if ($finished.ContainsKey($ModuleName)) {return}
  $src=$sourceFiles[$ModuleName]
  $object=Join-Path $dest ($src -replace '\.lean$','.olean')
  $stamp="$object.sha256"
  $hash=(Get-FileHash -LiteralPath $src -Algorithm SHA256).Hash
  $deps=@(Select-String -LiteralPath $src -Pattern '^import\s+([A-Za-z0-9_.]+)' | ForEach-Object {$_.Matches[0].Groups[1].Value})
  foreach ($dep in $deps) {
    if ($sourceFiles.ContainsKey($dep)) {
      Build-ProofModule $dep
      $hash+=" $($finished[$dep])"
    }
  }
  $sha=[System.Security.Cryptography.SHA256]::HashData([Text.Encoding]::UTF8.GetBytes($hash))
  $key=[Convert]::ToHexString($sha)
  if ($Resume -and (Test-Path -LiteralPath $stamp) -and (Test-Path -LiteralPath $object) -and ((Get-Content -LiteralPath $stamp -Raw).Trim() -eq "$key $((Get-FileHash -LiteralPath $object).Hash)")) {
    $finished[$ModuleName]=$key
    return
  }
  [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($object))
  try {
    try { [void]$lock.WaitOne() } catch [Threading.AbandonedMutexException] {}
    Write-Output "BUILD $ModuleName $($finished.Count) $(Get-Date -Format o)"
    & lean -j1 -o $object $src *> "$object.log"
    if ($LASTEXITCODE -ne 0 -or (Select-String -LiteralPath "$object.log" -Pattern 'sorryAx|declaration uses .sorry.' -Quiet)) {
      Get-Content -LiteralPath "$object.log" -First 45
      throw "Compilation failed for $ModuleName"
    }
    "$key $((Get-FileHash -LiteralPath $object).Hash)" | Set-Content -LiteralPath $stamp -Encoding ascii
    $finished[$ModuleName]=$key
  } finally { $lock.ReleaseMutex() }
}
try {
  foreach ($m in @($sourceFiles.Keys | Sort-Object)) {Build-ProofModule $m}
  Write-Output "BUILT $($finished.Count) modules"
} finally { $lock.Dispose() }

