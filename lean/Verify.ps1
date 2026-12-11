param([string]$PackageCache)

$ErrorActionPreference = 'Stop'
$library = 'OuterplanarStrong'
$verifyRoot = (Resolve-Path -LiteralPath $PSScriptRoot).Path
$priorLeanPath = $env:LEAN_PATH
if ($PackageCache) {
    $PackageCache = (Resolve-Path -LiteralPath $PackageCache).Path
}

Push-Location -LiteralPath $verifyRoot
try {
    if ($PackageCache) {
        $toolchain = (Get-Content -Raw -LiteralPath 'lean-toolchain').Trim()
        $dependencies = @(Get-ChildItem -LiteralPath $PackageCache -Directory |
            ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
            Where-Object { Test-Path -LiteralPath $_ -PathType Container })
        $output = (New-Item -ItemType Directory -Path '.lake/verify/lib/lean' -Force).FullName
        $env:LEAN_PATH = (@($output) + $dependencies) -join [IO.Path]::PathSeparator
        $modules = @{}
        $sources = @((Get-Item -LiteralPath "$library.lean")) +
            @(Get-ChildItem -LiteralPath $library -Filter '*.lean' -File -Recurse)
        foreach ($source in $sources) {
            $relative = [IO.Path]::GetRelativePath($verifyRoot, $source.FullName)
            $module = ($relative -replace '\.lean$', '') -replace '[\\/]', '.'
            $modules[$module] = $relative
        }
        $built = @{}
        while ($built.Count -lt $modules.Count) {
            $before = $built.Count
            foreach ($module in $modules.Keys | Sort-Object) {
                if ($built.ContainsKey($module)) { continue }
                $relative = $modules[$module]
                $imports = @(Select-String -LiteralPath $relative -Pattern '^\s*import\s+(\S+)' |
                    ForEach-Object { $_.Matches[0].Groups[1].Value })
                $pending = @($imports | Where-Object {
                    $modules.ContainsKey($_) -and !$built.ContainsKey($_)
                })
                if ($pending.Count -gt 0) { continue }
                $object = Join-Path $output ($relative -replace '\.lean$', '.olean')
                New-Item -ItemType Directory -Path (Split-Path -Parent $object) -Force | Out-Null
                & lean "+$toolchain" '-o' $object $relative
                if ($LASTEXITCODE -ne 0) { throw "Compilation failed in $relative." }
                $built[$module] = $true
            }
            if ($built.Count -eq $before) { throw 'The local imports contain a dependency cycle.' }
        }
        & lean "+$toolchain" '--version'
        $audit = & lean "+$toolchain" 'Audit.lean'
    } else {
        & lake build
        if ($LASTEXITCODE -ne 0) { throw 'Lake build failed.' }
        & lake env lean '--version'
        $audit = & lake env lean 'Audit.lean'
    }
    if ($LASTEXITCODE -ne 0) { throw 'The theorem-type audit failed.' }
    $audit
    $expect = @(Select-String -LiteralPath 'Audit.lean' -Pattern '^#print axioms ').Count
    $reports = [regex]::Matches(($audit -join [Environment]::NewLine),
        'depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms')
    if ($reports.Count -ne $expect) { throw 'The audit did not report every requested theorem.' }
    foreach ($report in $reports) {
        foreach ($axiom in ($report.Groups[1].Value -split ',')) {
            $axiom = $axiom.Trim()
            if ($axiom -and $axiom -notin @('propext', 'Classical.choice', 'Quot.sound')) {
                throw "Unexpected axiom: $axiom"
            }
        }
    }
    "Verified $expect theorem axiom reports."
} finally {
    $env:LEAN_PATH = $priorLeanPath
    Pop-Location
}

