$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
. (Join-Path $PSScriptRoot '../scripts/lint_coverage.ps1')

# Representative output of the pinned Batteries frontend.
$Modules = @('GuthMaynard.Transfer', 'GuthMaynardExternal.Basic', 'HardyZ',
  'Nonvanishing', 'CompletedZetaSymmetry', 'FiniteDirichletPolynomial',
  'CrossNormProduct', 'PublicationContract')
$Counts = @(9074, 275, 13, 3, 9, 9, 8, 11)
$Generated = @(7021, 883, 3, 0, 1, 0, 0, 17)
$Reports = @(for ($i = 0; $i -lt $Modules.Count; $i++) {
  $prefix = $Modules[$i].Split('.')[0]
  "-- Found 0 errors in $($Counts[$i]) declarations (plus $($Generated[$i]) automatically generated ones) in $prefix with 16 linters"
})

function Confirm-LintCase([string]$Name, [bool]$Pass, [string[]]$Lines, [string[]]$Graph = $Modules) {
  $Result = Get-FoundationLintCoverage -Lines $Lines -RootModules $Graph
  if (($Result.problems.Count -eq 0) -ne $Pass) { throw "$Name failed: $($Result.problems)" }
  if ($Name -eq 'baseline' -and ($Result.declarations -ne 9402 -or $Result.generated -ne 7925)) {
    throw 'Incorrect coverage totals'
  }
  Write-Output "PASS $Name"
}

Confirm-LintCase 'baseline' $true $Reports
Confirm-LintCase 'growth' $true ($Reports -replace '9074 declarations', '9075 declarations')
Confirm-LintCase 'empty output' $false @()
Confirm-LintCase 'empty root' $false @('-- Found 0 errors in 0 declarations (plus 0 automatically generated ones) in RiemannZeta with 16 linters')
Confirm-LintCase 'missing prefix' $false $Reports[0..6]
Confirm-LintCase 'duplicate' $false ($Reports + $Reports[0])
Confirm-LintCase 'partial coverage despite same total' $false ($Reports -replace '9074 declarations', '9075 declarations' -replace '275 declarations', '274 declarations')
Confirm-LintCase 'fewer linters' $false ($Reports -replace '16 linters', '15 linters')
Confirm-LintCase 'skipped checks' $false ($Reports + '-- (slow linters skipped)')
Confirm-LintCase 'new module family' $false $Reports ($Modules + 'Extra.NewModule')
Confirm-LintCase 'lost module family' $false $Reports $Modules[0..6]
Confirm-LintCase 'linter error' $false ($Reports -replace 'Found 0 errors', 'Found 1 error')
