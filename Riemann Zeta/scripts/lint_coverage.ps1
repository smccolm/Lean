# Coverage contract for the default Batteries reports emitted by Lint.lean.
function Get-FoundationLintCoverage {
  param([string[]]$Lines, [string[]]$RootModules)

  # Floors from Lean 4.30.0. Growth is allowed. Review any decrease per prefix.
  $Minimum = [ordered]@{
    GuthMaynard = 9074
    GuthMaynardExternal = 275
    HardyZ = 13
    Nonvanishing = 3
    CompletedZetaSymmetry = 9
    FiniteDirichletPolynomial = 9
    CrossNormProduct = 8
    PublicationContract = 11
  }
  $MinimumLinters = 16
  $Problems = New-Object 'System.Collections.Generic.List[string]'
  $Seen = @{}
  $Total = 0
  $Generated = 0
  $Prefixes = @($RootModules | ForEach-Object { $_.Split('.')[0] } | Sort-Object -Unique)
  foreach ($Prefix in $Prefixes) {
    if ($Prefix -cnotin $Minimum.Keys) { $Problems.Add("Uncovered module prefix $Prefix") }
  }

  $Summary = '^-- Found 0 errors in (\d+) declarations \(plus (\d+) automatically generated ones\) in (\S+) with (\d+) linters$'
  foreach ($Line in $Lines) {
    if ($Line -match 'slow linters skipped') { $Problems.Add('Slow linters were skipped') }
    if ($Line -notmatch '^-- Found ') { continue }
    if ($Line.TrimEnd() -cnotmatch $Summary) {
      $Problems.Add("Unexpected declaration linter report: $Line")
      continue
    }
    $Count = [int]$Matches[1]
    $Auto = [int]$Matches[2]
    $Prefix = $Matches[3]
    $Linters = [int]$Matches[4]
    if ($Prefix -cnotin $Minimum.Keys) {
      $Problems.Add("Unexpected linter prefix $Prefix")
      continue
    }
    if ($Seen.ContainsKey($Prefix)) {
      $Problems.Add("Duplicate linter report for $Prefix")
      continue
    }
    $Seen[$Prefix] = [ordered]@{
      declarations = $Count
      generated = $Auto
      linters = $Linters
      minimumDeclarations = $Minimum[$Prefix]
    }
    $Total += $Count
    $Generated += $Auto
    if ($Count -lt $Minimum[$Prefix] -or $Linters -lt $MinimumLinters) {
      $Problems.Add("$Prefix reported $Count declarations and $Linters linters, expected at least $($Minimum[$Prefix]) and $MinimumLinters")
    }
  }
  foreach ($Prefix in $Minimum.Keys) {
    if ($Prefix -cnotin $Prefixes) { $Problems.Add("Module prefix missing from import graph: $Prefix") }
    if (!$Seen.ContainsKey($Prefix)) { $Problems.Add("Missing linter report for $Prefix") }
  }
  return [ordered]@{
    declarations = $Total
    generated = $Generated
    minimumLinters = $MinimumLinters
    prefixes = $Seen
    problems = $Problems.ToArray()
  }
}
