#requires -Version 7.4
<#
.SYNOPSIS
Cross-check exported proof terms after lake build.
.DESCRIPTION
Each run exports one group to .lake and checks it with nanoda,
leanchecker-paranoid, con-leche and con-ron, in that order.
No programs are installed and no network access is required.
#>
[CmdletBinding()]
param(
    [ValidateSet('Core','Stars','Outcomes','Pointwise','Families','Intervals','Counts','Paths','Earlier','All')]
    [string] $Group = 'Core',
    [ValidateRange(1,16)]
    [int] $Threads = 2
)

$ErrorActionPreference = 'Stop'
$localBin = Join-Path $PSScriptRoot '.tools\lean-4.37.1-windows\bin'
$oldPath = $env:Path
$groups = [ordered]@{
    Core = @(
        'IMark.Long.Rank.bound_of_zero14',
        'IMark.Long.Rank.bound_of_zero23'
    )
    Stars = @(
        'IMark.Long.Stars.uniform',
        'IMark.Long.Stars.one_guess',
        'IMark.Long.Stars.pointwise',
        'IMark.Long.Stars.dictionary14',
        'IMark.Long.Stars.dictionary23',
        'IMark.Long.Stars.omission14',
        'IMark.Long.Stars.omission23',
        'IMark.Long.Sparse.interval14',
        'IMark.Long.Sparse.interval23',
        'IMark.Long.SevenPhase.size',
        'IMark.Long.SevenPhase.witnessed',
        'IMark.Long.SevenPhase.minimal_iff',
        'IMark.Long.Rank.OneSeed.span_iff',
        'IMark.Long.Rank.bound_iff_adjacent',
        'IMark.Long.Rank.bound_of_zero14_tight',
        'IMark.Long.Rank.two_low_iff',
        'IMark.Long.Triples.Words.size',
        'IMark.Long.Triples.Words.witnessed',
        'IMark.Long.Triples.Words.minimal_iff'
    )
    Outcomes = @(
        'IMark.Long.Stars.aperiodic',
        'IMark.Long.Stars.repetition',
        'IMark.Long.Stars.diverse',
        'IMark.Long.Stars.exact_times',
        'IMark.Long.Sparse.adjacent14',
        'IMark.Long.Sparse.adjacent23',
        'IMark.Long.Stars.lower14',
        'IMark.Long.Stars.lower23',
        'IMark.Long.PhaseScale.eventually_small',
        'IMark.Long.PhaseScale.eventually_two'
    )
    Pointwise = @(
        'IMark.Long.Stars.five_multiples',
        'IMark.Long.Stars.no_uniform_iff',
        'IMark.Long.Stars.test_one_heap',
        'IMark.Long.Stars.test_all_seeds',
        'IMark.Long.Stars.pointwise_iff_linear',
        'IMark.Long.Stars.permanent_if_wrong',
        'IMark.Long.Stars.finish14',
        'IMark.Long.Stars.finish23',
        'IMark.Long.Stars.limit14',
        'IMark.Long.Stars.limit23'
    )
    Families = @(
        'IMark.Long.seven_nine',
        'IMark.Long.ratio_two',
        'IMark.Long.Scaling.nonunit_star',
        'IMark.Residue.no_bound_five_single',
        'IMark.Long.Complexity.PairExample.convergent_not_automatic',
        'IMark.Long.Complexity.PairExample.quadratic',
        'IMark.Long.Complexity.zero_entropy',
        'IMark.Long.Complexity.polynomial_growth'
    )
    Intervals = @(
        'IMark.Long.Stars.pointwise_iff_interior',
        'IMark.Long.Stars.infinite_iff_interior',
        'IMark.Long.Stars.finite_iff_nd',
        'IMark.Long.Stars.failure_iff_automatic_sparse',
        'IMark.Long.Stars.density_of_automatic',
        'IMark.Long.Rank.Phase14.Balance.pointwise_iff_slow',
        'IMark.Long.RayBalance.pointwise_iff_full_slow',
        'IMark.Long.Rank.Phase14.Cover.slow',
        'IMark.Long.RayGrid.cover',
        'IMark.Long.RayGrid.lower_density'
    )
    Counts = @(
        'IMark.Long.Stars.pointwise_iff_loss',
        'IMark.Long.Stars.pointwise_iff_superlog',
        'IMark.Long.Stars.slope_dichotomy',
        'IMark.Long.Stars.failure_iff_slope',
        'IMark.Long.Stars.pointwise_iff_shells',
        'IMark.Long.Stars.extra_interior_iff',
        'IMark.Long.Stars.automatic_alternatives',
        'IMark.Long.OutcomeLoss.transport',
        'IMark.Long.SlidingGrid.scale_gap'
    )
    Paths = @(
        'IMark.Long.Rank.Turns14.no_bound_iff_paths',
        'IMark.Long.Rank.Turns14.sync_iff_finalScore',
        'IMark.Long.Rank.Turns14.million_score',
        'IMark.Long.Rank.Turns14.earliest_source',
        'IMark.Long.Rank.Turns.no_bound_iff_paths23',
        'IMark.Long.Rank.Turns.sync_iff_finalScore23',
        'IMark.Long.Rank.Turns.million_score',
        'IMark.Long.Rank.Turns.earliest_source'
    )
    Earlier = @(
        'IMark.table_one',
        'IMark.grundy_eq',
        'IMark.subtract_one',
        'IMark.two_divisors',
        'IMark.three_divisors',
        'IMark.classification',
        'IMark.subtract_coprime',
        'IMark.no_coprime_no_convergence',
        'IMark.Pair.formula',
        'IMark.Pair.value_eq',
        'IMark.Pair.losing',
        'IMark.Pair.unique_four',
        'IMark.Pair.unrestricted',
        'IMark.Pair.reply_sound',
        'IMark.Pair.reply_none',
        'IMark.classification_two',
        'IMark.Fast.eval_correct',
        'IMark.Fast.cache_size',
        'IMark.fast235',
        'IMark.other_rows',
        'IMark.Long.value_eq'
    )
}

function Invoke-IMarkExportGroup {
    param([string] $Name)
    $targets = $groups[$Name]
    $stem = ".lake/check-$($Name.ToLowerInvariant())"
    $dataFile = "$stem.ndjson"
    $configFile = "$stem.json"
    Write-Host "Exporting $Name ($($targets.Count) theorems)"
    & lake env leanexport IMark -- @targets > $dataFile
    if ($LASTEXITCODE -ne 0) { throw "leanexport failed for $Name" }
    @{
        use_stdin = $false
        export_file_path = $dataFile
        permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
        unpermitted_axiom_hard_error = $true
        num_threads = $Threads
        nat_extension = $true
        string_extension = $true
    } | ConvertTo-Json | Set-Content -LiteralPath $configFile -Encoding utf8NoBOM

    Write-Host "Checking $Name with nanoda"
    & lake env nanoda_bin $configFile
    if ($LASTEXITCODE -ne 0) { throw "nanoda failed for $Name" }
    Write-Host "Checking $Name with leanchecker-paranoid"
    & lake env leanchecker-paranoid --from-export $dataFile
    if ($LASTEXITCODE -ne 0) { throw "leanchecker-paranoid failed for $Name" }
    foreach ($checker in @('con-leche','con-ron')) {
        Write-Host "Checking $Name with $checker"
        & lake env $checker "--jobs=$Threads" --verified --progress=60s $dataFile
        if ($LASTEXITCODE -ne 0) { throw "$checker failed for $Name" }
    }
    Write-Host "All four checks passed for $Name"
}

Push-Location -LiteralPath $PSScriptRoot
try {
    if (Test-Path -LiteralPath (Join-Path $localBin 'lake.exe')) {
        $env:Path = "$localBin;$env:Path"
    }
    if ($Group -eq 'All') {
        foreach ($name in $groups.Keys) { Invoke-IMarkExportGroup -Name $name }
    } else {
        Invoke-IMarkExportGroup -Name $Group
    }
} finally {
    $env:Path = $oldPath
    Pop-Location
}
