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
    [ValidateSet('Core','Stars','Outcomes','Pointwise','Families','Intervals','Counts','Paths','Earlier','Deadlines','Triples','Thirty','Repetition','Squares','Extremes','Parity','Errors','Projections','Complexity','All')]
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
    Extremes = @(
        'IMark.Long.Stars.necessary14',
        'IMark.Long.Stars.necessary23',
        'IMark.Long.Stars.exact_full_times',
        'IMark.Long.Stars.last_values',
        'IMark.Long.Sparse.Numerical.exact',
        'IMark.Long.Sparse.Numerical.lower',
        'IMark.Long.Sparse.ray_numerical14',
        'IMark.Long.Sparse.ray_exact_full14',
        'IMark.Long.Sparse.ray_strong_lower14',
        'IMark.Long.Sparse.triple_numerical_full23',
        'IMark.Long.Sparse.triple_exact_full23',
        'IMark.Long.Sparse.triple_strong_lower23',
        'IMark.Long.Sparse.ray_numerical_full23',
        'IMark.Long.Sparse.ray_exact_full23',
        'IMark.Long.Sparse.ray_strong_lower23',
        'IMark.Long.Sparse.ray_adjacent14',
        'IMark.Long.Sparse.ray_interval14',
        'IMark.Long.Sparse.ray_target14',
        'IMark.Long.Sparse.ray_hit14',
        'IMark.Long.Sparse.ray_omission14',
        'IMark.Long.Sparse.ray_entries14',
        'IMark.Long.Sparse.ray_found14',
        'IMark.Long.Sparse.ray_adjacent23',
        'IMark.Long.Sparse.ray_interval23',
        'IMark.Long.Sparse.ray_target23',
        'IMark.Long.Sparse.ray_hit23',
        'IMark.Long.Sparse.ray_omission23',
        'IMark.Long.Sparse.ray_entries23',
        'IMark.Long.Sparse.ray_found23',
        'IMark.Long.Sparse.triple_adjacent23',
        'IMark.Long.Sparse.triple_interval23',
        'IMark.Long.Sparse.triple_target23',
        'IMark.Long.Sparse.triple_hit23',
        'IMark.Long.Sparse.triple_omission23',
        'IMark.Long.Sparse.triple_entries23',
        'IMark.Long.Sparse.triple_found23'
    )
    Parity = @(
        'IMark.Driven.Rules.Switch.test',
        'IMark.Driven.Rules.Switch.extremal',
        'IMark.Driven.Rules.zero_tail',
        'IMark.Driven.Rules.Protected.separated',
        'IMark.Driven.Rules.Separated.no_bound',
        'IMark.Driven.Rules.mixed_parity',
        'IMark.Driven.Rules.odd23_separated',
        'IMark.Driven.Rules.odd23_no_bound',
        'IMark.Driven.Rules.odd_pair_no_bound',
        'IMark.Driven.Rules.odd_progressions',
        'IMark.Driven.Rules.protected_of_cover',
        'IMark.Driven.Rules.initial_odd_separation',
        'IMark.Driven.Rules.initial_odd_no_bound'
    )
    Errors = @(
        'IMark.Long.Train.nearby',
        'IMark.Long.Train.interval',
        'IMark.Long.Train.pointwise_iff_double',
        'IMark.Long.Train.double_window',
        'IMark.Long.Wrong.local_pattern',
        'IMark.Long.Wrong.thirty',
        'IMark.Long.Wrong.errors',
        'IMark.Long.Wrong.guesses',
        'IMark.Long.Wrong.alternatives',
        'IMark.Long.Wrong.settles_iff_half',
        'IMark.Long.Wrong.pointwise_iff_half',
        'IMark.Long.PhaseConfinement.avoid_iff_missing',
        'IMark.Long.PhaseConfinement.Missing.center',
        'IMark.Long.PhaseConfinement.pointwise_iff_all_residues',
        'IMark.Long.PhaseConfinement.pointwise_iff_all_pairs',
        'IMark.Long.PhaseConfinement.failure_iff14',
        'IMark.Long.PhaseConfinement.failure_iff23',
        'IMark.Long.PhaseConfinement.pointwise_iff14',
        'IMark.Long.PhaseConfinement.pointwise_iff23'
    )
    Projections = @(
        'IMark.Long.Matching.Segment.unit_rigid',
        'IMark.Long.Matching.Segment.unit_short',
        'IMark.Long.Matching.unit_defects',
        'IMark.Long.Matching.unit_defects_of_bound',
        'IMark.Long.MultipleDensity.coloured_multiples',
        'IMark.Long.MultipleDensity.centre_window',
        'IMark.Long.MultipleDensity.linear_five',
        'IMark.Long.MultipleDensity.shell_five',
        'IMark.Long.MultipleDensity.iterated_five',
        'IMark.Long.MultipleDensity.joint_multiples',
        'IMark.Long.FirstGrid14.projected_gap_at',
        'IMark.Long.FirstGrid14.density',
        'IMark.Long.FirstGrid14.no_bound_of_sparse',
        'IMark.Long.FirstGrid23.projected_gap_at',
        'IMark.Long.FirstGrid23.density',
        'IMark.Long.FirstGrid23.no_bound_of_sparse'
    )
    Complexity = @(
        'IMark.Long.Stars.pointwise_of_density',
        'IMark.Long.Stars.density_of_separator',
        'IMark.Long.Stars.automatic_full',
        'IMark.Long.Stars.failure_complexity',
        'IMark.Long.GrowthBits.Copies.many_blocks',
        'IMark.Long.GrowthBits.not_automatic_of_sparse',
        'IMark.Long.GrowthBits.quadratic_of_sparse',
        'IMark.Long.GrowthBits.not_automatic_of_sparse_centers'
    )
    Deadlines = @(
        'IMark.Long.Sparse.Flip.range',
        'IMark.Long.Sparse.Flip.zero_range',
        'IMark.Long.Sparse.ray_full_range14',
        'IMark.Long.Sparse.ray_full_interval14',
        'IMark.Long.Sparse.ray_zero_range14',
        'IMark.Long.Sparse.ray_coincide14',
        'IMark.Long.Sparse.triple_full_range23',
        'IMark.Long.Sparse.triple_full_interval23',
        'IMark.Long.Sparse.triple_zero_range23',
        'IMark.Long.Sparse.triple_coincide23',
        'IMark.Long.Sparse.ray_full_range23',
        'IMark.Long.Sparse.ray_full_interval23',
        'IMark.Long.Sparse.ray_zero_range23',
        'IMark.Long.Sparse.ray_mismatch23',
        'IMark.Long.Sparse.ray_later23',
        'IMark.Long.Sparse.ray_second_range23',
        'IMark.Long.Sparse.ray_two_deadlines23',
        'IMark.Long.Sparse.ray_offsets23'
    )
    Triples = @(
        'IMark.Long.Train.cluster14',
        'IMark.Long.Train.cluster_or_third',
        'IMark.Long.Train.forbidden_cell',
        'IMark.Long.Train.stops',
        'IMark.Long.Train.pointwise_iff_triple',
        'IMark.Long.Train.projected_interior',
        'IMark.Long.Train.triple_interior',
        'IMark.Long.Train.pointwise_iff_triple_interior',
        'IMark.Long.Train.triple_infinite_iff_interior',
        'IMark.Long.Train.coloured_triples',
        'IMark.GrowthScale.ND.expanded',
        'IMark.GrowthScale.Interior.near',
        'IMark.GrowthScale.Interior.rational',
        'IMark.GrowthScale.Visits.stop',
        'IMark.GrowthScale.Interior.stop',
        'IMark.GrowthScale.Interior.piece',
        'IMark.Long.Train.Bands.Scale.separation',
        'IMark.Long.Train.Bands.Locates.in_cell',
        'IMark.Long.Train.Bands.cluster_in_cell',
        'IMark.Long.Train.Bands.Locates.cover',
        'IMark.Long.Train.Bands.disjoint',
        'IMark.Long.Train.Bands.Locates.count',
        'IMark.Long.Train.Bands.Locates.density',
        'IMark.Long.Train.Bands.cover',
        'IMark.Long.Train.Bands.count',
        'IMark.Long.Train.Bands.density'
    )
    Thirty = @(
        'IMark.Long.Train.six_short14',
        'IMark.Long.Train.six_short_or_third',
        'IMark.Long.Train.six_or_third',
        'IMark.Long.Train.six_of_multiple',
        'IMark.Long.Train.six_projection',
        'IMark.Long.Train.six_of_triple',
        'IMark.Long.Train.locates_six',
        'IMark.Long.Train.thirty_interior',
        'IMark.Long.Train.step_interior',
        'IMark.Long.Train.pointwise_iff_step',
        'IMark.Long.Train.pointwise_iff_step_interior',
        'IMark.Long.Train.pointwise_iff_thirty',
        'IMark.Long.Train.count_thirty'
    )
    Repetition = @(
        'IMark.Long.PeriodCopy.five',
        'IMark.Long.PeriodCopy.rigid',
        'IMark.Long.PeriodCopy.bound',
        'IMark.Long.PeriodCopy.defects',
        'IMark.Long.PeriodCopy.defects_of_bound',
        'IMark.Long.Twin23.central',
        'IMark.Long.Twin23.opposite_pattern',
        'IMark.Long.Twin23.parity',
        'IMark.Long.Twin23.odd_defects',
        'IMark.Long.Twin23.state_parity',
        'IMark.Long.Twin23.parity_quotient',
        'IMark.Long.Twin23.separate_suffix',
        'IMark.Long.ProtectedGrid.diamond',
        'IMark.Long.ProtectedGrid.Marked.bound',
        'IMark.Long.ProtectedGrid.Deep.no_bound',
        'IMark.Long.LaneGrid.opposite',
        'IMark.Long.LaneGrid.extra',
        'IMark.Long.LaneGrid.protect',
        'IMark.Long.LaneGrid.Eight.bound',
        'IMark.Long.LaneGrid.no_bound'
    )
    Squares = @(
        'IMark.Long.GrowthWeight.word_of_weight',
        'IMark.Long.GrowthWeight.many_of_weight',
        'IMark.Long.GrowthWeight.weight_lt_of_machine',
        'IMark.Long.GrowthWeight.not_automatic',
        'IMark.Long.GrowthWeight.unbounded_consequences',
        'IMark.Long.GrowthBox.weight_of_box',
        'IMark.Long.GrowthBox.box_of_weight',
        'IMark.Long.GrowthBox.deep_iff',
        'IMark.Long.GrowthBox.deep_iff_exact',
        'IMark.Long.GrowthBox.consequences',
        'IMark.Long.GrowthSquare.Perfect.box',
        'IMark.Long.GrowthSquare.squares_iff',
        'IMark.Long.GrowthSquare.squares_iff_box',
        'IMark.Long.GrowthSquare.near_iff',
        'IMark.Long.GrowthSquare.uniform_gap',
        'IMark.Long.GrowthSquare.machine_gap',
        'IMark.Long.GrowthSquare.near_consequences',
        'IMark.Long.GrowthSquare.ordinary_square',
        'IMark.Long.GrowthSquare.either_iff',
        'IMark.Long.GrowthSquare.hit_iff',
        'IMark.Long.GrowthSquare.ordinary_iff'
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
