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
    [ValidateSet('Core','Stars','Outcomes','Pointwise','Families','Intervals','Counts','Paths','Earlier','Progressions','ProbeTests','Timing','OneBit','Census','Probes','Ladders','Rough','Sample30','Accuracy','Floor','Tiles','Sixty','Orbit','Distribution','Colours','Residues','Copies','ProjectionBounds','Strips','Deadlines','Triples','Thirty','Repetition','Squares','Extremes','Parity','Errors','Projections','Complexity','All')]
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
    Accuracy = @(
        'IMark.Long.SplitCount.verified14',
        'IMark.Long.SplitCount.verified23',
        'IMark.Long.SplitCount.Verified.local_test',
        'IMark.Long.SplitCount.Verified.prefix_test',
        'IMark.Long.SplitCount.local14',
        'IMark.Long.SplitCount.local23',
        'IMark.Long.SplitCount.majority14',
        'IMark.Long.SplitCount.majority23',
        'IMark.Long.SplitCount.bound_prefix',
        'IMark.Long.SplitCount.of_prefix',
        'IMark.Long.SplitCount.uniform_iff_prefix',
        'IMark.Long.SplitCount.window_of_bound',
        'IMark.Long.SplitCount.of_window',
        'IMark.Long.SplitCount.uniform_iff_window',
        'IMark.Long.SplitCount.AdaptiveHalf.pass',
        'IMark.Long.SplitCount.winning_margin',
        'IMark.Long.SplitCount.Adaptive.settles',
        'IMark.Long.SplitCount.Adaptive.bound',
        'IMark.Long.SplitCount.adaptive_of_bound',
        'IMark.Long.SplitCount.pointwise_iff_adaptive',
        'IMark.Long.SplitCount.pointwise_iff_adaptive_half',
        'IMark.Long.SplitCount.uniform_iff_adaptive',
        'IMark.Long.SplitCount.uniform_iff_adaptive_half',
        'IMark.Long.SplitCount.unbounded_iff_all_prefixes',
        'IMark.Long.SplitCount.failure_iff_all_prefixes',
        'IMark.Long.SplitCount.AdaptiveHalf.reach',
        'IMark.Long.SplitCount.AdaptiveHalf.bound'
    )
    Floor = @(
        'IMark.Long.Floor.upper',
        'IMark.Long.Floor.Profile.lower',
        'IMark.Long.Floor.Monitor.separation_of_check',
        'IMark.Long.Floor.Separation.witness',
        'IMark.Long.Floor.Separation.aligned',
        'IMark.Long.Floor.Separation.strict',
        'IMark.Long.Floor.Separation.sharp_iff',
        'IMark.Long.Floor.Separation.no_uniform',
        'IMark.Long.Floor.Monitor.sends_of_check',
        'IMark.Long.Floor.guess_upper',
        'IMark.Long.Floor.Monitor.guess_witness',
        'IMark.Long.Floor.Monitor.guess_lower',
        'IMark.Long.Floor.Monitor.guess_strict',
        'IMark.Long.Floor14.Local.impossible',
        'IMark.Long.Floor14.profile',
        'IMark.Long.Floor14.step',
        'IMark.Long.Floor14.lower',
        'IMark.Long.Floor14.separation',
        'IMark.Long.Floor14.strict',
        'IMark.Long.Floor14.sharp_iff',
        'IMark.Long.Floor14.no_uniform',
        'IMark.Long.Floor14.guess_bounds',
        'IMark.Long.Floor14.guess_strict',
        'IMark.Long.Floor23.Local.impossible',
        'IMark.Long.Floor23.profile',
        'IMark.Long.Floor23.step',
        'IMark.Long.Floor23.lower',
        'IMark.Long.Floor23.separation',
        'IMark.Long.Floor23.strict',
        'IMark.Long.Floor23.sharp_iff',
        'IMark.Long.Floor23.no_uniform',
        'IMark.Long.Floor23.guess_bounds',
        'IMark.Long.Floor23.guess_strict'
    )
    Tiles = @(
        'IMark.Long.Tiles.Piece.nine',
        'IMark.Long.Tiles.Piece.center',
        'IMark.Long.Tiles.number',
        'IMark.Long.Tiles.sharp_of_long',
        'IMark.Long.Tiles.long_of_sharp',
        'IMark.Long.Tiles14.rule',
        'IMark.Long.Tiles14.sharp_iff',
        'IMark.Long.Tiles14.no_uniform',
        'IMark.Long.Tiles23.rule',
        'IMark.Long.Tiles23.sharp_iff',
        'IMark.Long.Tiles23.no_uniform'
    )
    Sixty = @(
        'IMark.Long.Train.TwelveNear.scaled',
        'IMark.Long.Train.twelve_of_six',
        'IMark.Long.Train.sixty_of_thirty',
        'IMark.Long.Train.sixty_interior',
        'IMark.Long.Train.step60_interior',
        'IMark.Long.Train.pointwise_iff_step60',
        'IMark.Long.Train.pointwise_iff_step60_interior',
        'IMark.Long.Train.pointwise_iff_sixty',
        'IMark.Long.Train.sixty_projection',
        'IMark.Long.Train.thirty_sixty_count',
        'IMark.Long.Train.count_sixty',
        'IMark.Long.Train.density_sixty',
        'IMark.Long.Train.count_step60'
    )
    Orbit = @(
        'IMark.Long.Aligned.minimum',
        'IMark.Long.Aligned.third_only',
        'IMark.Long.Aligned.tie_iff',
        'IMark.Long.Aligned.equal_cost',
        'IMark.Long.Aligned.size',
        'IMark.Long.Aligned.corridor',
        'IMark.Long.Aligned.cover',
        'IMark.Long.Aligned.centre_power',
        'IMark.Long.Aligned.extreme',
        'IMark.Long.Aligned.box_iff',
        'IMark.Long.Aligned.box_multiple',
        'IMark.Long.Aligned.balanced',
        'IMark.Long.Aligned.peak_or_hit',
        'IMark.Long.Aligned.orbit_peaks',
        'IMark.Long.Aligned.orbit_of_rate',
        'IMark.Long.Aligned.Subroot.orbit',
        'IMark.Long.Aligned.Subroot.multiples',
        'IMark.Long.Aligned.paper_weight',
        'IMark.Long.Aligned.subroot_of_paper',
        'IMark.Long.Aligned.pointwise_of_samples',
        'IMark.Long.Aligned.pointwise_of_orbit_rate',
        'IMark.Long.Aligned.Subroot.pointwise',
        'IMark.Long.Sparse.ray_quotients23',
        'IMark.Long.Sparse.triple_center_zero23',
        'IMark.Long.Sparse.ray_weight23',
        'IMark.Long.Sparse.triple_weight23',
        'IMark.Long.Sparse.ray_center_delay23',
        'IMark.Long.Sparse.triple_center_delay23'
    )
    Distribution = @(
        'IMark.Long.GrowthFrequency.aligned',
        'IMark.Long.GrowthFrequency.discrepancy',
        'IMark.Long.GrowthFrequency.Quadratic.frequencies',
        'IMark.Long.GrowthFrequency.frequencies',
        'IMark.Long.GrowthFrequency.pointwise_of_wrong_frequency',
        'IMark.Long.GrowthFrequency.extremes',
        'IMark.Long.GrowthFrequency.combined',
        'IMark.Long.GrowthPairs.budget',
        'IMark.Long.GrowthPairs.Budget.interval',
        'IMark.Long.GrowthHigh.count_high',
        'IMark.Long.GrowthHigh.exceptional_centres',
        'IMark.Long.GrowthCost.error_cost',
        'IMark.Long.GrowthCost.charged',
        'IMark.Long.GrowthEnds.terminal_bound',
        'IMark.Long.GrowthParity.identity',
        'IMark.Long.GrowthParity.quadratic',
        'IMark.Long.GrowthParity.interval'
    )
    Colours = @(
        'IMark.Long.GrowthColour.four',
        'IMark.Long.GrowthColour.Low.perfect',
        'IMark.Long.GrowthColour.unbounded_of_low',
        'IMark.Long.GrowthColour.low_of_sparse',
        'IMark.Long.GrowthColour.sparse_consequences',
        'IMark.Long.GrowthColour.dense_of_uniform',
        'IMark.Long.GrowthColour.dense_of_automatic',
        'IMark.Long.GrowthColour.uniform_requires_high',
        'IMark.Long.GrowthColour.numeric_square',
        'IMark.Long.GrowthColour.numeric_iff',
        'IMark.Long.GrowthColour.low_square',
        'IMark.Long.GrowthColour.low_iff',
        'IMark.Long.GrowthColour.low_iff_all_radii',
        'IMark.Long.GrowthColour.low_iff_shifted'
    )
    Residues = @(
        'IMark.Long.FourLane.Square.bound',
        'IMark.Long.FourLane.no_bound',
        'IMark.Long.FlankGap.witness',
        'IMark.Long.FlankGap.quiet23',
        'IMark.Long.FlankGap.quiet14',
        'IMark.Long.FlankGap.pair23',
        'IMark.Long.FlankGap.pair14',
        'IMark.Long.FlankGap.outside_two',
        'IMark.Long.FlankGap.parents23',
        'IMark.Long.FlankGap.Three.bound',
        'IMark.Long.FlankGap.no_bound',
        'IMark.Long.TwinSix.local_rule',
        'IMark.Long.TwinSix.track',
        'IMark.Long.TwinSix.read_mod_six',
        'IMark.Long.TwinSix.defects',
        'IMark.Long.TwinSix.state_residue',
        'IMark.Long.TwinSix.residue_quotient',
        'IMark.Long.TwinSix.separate_suffix'
    )
    Copies = @(
        'IMark.Long.Neighbours23.Patch.nor',
        'IMark.Long.Neighbours23.Patch.diagonal',
        'IMark.Long.Neighbours23.Patch.spacing',
        'IMark.Long.Neighbours23.Patch.diagonal_copy',
        'IMark.Long.Neighbours23.Patch.opening',
        'IMark.Long.Neighbours23.Deep.occurrence',
        'IMark.Long.Neighbours23.Deep.opening',
        'IMark.Long.Neighbours23.Deep.copies',
        'IMark.Long.Neighbours23.deep_iff_copies',
        'IMark.Long.Neighbours23.Deep.multiples',
        'IMark.Long.Neighbours23.Deep.pointwise',
        'IMark.Long.Neighbours23.Deep.sampling',
        'IMark.Long.Neighbours23.Deep.two_windows',
        'IMark.Long.Neighbours23.Deep.sampled_aperiodic',
        'IMark.Long.Neighbours23.left_half',
        'IMark.Long.Neighbours23.Rectangle.strip',
        'IMark.Long.TwoWindows.forks',
        'IMark.Long.TwoWindows.Twins.diverse',
        'IMark.Long.Train.Aligned.aligned_five',
        'IMark.Long.Train.Aligned.five_cover',
        'IMark.Long.Train.Aligned.coloured_five',
        'IMark.Long.Train.Aligned.separated_fives',
        'IMark.Long.Train.Aligned.five_count'
    )
    ProjectionBounds = @(
        'IMark.Long.HalfTiles.Plan.Covered.lower',
        'IMark.Long.HalfTiles.Plan.local_lower',
        'IMark.Long.HalfTiles.project',
        'IMark.Long.HalfTiles.coupled',
        'IMark.Long.HalfTiles.Coupled.sharp',
        'IMark.Long.HalfTiles14.valid',
        'IMark.Long.HalfTiles14.Local.impossible',
        'IMark.Long.HalfTiles14.sharp_iff',
        'IMark.Long.HalfTiles23.valid',
        'IMark.Long.HalfTiles23.Local.impossible',
        'IMark.Long.HalfTiles23.sharp_iff',
        'IMark.Long.Sparse.Frequent.bound',
        'IMark.Long.Sparse.Frequent.iff_uniform',
        'IMark.Long.Sparse.Frequent.iff_pointwise',
        'IMark.Long.Sparse.frequent_losing',
        'IMark.Long.Sparse.double_losing',
        'IMark.Long.Sparse.frequent_double',
        'IMark.Long.Sparse.frequent_weight',
        'IMark.Long.Sparse.bound_of_weight',
        'IMark.Long.Sparse.bound_iff_weight',
        'IMark.Long.Sparse.pointwise_iff_weight',
        'IMark.Long.Sparse.bound_iff_weight_function'
    )
    Strips = @(
        'IMark.Long.FlankHalf.quiet14',
        'IMark.Long.FlankHalf.pair14',
        'IMark.Long.FlankHalf.outside_two',
        'IMark.Long.FlankHalf.parents14',
        'IMark.Long.FlankCounts.pair23',
        'IMark.Long.FlankCounts.pair',
        'IMark.Long.FlankCounts.outside_two',
        'IMark.Long.FlankCounts.blocks',
        'IMark.Long.FlankCounts.pair_count',
        'IMark.Long.FlankCounts.outside_count',
        'IMark.Long.FlankTriple.pair',
        'IMark.Long.FlankTriple.direction',
        'IMark.Long.FlankTriple.Three.bound',
        'IMark.Long.FlankTriple.no_bound',
        'IMark.Long.Neighbours23.left_left',
        'IMark.Long.Neighbours23.Striped.down',
        'IMark.Long.Neighbours23.Deep.blocked',
        'IMark.Long.Neighbours23.blocked_iff',
        'IMark.Long.Neighbours23.Striped.horizontal',
        'IMark.Long.Neighbours23.Striped.twins',
        'IMark.Long.OddMass.Check.valid',
        'IMark.Long.OddMass.all_valid',
        'IMark.Long.OddMass.step',
        'IMark.Long.OddMass.contract',
        'IMark.Long.OddMass.Tower.estimate',
        'IMark.Long.OddMass.even_previous',
        'IMark.Long.OddMass.coverage',
        'IMark.Long.OddMass.Witness.bound',
        'IMark.Long.OddMass.Witness.exponential',
        'IMark.Long.OddMass.witness_of_right',
        'IMark.Long.OddMass.no_bound'
    )
    OneBit = @(
        'IMark.Long.OneBit.predict_zero',
        'IMark.Long.OneBit.predict_one',
        'IMark.Long.OneBit.read_two',
        'IMark.Long.OneBit.Pass.transmit',
        'IMark.Long.OneBit.Witness.valid',
        'IMark.Long.OneBit.impossible',
        'IMark.Long.OneBit.local_test',
        'IMark.Long.OneBit.Flexible.correct',
        'IMark.Long.OneBit.Flexible.bound',
        'IMark.Long.OneBit.pass_of_bound',
        'IMark.Long.OneBit.uniform_iff_flexible',
        'IMark.Long.OneBit.All.bound',
        'IMark.Long.OneBit.uniform_iff',
        'IMark.Long.OneBit.uniform_iff_guess',
        'IMark.Long.OneBit.uniform_iff_constants',
        'IMark.Long.OneBit.uniform_iff_adjacent',
        'IMark.Long.OneBit.Split.miss',
        'IMark.Long.OneBit.Miss.count',
        'IMark.Long.OneBit.count_of_blocks',
        'IMark.Long.OneBit.Split.count',
        'IMark.Long.OneBit.unbounded_blocks',
        'IMark.Long.OneBit.unbounded_iff_density',
        'IMark.Long.OneBit.pointwise_iff_success',
        'IMark.Long.OneBit.failure_iff_miss',
        'IMark.Long.OneBit.Refutes.lower',
        'IMark.Long.OneBit.split14',
        'IMark.Long.OneBit.split23',
        'IMark.Long.OneBit.triple_split23',
        'IMark.Long.OneBit.refutes14',
        'IMark.Long.OneBit.refutes23',
        'IMark.Long.OneBit.triple_refutes23',
        'IMark.Long.OneBit.million14',
        'IMark.Long.OneBit.million23',
        'IMark.Long.OneBit.triple_million23'
    )
    Census = @(
        'IMark.Long.AdjacentCounts.frequent',
        'IMark.Long.AdjacentCounts.pointwise_iff',
        'IMark.Long.AdjacentCounts.pointwise_iff_prefix',
        'IMark.Long.AdjacentCounts.failure_iff',
        'IMark.Long.AdjacentCounts.pointwise_of_sharp',
        'IMark.Long.AdjacentCounts.sharp_consequences',
        'IMark.Long.CountSync.equal_of_sync',
        'IMark.Long.CountSync.sync_of_equal',
        'IMark.Long.CountSync.sync_iff_equal',
        'IMark.Long.CountSync.zero_iff',
        'IMark.Long.CountSync.census_of_bound',
        'IMark.Long.CountSync.sync_of_census',
        'IMark.Long.CountSync.bound_of_census',
        'IMark.Long.CountSync.uniform_iff_census',
        'IMark.Long.CountSync.uniform_iff_equal_lengths',
        'IMark.Long.CountSync.sync_of_parity',
        'IMark.Long.CountSync.sync_iff_parity',
        'IMark.Long.CountSync.zero_iff_parity',
        'IMark.Long.CountSync.sync_of_parity_census',
        'IMark.Long.CountSync.uniform_iff_parity',
        'IMark.Driven.Rules.OutcomeSync.parity',
        'IMark.Driven.Rules.outcomeSync_iff_parity',
        'IMark.Driven.Rules.PaperBound.parity',
        'IMark.Driven.Rules.no_bound_of_parity_failures',
        'IMark.Driven.WindowCode.decode',
        'IMark.Driven.WindowCode.lengths',
        'IMark.Driven.Rules.PaperBound.code',
        'IMark.Driven.Rules.paperBound_iff_code',
        'IMark.Driven.Rules.paperBound_iff_mersenne',
        'IMark.Driven.Rules.modulus_bounds',
        'IMark.Driven.Rules.paperBound_iff_default_code',
        'IMark.Driven.Rules.paperBound_iff_code15'
    )
    Probes = @(
        'IMark.Driven.ProbeCover.exists_test',
        'IMark.Driven.ProbeCover.fits',
        'IMark.Driven.ProbeCover.enough',
        'IMark.Driven.ProbeCover.match_blocks',
        'IMark.Driven.Rules.QuotientCode.size',
        'IMark.Driven.Rules.QuotientCode.key_lt',
        'IMark.Driven.Rules.QuotientCode.determines',
        'IMark.Driven.Rules.QuotientCode.dictionary_spec',
        'IMark.Driven.Rules.QuotientCode.quasipolynomial',
        'IMark.Driven.Rules.QuotientCode.small',
        'IMark.Driven.Rules.QuotientCode.entropy_bound',
        'IMark.Driven.Rules.QuotientCode.zero_entropy',
        'IMark.Driven.Rules.exists_plan',
        'IMark.Driven.Rules.seeded_legal',
        'IMark.Driven.Rules.seeded_frame',
        'IMark.Driven.Rules.Plan.capture',
        'IMark.Driven.Rules.Plan.target_lt',
        'IMark.Driven.Rules.PaperBound.bitTest',
        'IMark.Driven.Rules.PaperBound.trueBitTest',
        'IMark.Driven.Rules.Plan.of_bitTest',
        'IMark.Driven.Rules.Plan.of_trueBitTest',
        'IMark.Driven.Rules.Plan.iff_bitTest',
        'IMark.Driven.Rules.Plan.iff_trueBitTest',
        'IMark.Driven.Rules.periodic_bit_criterion',
        'IMark.Driven.Rules.Plan.seed_period',
        'IMark.Driven.Rules.PaperBound.codeTest',
        'IMark.Driven.Rules.Plan.of_codeTest',
        'IMark.Driven.Rules.Plan.iff_codeTest',
        'IMark.Driven.Rules.periodic_code_criterion',
        'IMark.Driven.Rules.ProbeDecoder.candidate_lt',
        'IMark.Driven.Rules.ProbeDecoder.covers',
        'IMark.Driven.Rules.generateTable_ok',
        'IMark.Driven.Rules.uniform_iff_generated',
        'IMark.Driven.Rules.uniform_iff_generated_true',
        'IMark.Driven.Rules.uniform_iff_generated_code',
        'IMark.Driven.ProbeCover.search_ok',
        'IMark.Driven.ProbeCover.schedule_ok',
        'IMark.Driven.Rules.QuotientFrontier.size',
        'IMark.Driven.Rules.QuotientFrontier.mem',
        'IMark.Driven.Rules.QuotientFrontier.reconstruct',
        'IMark.Driven.Rules.QuotientFrontier.count_by_cover',
        'IMark.Driven.Rules.QuotientFrontier.count',
        'IMark.Driven.Rules.QuotientFrontier.growth',
        'IMark.Driven.Rules.QuotientFrontier.polynomial',
        'IMark.Driven.Rules.QuotientFrontier.polynomial_growth',
        'IMark.Driven.Rules.QuotientFrontier.no_bound_of_superpolynomial',
        'IMark.Driven.Rules.QuotientFrontier.polynomial_of_linear',
        'IMark.Driven.Rules.QuotientFrontier.Geometric.linear',
        'IMark.Driven.Rules.QuotientFrontier.geometric_polynomial'
    )
    Ladders = @(
        'IMark.Long.GrowthLadder.Rule.fill',
        'IMark.Long.GrowthLadder.Rule.weight',
        'IMark.Long.GrowthLadder.Rule.lower',
        'IMark.Long.GrowthLadder.Rule.unbounded',
        'IMark.Long.GrowthLadder23.interpolate',
        'IMark.Long.GrowthLadder23.quiet_iff',
        'IMark.Long.GrowthLadder23.left_iff',
        'IMark.Long.GrowthLadder23.right_iff',
        'IMark.Long.GrowthLadder23.lower',
        'IMark.Long.GrowthLadder23.consequences',
        'IMark.Long.GrowthLadder23.Left.sixth',
        'IMark.Long.GrowthLadder23.twelve',
        'IMark.Long.GrowthLadder23.Link.double',
        'IMark.Long.GrowthLadder23.Path.extend',
        'IMark.Long.GrowthLadder23.Path.double',
        'IMark.Long.GrowthLadder23.Path.column',
        'IMark.Long.GrowthLadder23.Path.extract',
        'IMark.Long.GrowthLadder23.Path.lower',
        'IMark.Long.GrowthLadder23.paths_iff'
    )
    Rough = @(
        'IMark.Long.GrowthRough.dense_iff_frequent',
        'IMark.Long.GrowthRough.frequent_iff_rough',
        'IMark.Long.GrowthRough.frequent_iff_high',
        'IMark.Long.GrowthRough.frequent_iff_first',
        'IMark.Long.GrowthRough.dense_iff_gap',
        'IMark.Long.GrowthRough.approaches_iff',
        'IMark.Long.GrowthRough.consequences',
        'IMark.Long.GrowthRough.failure_iff_rare',
        'IMark.Long.GrowthRough.failure_iff_cheap',
        'IMark.Long.GrowthRough.pointwise_iff_growth',
        'IMark.Long.GrowthRough.dense_rough_of_uniform',
        'IMark.Long.GrowthRough.dense_rough_of_automatic',
        'IMark.Long.GrowthRough.deficit_comparison',
        'IMark.Long.GrowthRough.rough_comparison'
    )
    Sample30 = @(
        'IMark.Long.Sample30.left_sparse',
        'IMark.Long.Sample30.forced',
        'IMark.Long.Sample30.both',
        'IMark.Long.Sample30.next',
        'IMark.Long.Sample30.pointwise_iff',
        'IMark.Long.Sample30.pointwise_iff_bounded',
        'IMark.Long.Sample30.pointwise_iff_17',
        'IMark.Long.Sample30.pointwise_iff_23'
    )
    Timing = @(
        'IMark.Long.OneBit.reference',
        'IMark.Long.OneBit.factor',
        'IMark.Long.OneBit.Batch.valid.read',
        'IMark.Long.OneBit.Batch.Box.Valid.atTime',
        'IMark.Long.OneBit.Batch.Box.Valid.early',
        'IMark.Long.OneBit.Batch.accepts_iff',
        'IMark.Long.OneBit.Batch.first',
        'IMark.Long.OneBit.Batch.First.sharp',
        'IMark.Long.OneBit.Batch.Record.sound',
        'IMark.Long.OneBit.Batch.Record.times',
        'IMark.Long.OneBit.Batch.record14',
        'IMark.Long.OneBit.Batch.record23',
        'IMark.Long.OneBit.Batch.recordTriple',
        'IMark.Long.OneBit.Batch.times14',
        'IMark.Long.OneBit.Batch.times23',
        'IMark.Long.OneBit.Batch.timesTriple'
    )
    Progressions = @(
        'IMark.Long.Sample30.density',
        'IMark.Long.Sample30.density17',
        'IMark.Long.Sample30.density23',
        'IMark.Long.Sample30.no_uniform_of_thin',
        'IMark.Long.Column14.good',
        'IMark.Long.Column14.checked',
        'IMark.Long.Column14.at_center',
        'IMark.Long.Column14.forced',
        'IMark.Long.Column14.scale_limits',
        'IMark.Long.Column14.next',
        'IMark.Long.Column14.pointwise_iff',
        'IMark.Long.Column14.pointwise_iff_bounded',
        'IMark.Long.Column14.pointwise_iff_16',
        'IMark.Long.Column14.pointwise_iff_ten_one',
        'IMark.Long.Column14.density',
        'IMark.Long.Column14.no_uniform_of_thin',
        'IMark.Long.AffineSample.Scheme.at_group',
        'IMark.Long.AffineSample.Scheme.at_center'
    )
    ProbeTests = @(
        'IMark.Driven.Rules.ProbeWindows.settled_iff',
        'IMark.Driven.Rules.ProbeWindows.Settled.before',
        'IMark.Driven.Rules.ProbeWindows.Settled.bit',
        'IMark.Driven.Rules.ProbeWindows.pass_of_end',
        'IMark.Driven.Rules.ProbeWindows.settled_of_pass',
        'IMark.Driven.Rules.ProbeWindows.pointwise_iff_windows',
        'IMark.Driven.Rules.ProbeWindows.pointwise_iff_late',
        'IMark.Driven.Rules.ProbeWindows.pointwise_iff_eventual',
        'IMark.Driven.Rules.ProbeWindows.bound_of_frequent',
        'IMark.Driven.Rules.ProbeWindows.uniform_iff_frequent',
        'IMark.Driven.Rules.ProbeWindows.no_uniform_iff_rectangles',
        'IMark.Driven.Rules.ProbeWindows.generated_pointwise'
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
