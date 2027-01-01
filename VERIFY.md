# Reproducing the Lean checks

Use Lean **4.37.1**, the version in [lean-toolchain](lean-toolchain). Lake and the standard library come with Lean. There is no Mathlib dependency. The repository includes every finite proof certificate required by the build.

## Fresh checkout

With [elan](https://lean-lang.org/install/) installed, run the following in PowerShell 7. The second command enters the new directory. All subsequent commands assume the repository root.

```powershell
git clone https://github.com/Four-way-Xeon/imark-convergence-lean.git
Set-Location -LiteralPath '.\imark-convergence-lean'
.\Check.ps1 -Replay -Test -Div235
```

[Check.ps1](Check.ps1) builds the project, checks the headline theorems and runs the requested optional checks. It respects an existing `LEAN_NUM_THREADS` setting. Otherwise it uses three Lean worker threads for this run and restores the environment on exit. A first build can take a while, especially the finite searches, sparse examples and resolution certificates. Keep the `.lake` directory to reuse the results. If RAM is scarce, use `-Threads 1`.

Equivalently, run the steps separately. The setting below lasts only in the current PowerShell session.

```powershell
$env:LEAN_NUM_THREADS = '3'
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker IMark --verbose
lake env lean --run Tests.lean
lake env lean --run Demo.lean 235 1000000000000000000
```

* `lake build` elaborates and checks the proofs imported by [IMark.lean](IMark.lean), including [Stars](IMark/Stars.lean), [Extremes](IMark/Extremes.lean) and [Research](IMark/Research.lean).
* [Audit.lean](Audit.lean) checks transitive axiom dependencies of the named results. It fails on anything outside `propext`, `Classical.choice` and `Quot.sound`. This includes a dependency on `sorryAx`.
* `leanchecker` replays declarations with Lean's kernel. This step is separate from the axiom audit.
* [Tests](Tests.lean) and the [demo](Demo.lean) exercise executable algorithms from the earlier results. They are optional. The example with divisors 2, 3 and 5 concerns subtraction by one.

## What the finite computations establish

Read [LongGame](IMark/LongGame.lean) first. In the convergence definition the two subtraction followers use guessed values, division followers use true values, and the initial history has length `v`. `PaperBound.tail` justifies the inclusive lower endpoint `a+c`. [Stars](IMark/Stars.lean) collects conclusions on both starred rows. In particular, the two `lower` theorems require a purported uniform bound as a hypothesis. The [earlier definition](IMark/Game.lean), [one-step seed convention](IMark/Classification.lean), [pair rules](IMark/PairFormula.lean) and [legal pairs](IMark/PairSync.lean) cover the other rows of the table.

* [Generate](IMark/Generate.lean) and [SparseGenerate](IMark/Research/SparseGenerate.lean) produce witness data. Theorems establish the relation between a successful computation and the game, including the treatment of large offsets in the [sparse checker](IMark/Research/Sparse.lean). Closed checks use kernel reduction.
* For local impossibility claims a Boolean satisfiability solver helped find refutations. [Transfer14Check](IMark/Research/Transfer14Check.lean) proves soundness of the resolution steps. Files ending in `Book.lean` contain certificates. Separate Lean proofs map possible game histories into the input clauses. No external solver, downloaded data or trusted solver answer is needed to verify the results.
* The finite tests imply the stated infinite theorems through induction, transfer or other mathematical arguments in Lean. A finite search alone gives no answer about the existence of the two uniform bounds.

## Optional independent calculations

The default build needs neither Node.js nor an external solver. With Node.js 22 or later the following commands, run from the repository root, exercise the separate [outcome replay](scripts/replay-rays.mjs), [numerical replay](scripts/replay-full.mjs) and [certificate generator](scripts/reproduce-confinement.mjs).

```powershell
node .\scripts\replay-rays.mjs
node .\scripts\replay-full.mjs
node .\scripts\replay-six.mjs
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-confinement.mjs $solver
```

The first recomputes the three examples in [RAYS](RAYS.md) using integer heap indices, with a separate minimization of the outcome histories. It does not compute the last numerical discrepancies. The second regenerates and compares fourteen refutations in [PhaseConfinementData](IMark/Research/PhaseConfinementData.lean). It uses CaDiCaL from the Windows Lean 4.37.1 distribution. Different solver versions may produce different proofs. The formal check only needs the committed data.

The [steps 3 and 15 replay](scripts/replay-six.mjs) enumerates legal initial histories in each residue class separately, computes both minimum delays for every start from 0 through 7684, and tests the equality condition, sample formula and interval endpoints on five further scales. [SixWavesSharp](IMark/Research/SixWavesSharp.lean) handles every start, including all subsequent scales. The script is an independent check of finite instances.

The following scripts independently check the short counts, the two new parity tests, the reverse decoder and the examples with all five residues. The first two use the solver bundled with Lean. The rounds replay reads no certificates and uses about 188 MiB for its longest prefix.

```powershell
lake env node .\scripts\reproduce-criterion.mjs
lake env node .\scripts\reproduce-reverse23.mjs
node .\scripts\reproduce-ray-data.mjs
node .\scripts\replay-rounds.mjs
```

The [interval note](LOCAL.md) distinguishes theorems for the actual games from the [separate variant](EDITED.md) in which a finite part of the self-recursive sequence can be changed.

### Additional certificate checks

Run the following from the repository root with Node.js 22 or later and the Windows Lean 4.37.1 distribution. Each script reruns CaDiCaL and compares the generated Lean source with its committed copy, allowing for line endings and trailing whitespace. It leaves the working tree unchanged. Append `--stdout` after `$solver` to inspect the generated text.

```powershell
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-residue-hits.mjs $solver
node .\scripts\reproduce-predecessors.mjs $solver
node .\scripts\reproduce-amplification.mjs $solver
node .\scripts\reproduce-paired.mjs $solver
node .\scripts\reproduce-period.mjs $solver
node .\scripts\reproduce-twin.mjs $solver
```

| Calculation | Checked source |
|---|---|
| Four residue-class covers | [ResidueHitData](IMark/Research/ResidueHitData.lean) |
| Two bounded predecessor searches | [PredecessorData](IMark/Research/PredecessorData.lean) |
| Two interval amplification certificates | [AmplificationData](IMark/Research/AmplificationData.lean) |
| Five aligned profiles for subtractions 2 and 3 | [PairedBook23](IMark/Research/PairedBook23.lean) |
| Thirty residue cases for copied intervals | [PeriodCopyData](IMark/Research/PeriodCopyData.lean) |
| Opposite-parity copies for subtractions 2 and 3 | [Twin23Book](IMark/Research/Twin23Book.lean) |

The first three checks and the periodic copies use [reverse unit propagation](IMark/Research/UnitProof.lean). The two remaining checks use [resolution](IMark/Research/Transfer14Check.lean). Different solver versions can produce different certificates. The Lean build checks the committed certificates and their interpretation in the game independently of these scripts.

A separate [reconstruction](scripts/reproduce-lane.mjs) of the [eight-row certificate data](IMark/Research/LaneData.lean) does not require the solver. Run `node .\scripts\reproduce-lane.mjs` in the same directory.

The following independent reconstructions cover the [comparison counts](IMark/Research/SplitCount.lean), [modulo-six copies](IMark/Research/TwinSix.lean), [four rows](IMark/Research/FourLane.lean), [missing residues](IMark/Research/FlankGap.lean), [half row](IMark/Research/FlankHalf.lean), [neighbour transitions](IMark/Research/Neighbours23LLR.lean) and [weighted ternary test](IMark/Research/OddMass.lean). The first two scripts run without a solver. Each command checks the committed file by default.

```powershell
node .\scripts\reproduce-four.mjs
node .\scripts\reproduce-flanks.mjs
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
foreach ($row in 14,23) {
    node .\scripts\reproduce-split-count.mjs $solver $row
    node .\scripts\reproduce-twin-six.mjs $solver $row
}
node .\scripts\reproduce-flank-half.mjs $solver
node .\scripts\reproduce-neighbours.mjs $solver
node .\scripts\reproduce-odd.mjs $solver
```

The [long replay](scripts/replay-rays.mjs) additionally checks the nine exact first-pass times on sixty starts. It evaluates simultaneous starts in parallel and independently classifies each restart by a short trajectory before checking the end of the interval. The two printed arrays `least` and `firstPass` use the order truth, all ones, next start. See the [one-bit guide](ONEBIT.md).

The next commands check the [two shifted windows](IMark/Research/OneBitSound.lean), [high numerical values](IMark/Research/GrowthRough.lean), and the single progressions in the [first](IMark/Research/Column14.lean) and [second](IMark/Research/Sample30.lean) games. With the arguments below they only compare to committed source.

```powershell
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-one-bit.mjs $solver 14
node .\scripts\reproduce-one-bit.mjs $solver 23
node .\scripts\reproduce-rough.mjs $solver
node .\scripts\reproduce-column14.mjs $solver
node .\scripts\reproduce-mirror17.mjs $solver
node .\scripts\reproduce-baseline17.mjs $solver
node .\scripts\reproduce-neighbours-left.mjs $solver
node .\scripts\reproduce-orbit23.mjs $solver
node .\scripts\reproduce-neighbours-right.mjs $solver
node .\scripts\reproduce-quad.mjs $solver 14
node .\scripts\reproduce-thirty-pattern.mjs $solver 14
node .\scripts\reproduce-thirty-pattern.mjs $solver 14 --two
node .\scripts\reproduce-quad.mjs $solver 23
node .\scripts\reproduce-thirty-pattern.mjs $solver 23
node .\scripts\reproduce-thirty-pattern.mjs $solver 23 --two
node .\scripts\reproduce-sample30.mjs $solver
```

### Period and multiplicative grid certificates

The [grid and period note](PULSES.md) gives one command per group. The following block rebuilds the ten groups with the solver on the Lean path, comparing the committed proof data without writing to the checkout.

```powershell
foreach ($group in @('scale-change', 'mirror17-anchor', 'smooth-drop', 'pulse', 'pulse-modular',
                     'pulse-left', 'pulse-triple', 'pulse-reset', 'pulse-odd', 'pulse-sparse')) {
  lake env node ".\scripts\reproduce-$group.mjs"
  if ($LASTEXITCODE -ne 0) { throw "Check failed for $group" }
}
```

The [finite slope programs](SLOPES.md) and [tail classification](CATALOG.md) use the standard Lean build. Their general conclusions do not require executing a search up to the mathematical bounds.

### Arithmetic progressions and joint tests

[Sampling and convergence](TRANSFER.md) explains the 19 resolution certificates plus the periodic and history examples. [The joint tests](CROSS.md) use two independent observation windows. The first two commands read the committed proof data directly. The next two reconstruct proof data with CaDiCaL.

```powershell
node .\scripts\replay-transfer-all.mjs
node .\scripts\replay-transfer-clock.mjs
lake env node .\scripts\reproduce-cross.mjs
lake env node .\scripts\reproduce-pulse-difference.mjs
```

### Interval games and finite-state convergence tests

[All nonempty initial intervals of subtraction sizes](INTERVAL.md) have a classification for every single divisor. The proof includes the exact optimum for subtraction by one and explicit linear upper and lower estimates for the convergent nonuniform case. The [automatic-input theorem](RAY-POINTWISE.md) separately requires a correct automaton for the division inputs. The [weight theorem](RAY-WEIGHT.md) does not assume the two starred sequences have such automata.

```powershell
lake build IMark.Research.IntervalAll IMark.Research.RayOneClass IMark.Research.RayPointwiseExamples IMark.Research.RaySixClass IMark.Research.RayWeightCertificate
node .\scripts\replay-interval.mjs
node .\scripts\replay-ray-single.mjs
node .\scripts\replay-ray-digits.mjs
```

The first two scripts recompute games from heap zero. The third regenerates the [base-six automaton](RAY-DIGITS.md) with 28 nonempty-prefix states and one initial state. It checks 349 histories and 2,094 transitions. The new export groups are `Consecutive`, `SingleModThree`, `DrivenPointwise`, `SixDigits` and `AutomaticWeight`.

### Catalogue tests, counting estimates and local changes

The [linear tests](LINEAR.md) check all catalogues up to one prescribed label limit. A successful exclusion only rules out that finite range. [Later events](CENTRES.md), [progressions](NEIGHBOURS.md), [runs](RUNS.md), [growth orders](ORDERS.md), [weight rectangles](EDGES.md) and [shifted comparisons](SHIFT30.md) give the definitions and the scope of the other results.

```powershell
lake build IMark.Research.RaySampleExamples IMark.Research.PulseAfterGiant IMark.Research.PulseRuns
lake build IMark.Research.Neighbours23Limits IMark.Research.Neighbours23Intervals IMark.Research.Neighbours23Giant
lake build IMark.Research.EdgeRampCover IMark.Research.ThirtyStepShifts IMark.Research.PhasePowerOrder IMark.Research.RayWeightedStart
node .\scripts\check-label-limit.mjs --self-test
node .\scripts\check-label-limit.mjs 100000
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-ray-mark14.mjs $solver
node .\scripts\reproduce-pulse-after.mjs $solver
node .\scripts\reproduce-pulse-even.mjs $solver
node .\scripts\reproduce-pulse-runs.mjs $solver
node .\scripts\reproduce-edge14.mjs $solver
node .\scripts\reproduce-edge23.mjs $solver
```

The export groups are `ShortCatalogue`, `AfterCentre`, `PulseLengths`, `ExactOrders`, `Neighbours`, `LocalEdges` and `PeriodThirty`.

### Exact run lengths and inverse limits

[All 24 run examples](RUNS.md) include both neighbours. The large witnesses use sparse quotient windows. [The single-column bound](FORTY.md) uses eight further certificate files. The [inverse-limit criterion](INVERSE.md) requires joint realizability of each finite box by actual games. A formal solution of the abstract recurrence alone would not suffice.

```powershell
lake build IMark.Research.PulseRunSpectrum IMark.Research.PulseFortyPeriod
lake build IMark.Research.InverseOpening IMark.Research.InverseRank IMark.Research.FivePairs IMark.Research.ThirtyStepAny
lake build IMark.Research.RayWeightFactors IMark.Research.RayInterlace14Sharp IMark.Research.RayInterlace14Table
node .\scripts\replay-run-spectrum.mjs
node .\scripts\reproduce-pulse-forty.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
```

The export groups are `ExactRuns`, `ColumnsForty`, `Interlaced`, `QuadraticWeight`, `ShiftAlternative`, `Inverted` and `FivePositions`.

### Sharp deadlines and query complexity

The [local results](RUN-DEADLINES.md) use export groups `RunMerge` and `SevenQueries`. The first Node.js check enumerates all 98,770 triples directly. The other two rebuild the certificates with the bundled solver.

```powershell
lake build IMark.Research.PulseMergeFull IMark.Research.PulseSevenOptimal IMark.Research.PulseSevenJump
node .\scripts\replay-run-deadlines.mjs
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-pulse-seven.mjs $solver
node .\scripts\reproduce-pulse-merge.mjs $solver
```

### Parameter families, numerical states and simultaneous errors

Run the following commands at the repository root. See [the parameter count](PARAMETERS.md), [equal positive orders](ODD-ORDER.md), [two even steps](EVEN-ALIGNED.md), [the single divisor classification](RAY-FIFTH.md), [the score-four criterion](RAY-FOURS.md) and [the shared column](GRIDSEVEN.md) for the hypotheses. The counter in the first script checks the disjoint residue counts. The second regenerates the twelve block tables and checks examples. The third replays the local resolution proof.

```powershell
lake build IMark.Research.ParameterUnion IMark.Research.EvenAlignedTwo IMark.Research.EvenAlignedFour
lake build IMark.Research.OddOrderFive IMark.Research.OddOrderNineExact IMark.Research.RayFifthClass
lake build IMark.Research.RayLetterPair IMark.Research.RaySideSharp IMark.Research.RayPaidTest
lake build IMark.Research.SevenGridWitness IMark.Research.CommonThinSquare IMark.Research.CommonThinSample
node .\scripts\replay-parameter-union.mjs
node .\scripts\replay-ray-fifth.mjs
node .\scripts\replay-ray-fours.mjs
```

The export groups are `StepUnion`, `ThirdOrders`, `ThirdRatios`, `FifthGame`, `RayLetters`, `FourthValue`, `RayCosts`, `SixthHeap`, `CommonWins`, `GridSevens`, `SharedPrefixes`.

### Exact waits under automatic inputs

[WAIT.md](WAIT.md) explains the machine hypothesis, the two optimal slopes and their sharp integer constants. The uniform bound and the first failure are separate outputs. See [WAIT-SYNC.md](WAIT-SYNC.md) for executable `#eval` queries and [WAIT-SLOPE.md](WAIT-SLOPE.md) for an example where the early and late constants differ.

```powershell
lake build IMark.Research.WaitGame IMark.Research.WaitSyncExamples IMark.Research.WaitSlopeExample
lake env leanchecker IMark.Research.WaitGame --verbose
node .\scripts\replay-table-stars.mjs
```

The JavaScript check recomputes both starred rows over the paper program's one million starts. It checks every legal seed at the two unique maxima and independently tests 20,604 ordered interval products in bases 2, 3, 5 and 7. Add `--seeds` for the individual last-error seeds, or `--patterns` for the strings used in the OEIS comparison. Both flags work offline. These tests do not establish convergence.

### Complete staircases with one divisor

[STAIRS.md](STAIRS.md) derives the lookup rules and links to both sets of optimal affine bounds. The case $d=6$ has a single division rule. The two original starred rows have two division rules.

~~~powershell
lake build IMark.Research.FifthStairSpectrum
lake env leanchecker IMark.Research.FifthStairSpectrum --verbose
node .\scripts\replay-fifth-stairs.mjs
node .\scripts\replay-fifth-stairs.mjs 6 145
~~~

The first Node.js command checks 400,020 cases by direct game evaluation and a backward calculation over every legal window. The second queries the formula at a single starting heap. The terminal window in a finite check must agree exactly with the true window. An unresolved legal seed makes the program fail.

### Persistent paths, common counts and inverse arrays

[BRANCHES.md](BRANCHES.md) traces 392,606 nonmerging paths. [RAY-BIRTH.md](RAY-BIRTH.md) and [RAY-EXIT.md](RAY-EXIT.md) treat the other subtraction pair. [COMMONRAY.md](COMMONRAY.md) combines the estimates. The inverse-array results separate abstract recurrent solutions from limits reached by the true game. See [the five profiles](PALETTE-INVERSE.md), [the fifth offset](QUIET-INVERSE.md) and [the boundary criterion](INVERSE-TAIL.md).

~~~powershell
lake build IMark.Research.CommonRayBranch IMark.Research.InverseTail14Frame IMark.Research.InverseTailFrame
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
foreach ($name in @('branch23','branch-low','inverse-palette','inverse-tail','inverse-tail14')) {
  node ".\scripts\reproduce-$name.mjs" $solver
  if ($LASTEXITCODE -ne 0) { throw $name }
}
node .\scripts\replay-ray-birth.mjs
node .\scripts\replay-ray-exit.mjs
~~~

The first five scripts reconstruct saved resolution certificates. The final two check the affine clauses and sample counts directly. All seven are optional.

## Optional export checks

Use PowerShell **7.4 or newer** so redirecting native output preserves the byte stream. After a successful build, run one group or all groups. This requires the Lean distribution's `leanexport`, `nanoda_bin`, `leanchecker-paranoid`, `con-leche` and `con-ron` executables. Availability can vary by platform.

```powershell
.\Check-Exports.ps1 -Group Stars
.\Check-Exports.ps1 -Group Extremes
.\Check-Exports.ps1 -Group Intervals
.\Check-Exports.ps1 -Group All -Threads 2
```

| Group | Selected roots |
|---|---|
| `Core` | The two transfers from outcome synchronization to full convergence |
| `Stars` | Uniform and pointwise reset tests, dictionaries, single seeds, long runs |
| `Outcomes` | Aperiodicity, diversity, exact local times, necessary bounds, scaling lemmas |
| `Pointwise` | Multiples of five, the one-heap test, linear time cutoffs and failure alternatives |
| `Families` | Classifications, scaled rules, complexity and entropy results |
| `Intervals` | Ternary limit points, count tests, arithmetic coverings and automaticity |
| `Counts` | Prefix dichotomy, fixed-width shell tests, bases and transport |
| `Paths` | Both path equivalences, exact outcome scores and the two million-step endpoints |
| `Extremes` | Exact full and outcome times, final values, three reset gaps and runs of starts |
| `Parity` | Two extremal guesses, protected colours and infinite families of odd subtractions |
| `Errors` | Error frequencies, residues, integer walks and consecutive losing multiples |
| `Projections` | Local period rigidity, counts on multiples and projected starts |
| `Complexity` | Separating automata and lower bounds for block counts |
| `Deadlines` | Exact sets of starts sharing a deadline, including the last seventeen restarts |
| `Triples` | Consecutive triples, ternary stopping points, projections and prefix counts |
| `Thirty` | Steps 5, 10, 15 and 30, including the two smaller projection certificates |
| `Repetition` | Periods, opposite parity and simultaneous long residue classes |
| `Squares` | Unbounded weight, aligned windows, mean counts and single offsets |
| `OneBit` | Single-delay tests, failed windows and quantitative examples |
| `Timing` | Factorization, simultaneous comparisons and exact first successful delays |
| `Census` | Counts, parity and weighted checksums |
| `Probes` | Periodic tables, effective construction, entropy and complexity |
| `ProbeTests` | Local, pointwise and uniform tests with the same table |
| `Ladders` | Chains of ratios 6, 12 and 24 in game two |
| `Rough` | High values with a nonzero subtraction follower |
| `Sample30` | Individual winning progressions in game two |
| `Progressions` | Nine winning progressions in game one and density tests in both |
| `Accuracy` | Fixed windows, counts of errors, adaptive stopping and uniform versus pointwise rates |
| `Floor` | Lower density and strict gaps for true and guessed outcomes |
| `Tiles` | Characterization by 30-heap tiles |
| `Sixty` | Transfers, ternary interior and counts for multiples of sixty |
| `Orbit` | Aligned quotient costs, orbital growth and delays at exact centres |
| `Distribution` | Numerical frequencies and error bounds under pointwise failure |
| `Colours` | High values and low-valued smooth squares |
| `Residues` | Four-row and three-row tests, modulus six and selected residue pairs |
| `Copies` | Opening words on smooth squares, two-window diversity and five consecutive hits |
| `ProjectionBounds` | Half-scale density and reductions to starts of weight zero or one |
| `Strips` | Neighbours, missing residues, three rows and a ternary chain |
| `CascadeDescent` | Finite dyadic descent or many nearby centres in each game |
| `CascadePacking` | Scaled sources, separation, nine colours and the packing equivalence |
| `LogSquare` | Phase amplification and the log-square dichotomy |
| `TernaryBands` | Logarithmic lower bounds inside all sufficiently wide late windows |
| `Directions` | Separation, possible successors at ratio four and the sample criterion |
| `Hundred14`, `Hundred23` | The two sets of 100 true samples and the lower bounds on all finite slopes |
| `RayTight` | Residue-dependent bounds on transport errors |
| `RayWindow` | Unconditional 100-point packing, initial checkpoints and explicit prefix loss |
| `RayThreshold` | Effective cutoffs and the single-interval test for any slope ceiling |
| `RayRates` | Local counts, classification and the decision procedure for a lower rate |
| `RayFloors` | Explicit additive constants for both unconditional high-rate bounds |
| `SixWaves` | Separation of pointwise and uniform convergence for steps 3 and 15 |
| `ParityWaves` | Existence of a uniform bound exactly at even exponents in the ratio-five family |
| `Rounds` | Explicit legal predictions that miss after covering every residue |
| `OddChecks` | Parity criteria in a growing interval and in an eligible five-heap block |
| `ShortChecks` | Optimal short counts, boundary paths and omitted ternary observations |
| `Reverse` | Recovering a nearby outcome from two larger scales in game two |
| `PairedProbes` | Compressed periodic probes and products at exact division depth |
| `Edited` | Transmission of edited bits in the self-recursive variant |
| `PowerSquare` | Sharper square and prefix estimates for counts of losing positions |
| `FirstCatalogue` | Unique finite labels and realization in the first game |
| `PulseChange` | Guaranteed opposing outcomes at selected multiples |
| `CrossGames` | Shared outcome observations and independent error windows |
| `NeighbourStrips` | Neighbour projections in the second game |
| `TransferSamples` | Initial segments, periodic tests and long intervals |
| `TransferObservation` | Arithmetic progressions, projected positions and neighbouring outcomes |
| `TransferClock` | Necessary divisibility of an eventual period on a progression |
| `SlopeBudget` | A smaller threshold for reading a bounded slope with two tests |
| `SlopeBlock` | Single-interval bound from five units of deficit per separated sample |
| `RayCatalog` | Classification and realization of exceptional tails in game two |
| `ScaleSignals` | Directed changes and tests on a grid of powers of two and three |
| `Pulses` | From a period or repeated samples to explicit synchronization bounds |
| `SparsePulses` | Period tests on a subprogression and unconditional density bounds |
| `SharpWaves` | Optimal delays, equality cases and rational approximations for steps 3 and 15 |
| `Opposites` | Arithmetic classification for equal positive even orders at three |
| `WavePowers` | Exact projection and separation for every odd power of three |
| `TwoOrders` | Growing winning progressions, doubling and balanced ternary obstructions |
| `ThirdPowers` | Residue and parity control and a positive family at each 3-adic order |
| `OddSteps` | Odd-step classification, witnesses, instances and divisibility obstructions |
| `Congruence` | Full-value bounds on residue classes and explicit lists of positive pairs |
| `StepProportions` | Counting distinct pairs and proving the two lower proportions |
| `Repetitions` | Four copies, ten patterns, exact counts and shift disagreements |
| `Seventeen` | Common progression, two densities and first-game propagation |
| `Thirds` | Triple-scale descent and paired win tests |
| `Near` | Exact numerical jumps and the third-scale profile |
| `ScaleGaps` | Empty blocks, floor projections and necessary budgets |
| `TwoBases` | Multiplicative independence and general rank descent |
| `Sides` | Neighbour strips, patches and observable resets |
| `Shaded` | Consequences of deep patches and automaticity |
| `Observers` | Opening copies and observable reset conditions |
| `HalfOrbit` | A band of centres and the two-offset test |
| `Earlier` | Earlier table results, general games, formulas and algorithms |

[Check-Exports.ps1](Check-Exports.ps1) lists the exact roots and writes each export and its configuration under `.lake`. It invokes the four checkers successively and stops at the first nonzero exit code. Nanoda uses the strict three-axiom list. Both `con-leche` and `con-ron` run with `--verified`. The thread argument controls Nanoda and those two tools. The groups can overlap and the large certificates can take much longer to cross-check than to build. They cover the selected declarations and their dependencies, not every declaration in the project.

A successful export check provides a further check of proof terms. It cannot establish that the definitions match a paper, decide an unproved hypothesis, or certify priority. See [the mathematical note](STARS.md) and [source comparison](PRIOR-ART.md).

## Reader's guides

The [Chinese guide to the stars](paper/stars.zh.pdf) and the [earlier table guide](paper/guide.zh.pdf) are optional. Both use Typst 0.15.1 and the Noto Sans SC font. The proofs do not depend on them. Compile their [new](paper/stars.zh.typ) and [earlier](paper/guide.zh.typ) sources from the repository root.

```powershell
typst compile --root . --creation-timestamp 1798675200 paper/stars.zh.typ paper/stars.zh.pdf
typst compile --root . --creation-timestamp 1798675200 paper/guide.zh.typ paper/guide.zh.pdf
```

The eight-page note on sharp times and parity is available in [Chinese](paper/waves.zh.pdf) and [English](paper/waves.en.pdf). The [Chinese source](paper/waves.zh.typ) and [English source](paper/waves.en.typ) use no external Typst packages. The builds here used Typst 0.15.1, Calibri, Libertinus Serif, DejaVu Sans Mono and Noto Sans SC. Available fonts can affect pagination.

```powershell
typst compile --creation-timestamp 1798761600 paper/waves.zh.typ paper/waves.zh.pdf
typst compile --creation-timestamp 1798761600 paper/waves.en.typ paper/waves.en.pdf
```
