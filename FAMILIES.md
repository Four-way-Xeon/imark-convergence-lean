# Further theorems on i-Mark

[Main statements](IMark/Research.lean) · [Starred games](STARS.md) · [Earlier results](NOTE.md) · [Prior work](PRIOR-ART.md)

The results below use the same starting-window convention as the starred games. Unless a row specifies a different divisor set, the legal divisions are by 2 and 3.

## 1. Subtractions in the ratio one to two

For **every** $k>0$, with subtractions $k$ and $2k$,

$$
\left(\exists c,\ \operatorname{PaperBound}(k,2k,c)\right)
\quad\Longleftrightarrow\quad \gcd(k,6)=1.
$$

When the gcd is one, $496k$ is sufficient. No optimality is claimed for this coefficient. The case $k=1$ has exact bound 21.

### Why the gcd matters

Separate the heaps into progressions of step $k$. The two subtraction predecessors on such a progression are one and two places back. For a Boolean history the distance to the most recent true bit, capped at two, records precisely what is needed for the next update. Two different distances leave a unique unused element of $\{0,1,2\}$. The [finite machine](IMark/Research/DoubleMachine.lean) tracks that unused element while the quotient rows constrain which blocking bits are possible.

If $\gcd(k,6)=1$, every progression can be aligned at a multiple of 36 within 35 steps. This aligns all divisibility tests needed by the first quotient rows. The [zero layer](IMark/Research/DoubleLow.lean) uses the common sixth-size row of the half and third. The [high layers](IMark/Research/DoubleHigh.lean) use consecutive positions whose true values are below two. With the level-one check, the aligned machine suffices after 77 normalized steps. More explicitly, for a target $m\ge a+124k$ choose $r<36$ so that $s=m-112k+kr$ is a multiple of 36. Then $s\ge a+12k$ and the distance $(m-s)/k$ is at least 77. This gives $124k$ per layer. Four layers suffice because there are at most four legal moves. See [DoublePositive.lean](IMark/Research/DoublePositive.lean).

If $k$ is even, choose large odd $n$ so that neither $n$ nor $n+k$ is divisible by three. The progressions through those two points with step $3k$ never see a division. They support two incompatible trajectories. If $k$ is odd and divisible by three, a progression avoiding division by three leaves a single possible divisor. A [nine-case invariant](IMark/Research/Double.lean) preserves two distinct Boolean histories for every permitted sequence of remaining inputs. This proves the negative direction.

## 2. Other subtraction pairs

| Subtraction set | Result | A witness for the last disagreement | Lean |
|---|---|---|---|
| $\{1,6\}$ | Optimal 72 | Start 89, heap 160, guess 2, truth 3 | [sharp16](IMark/Research/SevenSharp.lean) |
| $\{2,5\}$ | Optimal 62 | Start 29, heap 90, guess 3, truth 2 | [sharp25](IMark/Research/SevenSharp.lean) |
| $\{3,4\}$ | Optimal 56 | Start 41, heap 96, guess 3, truth 2 | [sharp34](IMark/Research/SevenSharp.lean) |
| $\{ku,kv\}$, $0<u<v$, $u+v=9$, $k>0$ | No uniform bound | An entire non-synchronizing progression for the base games | [all_nine](IMark/Research/ScaledNine.lean) |

The three witnesses start with all-zero seeds. For the upper bounds, [bands of true values](IMark/Research/SevenBands.lean) and [paired histories](IMark/Research/SevenPairs.lean) preserve the fact that both guessed trajectories use the same division values. Each certificate ends in a window of diagonal pairs. A general [periodic-input test](IMark/Research/PeriodicSync.lean) also gives a shorter proof of a common bound of 340.

There are additional scaling results. For $u+v=5$ or $7$, every simultaneous multiplication by $k$ with $2\mid k$ or $3\mid k$ destroys the possibility of uniform convergence. See [ScaledStars](IMark/Research/ScaledStars.lean) and [ScaledSeven](IMark/Research/ScaledSeven.lean). This does not decide the unscaled stars. When $\gcd(k,6)=1$, [Scaling](IMark/Research/Scaling.lean) relates the original game to the progression of multiples of $k$, while [Orbits](IMark/Research/Orbits.lean) describes the remaining progressions and their division maps.

For either starred subtraction pair, replacing both divisors by **any one** $d>1$ gives [no uniform bound](IMark/Research/ResidueFamilySingle.lean). More generally, [ResidueFamily](IMark/Research/ResidueFamily.lean) treats arbitrary finite divisor sets under explicit congruence conditions. The cases with every divisor in $\{0,2\}$ modulo five or every divisor equal to 3 modulo five illustrate why the mixture of 2 and 3 is special.

## 3. Complexity and decidability

For any $0<u<v$, let $p(L)$ be the number of different consecutive words of length $L$ in the true Grundy sequence. The following statements apply to division by two and three.

* [Without any convergence hypothesis](IMark/Research/ComplexityGeneral.lean), for $L>0$,
  $p(L)\le 2^{(5v+8)(\lfloor\log_2 L\rfloor+2)^2}$. In particular the sequence has zero entropy in the explicit sense that for every $t$ eventually $p(L)^t\le2^L$.
* [Assuming a uniform bound](IMark/Research/Complexity.lean), $p(L)$ is at most polynomial in $L$. To encode a word, expand its quotient ancestry to depth $\lfloor\log_2 L\rfloor+1$. At depth $j$ the distinct divisors have the form $2^i3^{j-i}$. Without a bound one stores a short border at each internal node. With a bound one can reconstruct the interior from a short word at each leaf and the divisibility information.
* The convergent game $\{1,2\}$ has [quadratic complexity](IMark/Research/ComplexityPair.lean), with $L^2\le324^2p(L)$ and $p(L)\le5850L^2$. Its complete value sequence is [not automatic in any fixed integer base](IMark/Research/ComplexityAutomatic.lean). This proof uses the explicit game formula. The related multiplicative sequence studied by Yining Hu is discussed in [the literature notes](PRIOR-ART.md).

### Finite checks given an automaton

A deterministic finite automaton with output reads the digits of a heap number in a fixed base and returns a letter determined by its final state. The following results distinguish the automaton as part of the input from conclusions that need no such input.

* For any nonempty finite set of positive subtractions and a finite set of valid divisors, [Source.decides](IMark/Research/ComplexityDriverProof.lean) decides uniform convergence given a correct finite automaton producing the division inputs. For each reachable state it tracks the transformation induced by a whole aligned block of updates. A certified finite cutoff suffices to test whether all these transformations have become constant. The failure branch supplies arbitrarily large bad blocks at a fixed digit prefix.
* [Candidate.verdict](IMark/Research/ComplexityDriverComplete.lean) checks a proposed value automaton and a finite certificate of closure. An inconclusive result means the certificate did not verify. Accepted positive or negative answers imply the corresponding mathematical conclusions. [The binary version](IMark/Research/ComplexityDriverStars.lean) needs only a candidate for outcomes in the two starred games. In bases 2, 3, 4, 6, 10 and 16, any correct such machine needs [at least 10,000 states](IMark/Research/ComplexityDriverSmall.lean). This is a lower bound on machine size. No correct candidate settling a star is supplied here.
* If every divisor is a positive power of one base $b$, [automatic_of_bound](IMark/Research/ComplexityDriverPowers.lean) constructs a finite $b$-automatic description from a uniform bound. In this family a positive answer has a finite witness. For a **specified** candidate bound $c$, [checkBound_iff](IMark/Research/ComplexityDriverTest.lean) and [fastBound_iff](IMark/Research/ComplexityDriverFast.lean) give a terminating test with no automaton supplied. The two divisors 2 and 3 are not powers of a common integer base.
* For arbitrary finite rules, [coprime_necessary](IMark/Research/ComplexityDriverPhases.lean) shows that every common factor of all the subtraction steps must be coprime to some divisor if uniform convergence holds.

## 4. Additional tests for the two open questions

In a guess, a zero at the final seed or later forces both subtraction successors to be nonzero. The same implication holds at every true zero. On the progression with step five it therefore persists until a blocking division occurs. [Tracks](IMark/Research/Tracks.lean) turns long unblocked stretches with the wrong true outcome into lower bounds. A stretch where all outcomes are the two allowed zero residues of a translated five-periodic pattern is one sufficient mechanism. Such patterns of unbounded length are [equivalent to maximal upper Banach density](IMark/Research/Density.lean) $2/5$ of the zero set. A uniform bound would force a strict density gap. For larger odd sums $u+v=2h+1\ge7$, a [strict gap](IMark/Research/OddDensity.lean) below $h/(u+v)$ holds without a convergence hypothesis.

A second mechanism uses the multiplicative grid. Suppose $6^k\mid n$, $n>0$, and none of the heaps $n/(2^i3^j)$ with $i+j\le k$ has value zero. [Grid](IMark/Research/Grid.lean) gives a backward interval of zero-free positions on the step-five progression, with radius $2^{k+1}-2$. Unbounded depths would disprove uniform convergence. [OffsetGrid](IMark/Research/OffsetGrid.lean) removes the divisibility restriction by shifting back along the same progression. [Multiples](IMark/Research/Multiples.lean) gives an equivalent formulation using the closure of the zero set under multiplication by 2 and 3. No assertion of arbitrarily deep grids is made.

Conversely, a finite uniform bound $c$ forces a [multiplicative covering and a density lower bound](IMark/Research/ComplexityRectangle.lean). Set $q=\max(15,\lfloor(c-v)/5\rfloor+2)$. For every positive step $T$ the zero count on $T,2T,\ldots,NT$ is at least $\lfloor N/(6q^2)\rfloor$. This condition depends on an actual upper bound. Inserting a known lower bound for $c$ would be unjustified.


There is a pointwise characterization in terms of the [weight](IMark/Research/OffsetGrid.lean) $W(n)$ of an offset grid. At a zero set $W(n)=0$. Otherwise, for each $d=2,3$, take the smallest $r_d\ge0$ for which $d$ divides $n-5r_d$. Write $q_d=\max(0,n-5r_d)/d$. Then

$$
W(n)=1+\min_{d=2,3}\big(d\,W(q_d)+r_d\big).
$$

[RankWeight](IMark/Research/RankWeight.lean) proves that pointwise convergence is equivalent to $W(n)=o(n)$. If it fails and $L$ is the last zero on a multiple of five, then $W(n)/n$ tends to $1/(2L)$ along multiples of five and to zero off that progression. The weight is a lower-bound device. Sublinear weight alone does not supply a uniform upper bound on waiting times.

For every multiple of five and eventually for all other heaps there is an [exact minimum formula](IMark/Research/RankWeightExact.lean)

$$
2W(n)+2=\min_{n=2^i3^j m+5t,\ G(m)=0}\big(2^i(3^j+1)+2t\big),
$$

where the variables are nonnegative integers. Under the last-zero hypothesis above, [ramp](IMark/Research/RankWeightRamps.lean) gives $2W(3^kL+5t)+1=3^k+2t$ whenever $2t(t+L)\le3^k$.

[PhaseDensity](IMark/Research/PhaseDensity.lean) proves a rigidity statement. In either starred game the loss $4n-5\#\{m\in[n,3n):G(m)=0\}$ is bounded above for all large $n$ exactly when the number of disagreements with the pattern $m\bmod 5\in\{u,v\}$ on those same intervals is bounded by a constant. Either condition rules out a uniform bound. For further tests involving true zero counts, see [the note on the two stars](STARS.md#9-further-tests-on-the-true-outcome-word).

## 5. Odd subtractions

Let $S$ be a nonempty finite set of positive steps, $w=\max S$ and $D$ any finite set of legal divisors greater than one. Suppose a two-colouring of heaps switches colour at every subtraction from a heap at least $w$. To test agreement on the zero bit at a given heap from any fixed start $a\ge w$, [two seeds suffice](IMark/Research/TwoColour.lean). In one seed put a zero on colour 0 and a one on colour 1. Reverse the choice for the other seed. For a fixed output colour, making all the predecessor zeros less frequent makes a zero possible more often. Induction gives the two extremal trajectories, with the order reversed between colours.

The following two arithmetic conditions give [permanent separation](IMark/Research/ProtectedColour.lean).

1. At each heap of colour 0 at least $w$, some subtraction reaches a heap admitting no exact division by a member of $D$.
2. At each heap of colour 1 at least $w$, some subtraction reaches a heap all of whose exact division targets have colour 0.

For all sufficiently late starts, **every** window of $w$ heaps from the start on contains a disagreement between the two seeds. To see why, the first condition keeps the colour-1 seed nonzero on colour 0. If true zeros of colour 0 recur, the opposite extremal seed is zero at each such heap. If these true zeros stop, the division targets in the second condition are eventually all nonzero because $D$ is finite. This protects the opposite seed in turn. In either case disagreements occur arbitrarily late. A common window would propagate agreement forever.

For odd subtractions, take colour 0 on even heaps. Several consequences follow.

* For $D\subseteq\{2,3\}$ it suffices that $S$ meet both odd classes modulo four and at least two classes modulo three. At even heaps choose a subtraction leaving an odd nonmultiple of three. At odd heaps choose one leaving a multiple of four. For a pair $u<v$ this yields **no uniform bound** whenever $u$ is positive and odd and $v-u$ is 2 or 10 modulo 12. The [specialization to `Long.PaperBound`](IMark/Research/OddObstruction.lean) uses both divisors.
* More generally, assume no divisor is a multiple of four and the odd divisors all have a common factor $p>1$. Use the same test with modulus $p$ in place of three. The two subtractions witnessing a split modulo $p$ may differ from the pair witnessing a split modulo four.
* For an arbitrary finite $D$ choose a positive common multiple $M$. It suffices that all subtractions be odd and that $S$ cover every odd residue modulo $2M$. In particular one can include $1,3,\ldots,2M-1$ and any further odd steps. At even heaps subtract to residue 1 modulo $2M$. At odd heaps subtract to residue 0 modulo $2M$. The [cover theorem](IMark/Research/OddCover.lean) allows other representatives as well.

Both starred rows contain an even subtraction. These parity specializations do not decide them.

## 6. Pointwise convergence without a uniform time

Let $A=3^{2j+1}$ for any $j\ge0$. With subtraction steps $A,5A$ the [separation theorem](IMark/Research/SixWavesFamily.lean) gives agreement with truth from the absolute heap $\max(3900A,9a+228A)$ for every start $a$ and every initial history. No finite delay works for all starts, even for legal constant-one histories.

For $A=3$ write $Z(m)=[G(3m)=0]$. For $m\equiv3\pmod6$ and sufficiently late updates, the predicted zero indicator $P(m)$ at heap $3m$ satisfies

$$
 P(m) \iff \neg Z(m/3)\ \land\
 \big(P(m-6)\lor(Z((m-1)/2)\land Z((m-5)/2))\big).
$$

A [pair of intervals](IMark/Research/SixWavesBands.lean) reproduces at every $z=216\cdot6^k$. On $m\equiv3\pmod6$ the indicator $Z$ is true throughout $[z-39,2z-15]$ and false throughout $[2z-9,4z-9]$. At start $27z-21$ the [all-one guess](IMark/Research/SixWavesUnbounded.lean) disagrees with the true outcome at offsets $30+18i$ for $0\le i<z/3$. A later interval forces [a common numerical window](IMark/Research/SixWavesReset.lean), giving [pointwise convergence](IMark/Research/SixWavesPointwise.lean). For the higher odd powers, the outcomes on multiples of $A$ [project exactly](IMark/Research/SixWavesPower.lean) onto those for $A=3$. The [Chinese proof](SEPARATION.md) and [numerical replay](scripts/replay-six.mjs) explain the bounds and endpoint conventions.

### Parity and the sharp waiting time

For **every** $A=3^k$, $k\ge0$, the game with steps $A,5A$ converges from every fixed start. [A uniform time exists exactly for even $k$](IMark/Research/SixWavesClassification.lean). At $k=0$ one may take 642 and at positive even $k$ one may take $281A$.

For $A=3$, write $F(a)$ and $T(a)$ for the least permanent delays at start $a$ over all legal histories, for the complete score and for the outcome respectively. The [sharp bound](IMark/Research/SixWavesSharp.lean) is

$$
 2T(a)\le2F(a)\le a+380.
$$

Either delay attains $(a+380)/2$ exactly at $a=864\cdot6^j-146$, $j\ge0$. In fact for $z=36\cdot6^j$ and $24z-146\le a\le36z-300$ the common absolute deadline is $a+F(a)=a+T(a)=36z-29$. Thus on the starts $27z-21$ in the previous paragraph with $z=216\cdot6^j$ both delays are exactly $9z-8$. The [integer approximation theorem](IMark/Research/SixWavesSharpSpectrum.lean) gives arbitrarily late starts with $F=T$ and $0\le qF-pa<p+q$ for any fixed integers $0<2p\le q$. There are also arbitrarily late starts with $F=T=63$. Consequently both ratios, formed by dividing the delay by the start, have the full interval $[0,1/2]$ as their common set of subsequential limits.

## 7. Classifications and proportions

Fix the divisor set at 2 and 3. Among all $0<u<v<N$, the [lower proportions](IMark/Research/ParameterDensity.lean) of uniform and nonuniform pairs are at least $11/5832$ and $59/144$ respectively. These are lower bounds on two separate liminfs. The proof uses rational cross-products and duplicate-free lists.

* [Common factor three](IMark/Research/ThirdMixed.lean). Multiples of three with mixed parity never synchronize uniformly. On a progression avoiding multiples of three only division by two can block a zero. [Winning progressions grow](IMark/Research/ThirdGrowth.lean) and any uniform bound would generate incompatible [losing progressions](IMark/Research/ThirdFinite.lean).
* [Distinct positive 2-adic orders](IMark/Research/EvenMixed.lean). Two even steps with different 2-adic orders never synchronize uniformly. On odd heaps the analogous growth uses tripling. Differences of two descendants use digits $-1,0,1$ in balanced ternary.
* [Two odd steps, different residues modulo three](IMark/Research/OddDichotomy.lean). Pointwise convergence is equivalent to a uniform time. Both hold exactly when $4\nmid u+v$, $9\nmid u+v$, $9\nmid3u+v$, $9\nmid u+3v$ and some interval $[L,L+2v)$ has no even losing heap. Such a witness gives $18L+78v$. The [game with steps 3 and 7](IMark/Research/OddThreeSeven.lean) satisfies all four arithmetic tests but has no such interval.
* [Positive congruence classes](IMark/Research/CongruenceGrid.lean) give a bound $5160uv(v-u)$ for the explicit list counted above. [Another family](IMark/Research/ThirdAligned.lean) allows every common power $3^k$ with $k>0$ if the reduced steps are odd, congruent modulo 12 and prime to three.

See [the counting argument and parameter ranges](PARAMETERS.md). The mixed-parity examples with sum five do not meet the hypotheses of either obstruction above.

### Equal positive even orders at three

Let $k>0$ be even, $u=3^k x$ and $v=3^k y$, with $0<x<y$ and $3\nmid xy$. Then a uniform bound exists **if and only if** both $x,y$ are odd, $x\equiv y\pmod4$ and $9\nmid x+y$. This [classification](IMark/Research/OppositeEvenOrder.lean) requires no coprimality of $x,y$ and no restriction on their ratio. The [Chinese proof outline](PARAMETERS.md) describes the finite residue set, its closure under affine permutations and the argument ruling out persistent even zeros.
