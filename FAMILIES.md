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

A zero at $m$ forces both subtraction successors to be nonzero. On the progression with step five it therefore persists until a blocking division occurs. [Tracks](IMark/Research/Tracks.lean) turns long unblocked stretches with the wrong true outcome into lower bounds. A stretch where all outcomes are the two allowed zero residues of a translated five-periodic pattern is one sufficient mechanism. Such patterns of unbounded length are [equivalent to maximal upper Banach density](IMark/Research/Density.lean) $2/5$ of the zero set. A uniform bound would force a strict density gap. For larger odd sums $u+v=2h+1\ge7$, a [strict gap](IMark/Research/OddDensity.lean) below $h/(u+v)$ holds without a convergence hypothesis.

A second mechanism uses the multiplicative grid. Suppose $6^k\mid n$, $n>0$, and none of the heaps $n/(2^i3^j)$ with $i+j\le k$ has value zero. [Grid](IMark/Research/Grid.lean) gives a backward interval of zero-free positions on the step-five progression, with radius $2^{k+1}-2$. Unbounded depths would disprove uniform convergence. [OffsetGrid](IMark/Research/OffsetGrid.lean) removes the divisibility restriction by shifting back along the same progression. [Multiples](IMark/Research/Multiples.lean) gives an equivalent formulation using the closure of the zero set under multiplication by 2 and 3. No assertion of arbitrarily deep grids is made.

Conversely, a finite uniform bound $c$ forces a [multiplicative covering and a density lower bound](IMark/Research/ComplexityRectangle.lean). Set $q=\max(15,\lfloor(c-v)/5\rfloor+2)$. For every positive step $T$ the zero count on $T,2T,\ldots,NT$ is at least $\lfloor N/(6q^2)\rfloor$. This condition depends on an actual upper bound. Inserting a known lower bound for $c$ would be unjustified.


There is a pointwise characterization in terms of the [weight](IMark/Research/OffsetGrid.lean) $W(n)$ of an offset grid. At a zero set $W(n)=0$. Otherwise, for each $d=2,3$, take the smallest $r_d\ge0$ for which $d$ divides $n-5r_d$. Write $q_d=\max(0,n-5r_d)/d$. Then

$$
W(n)=1+\min_{d=2,3}\big(d\,W(q_d)+r_d\big).
$$

[RankWeight](IMark/Research/RankWeight.lean) proves that pointwise convergence is equivalent to $W(n)=o(n)$. If it fails and $L$ is the last zero on a multiple of five, then $W(n)/n$ tends to $1/(2L)$ along multiples of five and to zero off that progression. The weight is a lower-bound device. Sublinear weight alone does not supply a uniform upper bound on waiting times.

For every multiple of five and eventually for all other heaps there is an [exact minimum formula](IMark/Research/RankWeightExact.lean)

$
2W(n)+2=\min_{n=2^i3^j m+5t,\ G(m)=0}\big(2^i(3^j+1)+2t\big),
$

where the variables are nonnegative integers. Under the last-zero hypothesis above, [ramp](IMark/Research/RankWeightRamps.lean) gives $2W(3^kL+5t)+1=3^k+2t$ whenever $2t(t+L)\le3^k$.

[PhaseDensity](IMark/Research/PhaseDensity.lean) proves a rigidity statement. In either starred game the loss $4n-5\#\{m\in[n,3n):G(m)=0\}$ is bounded above for all large $n$ exactly when the number of disagreements with the pattern $m\bmod 5\in\{u,v\}$ on those same intervals is bounded by a constant. Either condition rules out a uniform bound. For further tests involving true zero counts, see [the note on the two stars](STARS.md#9-further-tests-on-the-true-outcome-word).
