# Where the losing multiples of five can accumulate

[Theorem statements](IMark/Research/TernaryStars.lean) · [Definitions](IMark/Research/TernaryDefs.lean) · [Both starred games](STARS.md) · [Verification](VERIFY.md)

For $S=\{1,4\}$ or $\{2,3\}$ and $D=\{2,3\}$, let $G$ denote the true Grundy value. Set

$$
P=\{m\ge0:G(5m)=0\}.
$$

The [pointwise convergence theorem](IMark/Research/FiveTest.lean) says that all initial guesses eventually settle, with a time allowed to depend on the starting position, if and only if $P$ is infinite. The result here strengthens the infinite side of that test.

## The dichotomy

**Either $P$ is finite or its ternary limit points contain an interval of positive length.** Here a positive real $x$ is a ternary limit point if there are $m_j\in P$ and exponents $k_j\to\infty$ with $m_j/3^{k_j}\to x$. This set is invariant under scaling by three, so one can equivalently take the limit points of the base-three significands in $[1,3]$.

For example, an infinite collection of points lying within bounded distance of finitely many rays $\{q\,3^k\}$ would have only finitely many possible significand limits. Even allowing an error that is $o(3^k)$ on each of finitely many rays would not help. Neither starred game can have that form of infinite $P$.

The proof uses [integer inequalities](IMark/Research/TernaryDefs.lean). Write $I(P)$ for the following assertion. There are integers $0<a<b$ such that for **every** $r,l,h\ge0$ with

$$
a\,3^r<l<h<b\,3^r,
$$

and every threshold $N$, there are $k\ge N$ and $m\in P$ with $l\,3^k\le m\le h\,3^k$. These subintervals, scaled back by $3^r$, form a basis for the open interval $(a,b)$. For any point there one may choose successively smaller such subintervals and increasing exponents. Conversely an interval of limit points supplies the required integer endpoints after multiplication by a power of three.

In Lean, `Stars.infinite_iff_interior` gives $P$ infinite $\iff I(P)$ and `Stars.pointwise_iff_interior` gives pointwise convergence $\iff I(P)$. The exponent witnessing a visit may depend on the smaller interval and the threshold. This conclusion alone gives neither bounded additive gaps nor a choice of the true branch for either game.

## 1. How a fixed number of dilations suffices

Say $[a,b]$ is a **gap for $dP$** when for every sufficiently large $k$ there is no $m\in P$ with $a3^k\le d m\le b3^k$. Failure of $I(P)$ means that every positive open interval contains a smaller gap after rescaling. Call this the nowhere dense case.

A [general transfer lemma](IMark/Research/Ternary.lean) applies to any set of natural numbers. In the nowhere dense case, suppose the following implication holds for some fixed $K$.

* If $[a,b]$ is a gap for $2^iP$ for every $1\le i\le K$, then every strict interior interval $[l,h]$ with integer endpoints is a gap for $P$.

Then $P$ is finite. To see why, use the nowhere dense property finitely many times to obtain a common gap for all the required dilations. Shrinking to an interior interval permits a shift of the entire list by a factor of two. The proof reserves space at the endpoints so that iterated shifts still cover all dyadic dilations of one fixed smaller interval.

Ternary dilations of a gap are gaps as well. The [integer scale lemma](IMark/Research/PhaseScale.lean) supplies products $x<y$ of powers of two and three with $y/x$ close enough to one for successive intervals scaled by $x^n,x^{n-1}y,\ldots,y^n$ to overlap. A large finite $n$ bridges a factor of three. Ternary dilation now excludes a whole tail. Only finite maxima of the individual gap thresholds are needed.

## 2. Controlling the half-scale input

For the games here the proof establishes the transfer implication with these sufficient parameters.

| Subtractions | $K$ | Local radius $R$ on the half row |
|---|---:|---:|
| 1, 4 | 17 | 36,003 |
| 2, 3 | 28 | 81,000,000 |

The constants control the logic of the proof. They are unrelated to proposed uniform settling times. A radius counts steps of five. Both choices satisfy $2R\le2^K$.

For a [projection weight](IMark/Research/RankWeightExact.lean) below $R$ at $5m$, [shallow](IMark/Research/TernaryWeight.lean) gives

$$
m=2^i3^j y+s,\qquad y\in P,\quad i<K,\quad j\le 2R,\quad 0\le s\le R.
$$

If $m$ lies within $R$ of $\lfloor n/2\rfloor$, then $2^{i+1}3^j y$ lies within $5R+4$ of $n$. For $n$ well inside the proposed gap at scale $k$, this contradicts the gap for $2^{i+1}P$ at scale $k-j$. Thus a band of indices carries a fixed-radius neighborhood of high weights on the half row, simultaneously at every later scale. [The margin argument](IMark/Research/TernaryBand.lean) shrinks the interval just once. It never assumes a radius growing with $k$.

Two facts hold in either game. If $m\in P$, then $5m+u$ and $5m+v$ are nonzero. Since $u+v=5$, a run of membership in $P$ can stop only at a division to zero. Inside the band the half is excluded, so

$$
m\in P,\ m+1\notin P\quad\Longrightarrow\quad
3\mid m+1,\quad (m+1)/3\in P.
$$

Also, $m>0$ and $m\in P$ imply $3m\notin P$. Both statements are in [TernaryPlay](IMark/Research/TernaryPlay.lean).

## 3. The exact first position for subtractions 1 and 4

Suppose $m\in P$ follows four consecutive misses. Under the half-row conditions a [short direct argument](IMark/Research/FirstEvent14.lean) forces $m$ to be even and $G(5(m/2)-2)=0$. This exceptional zero has an [exact predecessor by division of its centre by three](IMark/Research/FirstWindow14.lean). Repeating the argument down the band gives $3^t\mid m$ at level $t$.

In the nowhere dense case one can choose empty blocks between successive multiples of $3^t$ and choose them simultaneously at levels $t$ and $t+1$. Between two such blocks there is only one possible first hit, the central multiple $r3^t$. A hit in the larger cell would force its own first hit at $r3^{t+1}$, excluding $r3^t$. But the run in the larger cell must stop by the right empty block. Its stopping rule requires a hit in the smaller cell. That in turn forces $r3^t$, a contradiction.

[The interval argument](IMark/Research/TernaryStrip.lean) and [its application](IMark/Research/Ternary14.lean) prove the required transfer in the first game.

## 4. A paired exception for subtractions 2 and 3

Here alignment of the first hit is weaker. [FirstTower23](IMark/Research/FirstTower23.lean) locates it at most **17 positions** after a highly divisible centre $H$. In this paragraph a position indexes a group of five heaps. Actual heap offsets below are specified separately.

Choose two [empty blocks](IMark/Research/TernaryFences.lean) on opposite sides of a single possible centre and use their exact triples at all following levels. If the region between them fails to be a gap, it must contain a hit on **every** level. Indeed an empty level would force the next level to stay empty by the stopping rule and the emptiness of the right boundary. Hence a single $H$ and all of its triples satisfy the [aligned activity conditions](IMark/Research/TernaryStack23.lean).

Write $X=5H$ in actual heaps. There are [eight possible profiles](IMark/Research/PairedDefs23.lean) for the zero indicators at $(X+t)/2$ with even $-100\le t\le100$. [The projection theorem](IMark/Research/PairedProjection23.lean) proves that the same profile applies on five successive scales. A [checked finite refutation](IMark/Research/Paired23.lean) leaves only profile 4. Its differences from the ordinary pattern of zeros in classes 2 and 3 modulo five occur at the six offsets $-6,-2,4,8,14,24$ in the **top** coordinates $t$.

The finite proof also forces a zero at one of $X,X/3$ and nonzeros at $X+80,X+85$. Applying it on overlapping groups of five levels supplies the latter two exclusions for every subsequent scale. Choosing a level with $G(X)=0$ gives $G(X+29)=G(2X+59)=G(2X+60)=0$.

The [propagation argument](IMark/Research/PairedSpread23.lean) now yields something stronger than isolated hits. With the chosen centre $H=X/5$ and $A=9(2H+12)$, for every $j\ge0$,

$$
[A3^{2j},(A+3)3^{2j}]\cap\mathbb N\ \subseteq P.
$$

This follows from [recovery of the ordinary pair on a right interval](IMark/Research/PairedWing23.lean) and [propagation to the doubled row](IMark/Research/PairedFront23.lean). The displayed intervals contradict the nowhere dense hypothesis. This finishes [the exceptional case](IMark/Research/TernaryPaired23.lean) and the [transfer](IMark/Research/TernaryStars.lean).

The filled intervals above were deduced inside a contradiction argument. The theorem does **not** assert that the actual game contains those intervals.

## 5. Automaticity and density

If the outcome word is generated by a finite automaton reading base-three digits, the interval property implies positive lower density of $P$. The [direct finite-state proof](IMark/Research/TernaryAutomatic.lean) tracks the remainder modulo five as well as the automaton state. It gives a fixed prefix, a period of admissible output lengths and a fixed suffix length such that every sufficiently specified descendant prefix at those lengths can be extended to an accepted heap in $5P$. Counting disjoint extensions gives constants $C>0$ and $S$ with

$$
N\le C\,\#(P\cap[0,N))\qquad(N\ge S).
$$

Conversely, [RayAutomatic](IMark/Research/RayAutomatic.lean) gives a base-three automaton under pointwise failure, in which case $P$ is finite. Thus `Stars.failure_iff_automatic_sparse` proves that failure is equivalent to the conjunction of ternary automaticity of the outcome and zero lower density of $P$. This is a conditional characterization. No unconditional base-three automaton for either game is supplied.

For the classical background on densities of automatic sets see [the literature notes](PRIOR-ART.md).
