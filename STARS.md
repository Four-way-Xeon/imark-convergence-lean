# Two starred rows of i-Mark

**A research note with Lean 4 proofs** · [Statements](IMark/Stars.lean) · [Dictionaries](WORDS.md) · [Other games](FAMILIES.md) · [Verification](VERIFY.md) · [Sources](PRIOR-ART.md)

The two questions about **uniform** convergence remain open in this work. The results below give equivalent tests on the actual outcome sequence, exact local times at millions of consecutive starts, and a decision procedure for the **fixed-start outcome** problem. No assumption about convergence is used to compute the true values in the examples.

## 1. What is being synchronized?

Use $(u,v)=(1,4)$ or $(2,3)$. A positive heap $m$ can move to $m-u$ and $m-v$ when these are nonnegative, and to $m/d$ for $d\in\{2,3\}$ when $d$ divides $m$. The empty heap has no moves. The true value $G(m)$ is the least missing nonnegative integer among the values of all legal followers. Write $Z(m)=[G(m)=0]$.

At start $a$, a guess $f$ assigns values to $[a,a+v)$. Each guess lies between zero and the number of moves at its heap. From $m=a+v$ on,

$$
f(m)=\operatorname{mex}\left(\{f(m-u),f(m-v)\}\cup D_m\right),
\qquad D_m=\{G(m/d): d\in\{2,3\},\ d\mid m\}.
$$

In particular, **division uses truth even if the quotient is inside the guessed interval**. This is the convention of [Nivasch and Rubinstein, Section 2](https://arxiv.org/pdf/2503.23196#page=3). The Lean definition uses a list for the follower values. Repetitions do not affect the minimum excluded value.

* A uniform bound $c\ge v$ requires agreement of every two legal trajectories throughout $[a+c,a+c+v)$, for every $a$. Agreement then persists by induction. True play is legal.
* Pointwise convergence allows the time of permanent agreement to depend on the start. Even allowing a separate time for each legal guess gives the same property here.
* $T(a)$ denotes the least offset of permanent agreement on the **zero bit** at a single start, across all legal seeds. Set $T(a)=\infty$ if there is no such offset.

The definitions and bridges are [LongGame.lean](IMark/LongGame.lean), [Pointwise.lean](IMark/Research/Pointwise.lean) and [SparseProfile.lean](IMark/Research/SparseProfile.lean).

## 2. Exact reduction to a single bit

Put $H(m)=[0\in D_m]$. For every guessed trajectory its zero indicator $P$ obeys the Boolean recurrence

$$
P(m)=\neg\left(H(m)\lor P(m-u)\lor P(m-v)\right).
$$

At level $j$ use the **true** blocking sequence $B_j(m)=[G(m)<j\ \lor\ j\in D_m]$. Once all levels below $j$ are correct, the indicator for value $j$ evolves by the same recurrence with $B_j$ in place of $H$. This follows from the two mex conditions that all smaller values occur and $j$ is absent. The [layer lemma](IMark/Research/RankLayers.lean) also constructs legal full trajectories from binary histories after a fixed warm-up.

Write $S_j(c)$ for uniform binary synchronization with input $B_j$ by offset $c$, including arbitrary binary histories. The following are proved with the indicated constants.

| Game | From full agreement at $c$ | From $S_0(c)$ | Additional implication |
|---|---|---|---|
| $\{1,4\}$ | $S_0(c)$ | Full agreement by $c+493$ | $S_1(c+145)$ |
| $\{2,3\}$ | $S_0(c)$ | Full agreement by $2c+685$ | $S_1(c+612)$ |

[Projection to zero](IMark/Research/TransferReverse.lean) handles exceptional small starts separately. At ordinary starts any binary window can be encoded by legal values zero and one. A separately checked prefix covers starts where a zero could be mandatory.

For a given $c$, $S_0(c)$ is **equivalent** to testing just the legal all-zero guess at every start against $Z$ at every offset at least $c$. It is also equivalent to comparing the zero indicators of the two constant guesses zero and one at every $a>v$ from that offset on. These exact tests are in [SparseBirth.lean](IMark/Research/SparseBirth.lean). They allow no slack in the binary time $c$.

There is a related result for completely arbitrary input words. Fix any one binary seed. Every trajectory agrees on its whole tail with a copy of that seed started between $a$ and $a+s$, with agreement from $a+s$ on. The sharp worst cases over words and fixed seeds are $s=10$ and $s=6$ respectively. The checker in [OneSeed.lean](IMark/Research/OneSeed.lean) follows the unknown window and the list of all currently available shifted copies until there is a match.

## 3. Why the other levels can be eliminated

**Rank and overlap.** At a fixed start, consider the possible Boolean histories after an input interval. By offset 35 in the first game and 27 in the second, at most two distinct zero tails remain, even when the initial values are unrestricted. Both times are best possible. [RankSharp.lean](IMark/Research/RankSharp.lean) gives three legal histories at starts 38,815,330 and 439,758 that still have three distinct windows one offset earlier.

To bound the rank from above, track sets of possible histories at the root, half and third. When updating an upstream position, a division can suppress a zero only if there is a legal divisor. Allow every such suppression except those excluded by proved local restrictions. This retains all genuine trajectories. A checked search from arbitrary initial states and finitely many scheduling residues bounds the rank. See [RankTwo.lean](IMark/Research/RankTwo.lean) and [RankLocal.lean](IMark/Research/RankLocal.lean). No periodicity of values is assumed.

Suppose two intervals retain a distinction at their right endpoints and overlap by at least the rank-two time. Take a pair entering on the left which is still distinct at the end of the overlap. Those two histories exhaust the possible continuations from the start of the overlap. The distinction on the right must therefore be between these very continuations. The union retains a distinction. This is the [splice lemma](IMark/Research/LocalReset.lean). It applies repeatedly over an arbitrary number of intervals.

**Transfer from level one.** Compare a level-one trajectory to the true indicator $[G=1]$. If the two differ at a later heap, they differ somewhere in each earlier updated window of length $v$. Otherwise equality would propagate. For a base $B$ divisible by 36, two finite implications relate this to zero histories.

| Game | Base | Every $v$-window has a one-bit discrepancy in | Zero seeds begin at | Zero histories cannot all agree beginning at | Updates | Overlap |
|---|---:|---|---:|---:|---:|---:|
| $\{1,4\}$ | $B\ge36$ | $[B,B+142]$ | $B+32$ | $B+103$ | 71 | 35 |
| $\{2,3\}$ | $B\ge288$ | $[B,B+602]$ | $B+267$ | $B+330$ | 63 | 27 |

In the last column the next base is $B+36$. The endpoints for zero histories refer to first positions of length-$v$ windows. A contradiction to the desired implication would supply an assignment to a finite Boolean formula. The variables encode low values of the root and quotient rows, the comparison trajectory and a few zero histories. Unknown deeper values are allowed extra choices. The [first embedding](IMark/Research/Transfer14.lean) and [second embedding](IMark/Research/Transfer23Bridge.lean) prove that every genuine counterexample would satisfy the formula, including when the base has additional factors of two or three.

A SAT solver was used to discover refutations. The [Lean checker](IMark/Research/Transfer14Check.lean) proves soundness of binary resolution and checks the recorded steps from the input clauses to the empty clause. In particular, the 63-update check contains 98,756 resolution steps. [Transfer23.lean](IMark/Research/Transfer23.lean) connects the refutation to the embedded trajectories. The overlap lemma then turns these local exclusions into the two unbounded-length implications for $S_1$ above. The finite prefixes preceding the first aligned bases are handled explicitly.

**Higher values.** Once zero and one are correct, a disagreement can propagate only through a subtraction follower at a heap of true value at least two. Keep the true values clipped at two in three sliding windows. At the root, mark high positions that could still carry a discrepancy. Once every mark disappears, all later values are correct. [High.lean](IMark/Research/High.lean) proves the check sound for any property forced at low positions and inherited from both subtraction followers elsewhere. [HighBounds.lean](IMark/Research/HighBounds.lean) verifies that 60 and 73 additional steps suffice. This proves the basic bounds $2c+205$ and $2c+685$.

**Sharper first row.** A separate [612-position test](IMark/Research/Transfer14Delay.lean) concerns the **last** zero discrepancy. If it occurs at $t\ge a+327$, every one bit at $t+323$ or later is correct. If all zero discrepancies stop earlier, the previous aligned transfer applies. Two short reset words deal with small starts. In all cases the first two layers are correct at $a+c+433$, giving $c+493$ after the high positions. The additional certificate contains 186,514 binary resolutions.

## 4. What a short reset means

There are two useful meanings of reset. For a literal history reset, every possible seed leads to the same complete window. The rank-two lemma implies that any long enough resetting interval contains such a subinterval of length 36 or 28, respectively. [ResetWord.lean](IMark/Research/ResetWord.lean) supplies an executable test.

For a phase reset we identify histories giving the same future response to **every** continuation of the input. The [response equivalence](IMark/Research/ResidueFamilyResponse.lean) uses the eight four-bit histories without adjacent ones for the first row, and all eight three-bit histories for the second. In the first game three updates suffice to enforce the adjacency restriction. Histories `1001` and `0001` then have the same future behavior. The quotient has seven states. The second game has five states. [Optimality](IMark/Research/ResidueFamilyOptimal.lean) concerns arbitrary future inputs.

The [word lists](WORDS.md) are exact for the actual input $H$. A minimal reset contains no shorter contiguous reset. For the first game [search](IMark/Research/ResidueFamilyFourSearch.lean) tracks the images of the whole prefix and the same prefix with the first letter dropped, with simultaneous constraints on the true quotient rows. Once the two images agree the word cannot be minimal after any extension. Finitely many remaining candidates are either excluded by further true-quotient constraints or witnessed in the game. This gives **39 words**, of maximum length **33**.

In the second game, record the positions with $H=1$ modulo five in chronological order, and collapse consecutive equal residues. Take successive differences modulo five in this reduced sequence. A phase reset occurs exactly when a pair of successive differences is

$$
(1,1),\quad(1,3),\quad(4,2),\quad(4,4).
$$

The [phase calculation](IMark/Research/ResidueFamilyTriples.lean) applies to arbitrary inputs. The [17-position bound](IMark/Research/ResidueFamilyWindows.lean) on the span of a shortest local witness uses the real game's restrictions. Checking the remaining shapes gives **13 words**, of maximum length **17**. For instance, heaps 24,204 through 24,220 have blocking positions 24,204, 24,208, 24,218 and 24,220. After compression their residues are $4,3,0$. The differences are $4,2$.

In either row let $W(L)$ mean that each interval of $L$ updates starting at $a+v$ contains a full dictionary word. The interval may contain different words at different starts. Every full bound $c$ implies $W(c)$. Conversely $W(L)$ gives the bound $L+499$ or $2L+691$, respectively. See [Dictionaries.lean](IMark/Research/Dictionaries.lean). Whether some $L$ works is an infinite question.

## 5. Exact times and jumps

### Exact times for full numerical agreement

Write $F(a)$ for the first offset from which all legal trajectories agree forever on **every numerical value**. Let $A=\lfloor3^{79}/64\rfloor$ and $B=5\cdot2^{63}\cdot3^{92}$.

| Subtractions | $a$ | $T(a-1)$ | $T(a)$ | $F(a-1)$ | $F(a)$ |
|---|---:|---:|---:|---:|---:|
| 1, 4 | $A-219353$ | 7 | 3,694,346 | 26 | **3,694,354** |
| 2, 3 | $B-2204474$ | 11 | 3,149,506 | 16 | **3,149,508** |
| 2, 3 | $3B-2300981$ | 11 | 3,926,101 | 25 | **3,926,109** |

The three values of $F(a-1)$ and the exact comparison with the third-scale trajectory are verified in [AdjacentFull14](IMark/Research/AdjacentFull14.lean), [AdjacentFull23](IMark/Research/AdjacentFull23.lean) and [NestedFull23](IMark/Research/NestedFull23.lean). The [numerical replay](scripts/replay-full.mjs) also checks the complete profile independently.

Consequently the first uniform bound, if it exists, must be at least 3,694,354. The second must be at least 3,926,109. The [exact theorems](IMark/Extremes.lean) also distinguish the last numerical outputs. In these three examples, the bit is inverted at $m=a+T(a)-1$. Here $G(m)=0$ and $f(m)=0$ exactly when the last guessed value is nonzero. The [separate note](RAYS.md) gives the paths, dictionary gaps and a short independent replay of the outcomes.

### Earlier examples with a preserved bit

| Subtractions | Start $a$ | $T(a-1)$ | $T(a)$ | Last seed | Last possible discrepancy |
|---|---:|---:|---:|---:|---:|
| 1, 4 | 492,988,955,489,610 | 21 | 1,271,751 | 492,988,955,489,613 | 492,988,956,761,360 |
| 2, 3 | 3,837,374,544 | 3 | 1,146,440 | 3,837,374,546 | 3,838,520,983 |

At each displayed $a$, every trajectory, even with illegal seeds, satisfies

$$
[f(a+T(a)-1)=0]=[f(a+v-1)=0].
$$

The last seed position is blocked by division to zero. Starting one heap earlier therefore forces this position to be nonzero. Starting exactly at $a$ permits either value there. The [two profiles and their preceding times](IMark/Research/SparseBounds.lean) show how an extra choice at just one heap can change the waiting time.

The [sparse checker](IMark/Research/Sparse.lean) takes a directed acyclic graph of intervals. It verifies an initial true prefix and, for each distant interval, reads only previously established half and third suffixes. A short table covers every one of the $2^v$ incoming binary histories. Only after all these rows share a full window can that suffix be used as a source. At the target, group the initial histories by the last bit. The two resulting long rows disagree at the claimed endpoint and have identical windows from the next heap. The [generator](IMark/Research/SparseGenerate.lean) supplies candidate data to the kernel. The graphs have 376 and 97 cells containing 3,147,373 and 2,589,224 candidate bits, respectively, excluding the seed rows and final traces.

There is also an infinite structural result. If $a\ge v$ and $T(a)>w$ for $w=36$ or $28$, then $T(a+1)=T(a)-1$, using the usual convention at infinity. This follows by splicing with the short overlap. In particular the two earlier profiles imply [exact times throughout 1,271,716 and 1,146,413 consecutive starts](IMark/Research/SparseIntervals.lean). For starts where $T(a-1)\le w$, the backward truth tables of the recurrence restrict how the next discrepancy can arise. [SparseCuts.lean](IMark/Research/SparseCuts.lean) and [SparseBirth.lean](IMark/Research/SparseBirth.lean) use these restrictions to justify the exact all-zero-guess test of Section 2.

If no uniform bound exists, [the failure alternatives](IMark/Research/SparseTrichotomy.lean) are mutually exclusive and exhaustive. Either a first start with infinite waiting time exists and every later start has infinite waiting time too, or all times are finite and there are arbitrarily large jumps immediately following a short wait. In the latter case there are arbitrarily long descending runs of exact waiting times.

## 6. Pointwise convergence and a finite test for a fixed start

The [pointwise theorem](IMark/Research/FiveTest.lean) gives the same equivalence for both starred rows.

$$
\begin{aligned}
&\text{Every legal guess eventually agrees with the full true sequence}\\
&\qquad\Longleftrightarrow\quad
\forall N\ \exists m\ge N,\qquad 5\mid m\quad\text{and}\quad G(m)=0.
\end{aligned}
$$

Here is the structure of the proof.

1. Arbitrarily late zero resets suffice for pointwise convergence. A first one fixes the zero bits. A sufficiently later one, combined with the transfer argument, fixes the one bits. The high positions then follow. Conversely, if the all-zero guess eventually gets the zero bits right at each start, the finite shift theorem for one seed combines finitely many copies to give a late reset. See [Pointwise.lean](IMark/Research/Pointwise.lean).
2. If large multiples of five are always nonzero, choose a large multiple of five as the final seed and guess zero there. Later multiples of five cannot have division options to zero once all quotients are large. A zero forces both its subtraction successors to be nonzero. It therefore reproduces five steps later whenever the new heap has no division move to zero. The guess disagrees on an infinite progression.
3. In the other direction, a persistent disagreement must survive in every window of length $v$. Mark a pair ending at $m$ if both $m$ and $m-(3-u)$ have true value zero. Local certificates for [the first](IMark/Research/Transfer14Phase.lean) and [second](IMark/Research/RankLift.lean) rows force these pairs to recur with bounded separation. Their classes are $2m-2$ and $m+2$ modulo five respectively. Lift the latest class to an integer walk $X$, taking balanced increments.
4. The local rules bound increments by one and make the nearest multiples of five to $2X(n)+X(\lfloor n/2\rfloor)$ and $2X(n)-X(\lfloor n/3\rfloor)$ constant on the controlled interval. The [integer lift](IMark/Research/RankLiftInteger.lean) shows that a translation by a multiple of five gives a walk $Y$ satisfying

$$
|2Y(n)+Y(\lfloor n/2\rfloor)|\le2,\qquad
|2Y(n)-Y(\lfloor n/3\rfloor)|\le2.
$$

A deviation of magnitude at least two keeps its sign on division by three or four and reverses it on division by two. The elementary [scale argument](IMark/Research/PhaseScale.lean) finds two close products of powers of two and three with opposite parities of the exponent of two. After scaling down, a large deviation would give opposite signs of magnitude at least two at the same or adjacent indices. This is impossible. With $|Y|\le1$, no marked pair contains a multiple of five. The checked isolation rule then excludes **every** sufficiently late zero on a multiple of five.

A sharper [finite argument](IMark/Research/RankLiftFast.lean) bounds the size of a deviation by comparing multiplication by nine followed by division by eight with the original scale. Once the size is at most two, a further local check excludes the extreme phases. If the separation lasts long enough, all multiples of five must be nonzero in a whole test interval. The [predecessor theorem](IMark/Research/PredecessorBounds.lean) proves that, for each $N$, existence of a zero on a multiple of five at or after $N$ is already witnessed in the inclusive interval $[N,U(N)]$, where

| Game | $U(N)$, using truncated subtraction on natural numbers |
|---|---|
| $\{1,4\}$ | $\max(669,108(N-1)+525)$ |
| $\{2,3\}$ | $\max(953,24(N-1)+665)$ |

Thus one empty test interval forces permanent absence after $N$. At a suitably later start this supplies a persistent alternative to true play. The rank-two bound forces any trajectory still disagreeing with truth past that point to follow this alternative. This last argument is formalized in [Stop.lean](IMark/Research/Stop.lean).

### Explicit one-heap test

For each fixed trajectory started at $a$, set

$$
C_{14}(a)=2{,}754{,}990{,}144a+275{,}548{,}619{,}849,\qquad
C_{23}(a)=17{,}006{,}112a+1{,}711{,}635{,}253.
$$

Take $m$ to be the first multiple of five at or above the corresponding $C(a)$. Then

$$
\left(\exists t\ \forall n\ge t,\quad f(n)=0\ \Longleftrightarrow\ G(n)=0\right)
\quad\Longleftrightarrow\quad
\left(f(m)=0\ \Longleftrightarrow\ G(m)=0\right).
$$

If the test passes, agreement on the zero bit holds at **every** heap from $C(a)$ onwards. If it fails, the guess is zero and the true value is nonzero at **every multiple of five** from $C(a)$ onwards. These are absolute heap indices. The bounds are large and refer to the position examined. The theorem makes no promise that a naive evaluation at that heap is fast.

[LinearStop.lean](IMark/Research/LinearStop.lean) also proves that if the two equivalent pointwise conditions hold, then full agreement from start $a$ is guaranteed at every heap

$$
n\ \ge\ C\big(C(a+v)+555\big)+675.
$$

This is affine in $a$. Determining whether the dependence on $a$ can be removed is precisely the remaining uniform question.

## 7. The outcomes themselves are aperiodic

For both games, on **any** closed interval $[a,b]$ where the outcome word has a positive period $p$,

$$
b < 3a+7p+12.
$$

First, [matching the quotient windows](IMark/Research/Matching.lean) shows that a longer periodic interval forces the standard pattern $Z(m)=[m\bmod 5\in\{u,v\}]$ on the interval, then on the entire tail. The proof aligns three subintervals near a multiple of $6p$, its half and its third. After the initial few offsets, induction determines each subsequent zero bit.

Second, [Later14](IMark/Research/Later14.lean) and [Later23](IMark/Research/Later23.lean) exclude that tail. In the first game every $[N,6N)$ with $N\ge73$ contains a true zero of residue $0,3$ or $5$ modulo ten. In the second game the corresponding threshold is 65 and the residues are $0,5,9$. The local proofs split into arithmetic cases and force a later exceptional zero. No ultimate period survives.

This is about the win/loss projection. Aperiodicity of the complete Grundy sequence alone would leave open the possibility of a periodic projection. A finite Morse–Hedlund argument in [Stars.diverse](IMark/Stars.lean) shows that at least $L+1$ distinct length-$L$ outcome words start in $[s,3s+7L+12]$ for every $s,L$.

## 8. Paths that transmit a single bit

In either game, a path from $s\ge v-1$ to $t$ transmits a guessed zero placed at the last seed $s$ to a forced zero at $t$. Only paths ending at **true nonzeros** witness an error. The existence of such paths of arbitrarily large span $t-s$ is equivalent to the failure of uniform convergence. The edges differ between the games.

### Subtractions 1 and 4

For $1\le t-s\le57$, try all eight binary histories ending in a zero-valued heap at $s$ and read $H(s+1),\ldots,H(t)$. Draw an edge if all eight trials force the zero bit at $t$. Transitivity is immediate. The [backward search](IMark/Research/Turns14Check.lean) and [ancestry proof](IMark/Research/Turns14.lean) show why these short edges suffice to trace a late error back to the vicinity of its seed.

Let $h(t)$ be four plus the maximum span of a path from some $s\ge3$ to a true nonzero $t$, with zero for the empty set. A [uniform bound](IMark/Research/Turns14Height.lean) $c$ implies $h(t)\le c$ everywhere. A cap $h(t)\le c$ gives full convergence by $c+562$. At $t=492{,}988{,}956{,}761{,}360$ the [earliest possible source](IMark/Research/Turns14Example.lean) is $492{,}988{,}955{,}489{,}613$ and the score is exactly $1{,}271{,}751$.

An [exact version](IMark/Research/Turns14Exact.lean) admits a short initial piece of the all-zero guess using at most 65 blocking letters before applying the edges. It also checks for a final missed zero one or four steps beyond an extra zero. The resulting `finalScore` is at most $c$ everywhere if and only if $S_0(c)$ holds.

### Subtractions 2 and 3

Write $H$ for the true zero blocker. In [Turns.lean](IMark/Research/Turns.lean), expanding two levels of the Boolean recurrence for subtractions 2 and 3 gives, after warm-up,

$$
P(t)=\neg H(t)\land\big(P(t-5)
  \lor (H(t-2)\land H(t-3))
  \lor (H(t-3)\land P(t-4))
  \lor (H(t-2)\land P(t-6))\big).
$$

The omitted product $P(t-4)\land P(t-6)$ is impossible because those positions differ by two. In the directed graph on heap indices, every destination must have $H(t)=0$. From $s$ one may go to $s+5$ freely, to $s+4$ if $H(s+1)=1$, or to $s+6$ if $H(s+4)=1$.

[Rank.Turns.no_bound_iff_paths23](IMark/Research/TurnsGame.lean) says that **no uniform bound exists exactly when there are paths of arbitrarily large span starting at $s\ge2$ and ending at a true nonzero position**. Any single such path from $s$ to $t$ forces $c\ge t-s+3$. The start itself can be a blocker, since a seed there may still be assigned zero. This distinction matters for the million-step example.

The [exact score](IMark/Research/TurnsExact.lean) accounts for a possible final error of the opposite sign. Let $h(t)$ be the largest $t-s+3$ among paths to a true nonzero $t$ from $s\ge2$, with zero for an empty set. At a true zero $t$, also allow $h(t-d)+d$ for $d\in\{2,3\}$ whenever $t\ge d$ and $h(t-d)>0$. Call the resulting maximum $J(t)$. Then $S_0(c)$ holds **if and only if** $J(t)\le c$ at every heap. [The million-step example](IMark/Research/TurnsExample.lean) gives a path from $3{,}837{,}374{,}546$ to $3{,}838{,}520{,}983$ and proves this is the earliest possible source $s\ge2$ at that destination. The score there is exactly $1{,}146{,}440$.

## 9. Further tests on the true outcome word

These are **pointwise** tests. They separate eventual permanent disagreement from arbitrarily long finite waits.

* In the first game let $A(k)$ count true zeros in $[5k-1,15k-1)$ for $k\ge1$. [Balance](IMark/Research/Transfer14Balance.lean) proves pointwise convergence exactly when $A(k+1)<A(k)+4$ for arbitrarily large $k$. In fact failure is equivalent to an eventual identity $A(k)=4k-2r$ for some fixed integer $r>0$. If $n\ge252$ and $5n$ is zero but $5n-5$ is nonzero, at least one of the 30 tests at $k=\lfloor n/d\rfloor+j$, with $d\in\{3,6,9,12,18,36\}$ and $-2\le j\le2$, has the strict inequality.
* In the second game count the zeros in the five heaps $[5n-1,5n+3]$. [RaySupport](IMark/Research/RaySupport.lean) proves pointwise convergence exactly when this count is less than two for arbitrarily large $n$ **outside** the residues $26,0,1,2,4,6$ modulo 27. A zero at $5m$ with $m\ge1440$ forces such a witness between $\lfloor m/72\rfloor-20$ and $6m+7$.
* A [second count test](IMark/Research/RayBalance.lean) for the second game uses the same $A(k)$ as the first, now counting zeros under subtractions 2 and 3. Pointwise convergence is equivalent to arbitrarily late $k$ with $k\bmod9\ge3$ and $A(k+1)<A(k)+4$. One can additionally demand two zeros in $[5k-1,5k+3]$. Indeed a zero at $5m$ for $m\ge8640$ forces a witness between $\lfloor m/432\rfloor-3$ and $m+3$.
* In either game a last true zero $L$ divisible by five, **if it exists**, makes $3L$ the last division blocker divisible by five. The [frontier theorem](IMark/Research/SparseFrontier.lean) locates the first start with a permanent split by scanning short reset tests up to $3L+1-v$. From each later start the surviving zero histories belong to just two classes. [RayAutomatic](IMark/Research/RayAutomatic.lean) proves that under this same hypothesis the outcome word is automatic exactly in bases $3^k$ with $k\ge1$. No such $L$ has been established.

## 10. Distribution across scales

Let $P=\{m:G(5m)=0\}$. For either starred game there is a [dichotomy](TERNARY.md). If $P$ is infinite, the limit points of $m/3^k$ for $m\in P$ and $k\to\infty$ contain a nondegenerate interval. In particular an infinite set of isolated ternary rays with only finitely many distinct significand limits would be impossible. The proof uses [17 or 28 dyadic projections](IMark/Research/TernaryStars.lean), the exact alignment of a first occurrence in the first game, and a five-level exclusion with a separate propagation argument in the second.

The [automaticity consequence](IMark/Research/TernaryAutomatic.lean) is quantitative. Under ternary automaticity of the outcome, infinitely many hits force positive lower density among the multiples of five. Neither automaticity nor an infinite set of hits is assumed in the dichotomy.

There are additional necessary conditions for **uniform** convergence. Use the count $A(n)$ of Section 9 for each game.

* For subtractions 1 and 4 suppose $c$ is a uniform bound. Put $s=\lfloor(\max(80,\lfloor(c+1)/5\rfloor)+11)/6\rfloor$. For every $n\ge8$ there are $d\mid5184$ and $dn-4\le k\le d(n+4s)+2$ with $A(k+1)<A(k)+4$. See [Cover.slow](IMark/Research/Transfer14CoverSlow.lean).
* For subtractions 2 and 3 call $m$ a hit here if $m\bmod9\ge3$, the departing block contains two zeros and $A(m+1)<A(m)+4$. If $c$ is a uniform bound and $4^k>c+35$, every $t>0$ admits a hit $dt+s$ with $36\mid d\mid6^{4k+7}$ and $s\in\{-4,-3,-2,-1,3\}$. For each $w>0$ the number of these hits below $N$ whose residue modulo $36w$ belongs to the same five classes is at least $2\lfloor N/(6w\,6^{4k+7})\rfloor$. See [RayGrid.cover](IMark/Research/RayGrid.lean) and [RayGrid.lower_density](IMark/Research/RayGridDensity.lean).

## 11. Logarithmic growth or a log-square lower bound

Let $A(N)$ count the true zeros in $[0,N)$ and put $L(N)=2N+7-5A(N)$. The 7 is a boundary correction. The [slope dichotomy](IMark/Research/OutcomeSlope.lean) gives two mutually exclusive alternatives in each game.

* Under pointwise convergence, $L(N)/\log_3 N\to+\infty$.
* Under pointwise failure, $L(N)=p\log_3 N+O(1)$. In the first game $p$ is a multiple of 10 at least 1000. In the second game it is a multiple of 5 at least 1500. These are constraints on an eventual coefficient, with no assertion that every such value is attainable.

The [quantitative dichotomy](IMark/Research/Cascade.lean) strengthens the first case. Pointwise convergence is equivalent to the following count estimate at *all* scales. Use $C=903$ for subtractions 1 and 4 or $C=1749$ for subtractions 2 and 3.

$$
\forall k\ge 1,\qquad N\ge 3^{Ck}\quad\Longrightarrow\quad k^2+5A(N)\le 2N+7.
$$

It suffices, in the other direction, to have a fixed positive integer $d$ and arbitrarily large $k$ with $L(N)\ge k^2$ at some $N\le 3^{dk}$. The distinction between these two sets of quantifiers is formalized in `pointwise_iff_peaks`. Under pointwise convergence, each $[Y,3457Y)$ with $Y\ge H3^{(C-28)k}$ contains $k$ losses outside the ordinary pair of residue classes, pairwise separated by at least $H$. See [the finite dichotomy for game one](IMark/Research/Cascade14.lean), [the corresponding quadratic budget for game two](IMark/Research/Cascade23Quadratic.lean), the [separation argument](IMark/Research/CascadeLift.lean) and [phase amplification](IMark/Research/CascadeAmplify.lean). The [proof guide](CASCADE.md) explains where each constant enters.

Equivalently, pointwise convergence holds exactly when $4n-5\#\{m\in[n,3n):G(m)=0\}$ is unbounded above. Even testing $[dn-s,3dn-s)$ at every sufficiently large integer $n$ works for any fixed $d\ge1$ and $0\le s\le d$, with $4dn$ as the reference. See [OutcomeDichotomy](IMark/Research/OutcomeDichotomy.lean).

**Unconditional estimates.** For all $N\ge243$ one has $5A(N)+10\lfloor\log_3N\rfloor\le2N$ in both games. With an additive constant, [the coefficient of the logarithm](IMark/Research/RayMinimum.lean) rises to 1000 and 1500 respectively. A hundred genuine extra zeros in an interval of ratio 1.04 force disjoint representatives in every eventual ternary classification. A nonterminal representative in the second game can also be charged its successor at ratio four. This is why the second coefficient uses three units per representative. [The proof](HUNDRED.md) explains the sample certificates, both branches and the [explicit estimate](IMark/Research/RayWindow.lean). Under pointwise convergence, [a window estimate](IMark/Research/CascadeWindow.lean) also forces losses of order at least $\log M$ within every interval $[M,M+w)$ with $w\ge41484M$ for sufficiently large $M$.

**A finite test per slope ceiling.** Fix a nonnegative integer $p$. Use $(d,s)=(879,1)$ or $(1725,6)$ and any $n\ge 3^{d(10p+8)+3002}$. Let $Z$ be the number of zeros on $[120n-s,120\cdot3^{10}n-s)$ and $w$ its length. For every $q\le p$, [the same count](IMark/Research/RaySlopeSingle.lean) satisfies $2w-5Z=10q$ exactly when $q$ is the finite slope. The alternative $2w-5Z>10p$ excludes all those candidates. This does not bound the possible slope from above. [The Chinese note](SLOPES.md) gives executable filters, explicit additive constants and window bounds.

The finite slope follows by telescoping the two exact counts from the sparse classification on aligned multiplicative intervals. For the converse call a zero **extra** if its heap is outside the residues $u,v$ modulo 5. [Transport](IMark/Research/OutcomeTransport.lean) sends any sufficiently large extra zero $x$ to an extra zero $y\in[Y,3457Y)$ for each $Y\ge x$. There are $0\le w\le7$ and $j\ge0$ with $\lvert 2^w y-3^j x\rvert\le E3^j$, where $E=78{,}732\cdot52{,}388{,}480$. No convergence assumption is needed. A finite potential on the eight states and thirty residues yields a scored transition or a shift by thirty. A [second check](IMark/Research/Transfer14FrontAdvance.lean) eliminates the shift alternative after a bounded number of attempts. The [iteration](IMark/Research/Transfer14Iterate.lean) controls the net exponent and the accumulated error.

If the game converges pointwise, the ternary interval theorem yields as many separated directions as desired among the centre zeros. Taking a common $Y$ for finitely many sufficiently late representatives and applying transport forces the number of extra zeros in $[Y,3457Y)$ to grow without bound as $Y$ grows. See [the simultaneous statement](IMark/Research/TernaryShell.lean) and [the count](IMark/Research/TernaryShellCount.lean). A logarithmic bound on a subsequence of prefixes would give [simultaneously small losses on two selected scales](IMark/Research/GrowthLocal.lean). Local [phase rigidity](IMark/Research/PhaseDensity.lean) would then bound the number of extra zeros on arbitrarily late intervals of that same ratio. This proves the converse. The [Chinese note](COUNTS.md) details the argument.

The [common-scale version](IMark/Research/OutcomeCommon.lean) permits any finite colouring of the extra zeros. Under pointwise convergence some colour has simultaneous hits in all ternary cells of a fixed interval, at any chosen resolution. For each resolution the good exponents have bounded gaps on arbitrarily long stretches. The gap bound can be chosen independently of the resolution. See [CommonScales](IMark/Research/TernaryCommon.lean) for the exact quantifiers.

The set of extra zeros also satisfies a [base classification](IMark/Research/GrowthStars.lean). In every integer base $b>1$ that is not a power of three, its base-$b$ limit points unconditionally contain a nondegenerate interval. In a power-of-three base this is equivalent to pointwise convergence. The [definition](IMark/Research/GrowthScale.lean) uses exact integer inequalities. If **any** finite automaton recognizes the true zeros in some integer base, the set of losing multiples of five is either finite or has positive lower density among those multiples. Finiteness could occur only for a power-of-three base.

## 12. Further consequences for the two games

**Error frequency.** For a fixed trajectory obeying the update rule let $E(A,N)$ count disagreements with the true zero bit in $[A,A+N)$. Either agreement is eventual, or for some constant $C$ depending on the trajectory,

$$
 |10E(A,N)-7N|\le C(k+1)\qquad (N\le 3^k)
$$

at every location $A$. In the second case the guessed zero count obeys the same estimate with 3 in place of 7. Thus an outcome error rate of one half or less on arbitrarily long intervals suffices for eventual agreement. The [error-frequency theorem](IMark/Research/WrongDensity.lean) uses a [local description](IMark/Research/WrongPattern.lean) of the two disjoint zero patterns on a late tail.

**Consecutive losing multiples.** Given $n\ge52$ with $G(5n)=0$, there exist $d\in\{1,2,3,4,6\}$ and $m$ within four of $\lfloor n/d\rfloor$ such that $G(5m)=G(5m+5)=0$. In particular [pointwise convergence is equivalent to arbitrarily late pairs](IMark/Research/Transfer14FrontTrain.lean). This conclusion does not require an automaton or a density assumption.

**Residues.** Pointwise convergence is also equivalent to arbitrarily late zeros in **each** residue class modulo five. In game one mark pairs of zeros two heaps apart, and in game two mark adjacent pairs. One can require each residue to occur in these pairs arbitrarily late. In the [integer walk](IMark/Research/PhaseConfinement.lean) tracking changes of the latest pair modulo five, failure is equivalent to confinement on a tail to three consecutive integers. Each increment uses the representative between $-2$ and $2$.

**Short local periods.** If $\gcd(p,6)=1$ and $[a,b]$ has outcome period $p$ with $b\ge a+4p+v+4$, then $5\mid p$ and the entire segment uses just one fixed pair of zero residues modulo five. For such $p$ with $5\nmid p$, every length-$N$ interval contains at least $\lfloor N/(3p+v+5)\rfloor$ indices $n$ with $Z(n)\ne Z(n+p)$. See [UnitPeriod](IMark/Research/UnitPeriod.lean).

**Complexity.** If pointwise convergence fails, for all $L$ the number of distinct length-$L$ blocks of numerical values is at least $L^2/540^2$. The full sequence is then nonautomatic in every integer base greater than one, although its zero bit is automatic in exactly the powers of three. Even a finite automaton separating numerical values 1 and 2 at multiples of five would imply positive lower density of the losing multiples among those multiples and pointwise convergence. See [GrowthRich](IMark/Research/GrowthRich.lean) and the [block construction](IMark/Research/GrowthComplexity.lean).

**Necessary distributions under a uniform bound.** Assume a bound $c$ exists and put $R=\lfloor(c-v)/5\rfloor+1$. The lower density of $m$ with $G(5m)=0$ is at least $3/(7R)$ by [iterated counting](IMark/Research/UniformMultiples.lean). For any fixed finite list of positive integer inputs $X_i(m)$ and finite colourings of the choices, there are fixed multipliers $d_i=2^{s_i}3^{t_i}$ from one finite rectangle such that $G(d_i X_i(m))=0$ simultaneously, with a fixed colour for each $i$, on a set of $m$ with bounded gaps on arbitrarily long stretches and the common-scale property. The [quantifiers](IMark/Research/UniformFamilies.lean) allow the colour to depend on $i,m,d_i$.

There is also a local conclusion for **starts** of zero runs. For every $A$ and residue $r$ modulo five one can find $x=dn$ in $[A,A+1134(c+1000)]$ with $x\equiv r\bmod 5$, $n\ge10$, $G(n)=0$ and $G(n-5),G(n-10)\ne0$. Here $d$ belongs to a fixed list of twenty products of twos and threes, all at most 162. Taking $r=0$ gives a positive lower density of such starts on multiples of five. See [the first game](IMark/Research/FirstGrid14.lean) and [the second](IMark/Research/FirstGridDensity23.lean).

## 13. Congruences and long repeated blocks

**Thirty and triples.** The [thirty theorem](IMark/Research/Thirty.lean) replaces the step five in the pointwise test by 10, 15 or 30. For each of the four choices of $d$, pointwise convergence is equivalent both to infinitely many $m$ with $G(dm)=0$ and to ternary interior for those $m$. The [triple theorem](IMark/Research/TripleInterior.lean) gives the same alternatives for $m$ with $G(5m)=G(5m+5)=G(5m+10)=0$. Under a uniform bound, let $W=2{,}660{,}000(\lfloor(c-v)/5\rfloor+1)$. For $0\le m<N$ there are at least $\lfloor N/W\rfloor$ triple starts and at least $\lfloor 6N/W\rfloor$ occurrences of $G(30m)=0$. See [the proof in Chinese](MARKS.md) and [the counting argument](IMark/Research/TripleBands.lean).

**Detecting the starting parity.** In game two suppose equal blocks of $L+248$ outcome bits begin at $a,b\ge9000$ of opposite parity. The middle $L+5$ positions beginning at $a+123$ have the ordinary pair of zero residues modulo five for some phase. Consequently a uniform bound $c$ would force every late word of length $c+279$ to determine the parity of its start. This holds even when the shift is longer than the word itself. In this case any automaton recognizing zeros in an odd base must keep different states after positive prefixes of different parity, even after any common suffix. See [Twin23](IMark/Research/Twin23.lean) and [Twin23Digits](IMark/Research/Twin23Digits.lean).

**Other periods.** For both games a period $p$ with $6\nmid p$ on $[a,b]$ and $a+217p+432\le b$ forces $5\mid p$ and the same two-residue pattern on the entire interval. When $5\nmid p$ this gives at least $\lfloor N/(216p+433)\rfloor$ disagreements with the shift by $p$ on each length-$N$ block. See [PeriodCopy](IMark/Research/PeriodCopyShift.lean). The earlier bound for $\gcd(p,6)=1$ is sharper in that case.

**Eight rows.** For each $d\in\{1,2,3,4,6,9,12,18\}$ choose a residue $r_d$ modulo five. Assume $G(m)=0$ whenever $A\le dm\le B$ and $m\equiv r_d\bmod5$. There is no compatibility requirement between the chosen residues. Under a uniform bound $c$, [LaneGrid](IMark/Research/LaneGrid.lean) proves $B<A+6(\max(1560,c+22)+1)$. Thus finding arbitrarily long such configurations would suffice for a negative answer.

## 14. Equivalent tests for unbounded weight

The [offset weight](FAMILIES.md#4-additional-tests-for-the-two-open-questions) is one sufficient obstruction to uniform convergence. Here are equivalent ways to make that weight unbounded. For a positive integer $x$, form an $N$ by $N$ array at the heaps $y=2^i3^j x$, $0\le i,j<N$. In each test the side $N$ can be arbitrarily large and $x$ may depend on it.

* [Ten heaps](IMark/Research/GrowthSquare.lean). Every cell has four zeros in $[y,y+10)$.
* [Mean version](IMark/Research/GrowthMean.lean). The average of those counts can be arbitrarily close to four on arbitrarily large squares. If a bound $c$ exists and $c+44\le15\cdot2^k$, the total shortfall from $4N^2$ is at least $\lfloor N/(k+6)\rfloor^2$ for every $x,N$.
* [One fixed offset](IMark/Research/GrowthSamples.lean). Every cell has $G(y+u)=0$. The same criterion works with $v$ in place of $u$ or if either one is allowed separately in each cell.
* [Whole intervals](IMark/Research/GrowthSamples.lean). For each fixed $L$ one can require at every cell and every $0\le t\le L$ that $G(y+t)=0$ exactly for $t\bmod 5\in\{u,v\}$.

These tests all have the same truth value. It has not been established that any of them holds for the actual games. If one does hold then the full numerical block count is at least $L^2/540^2$ for every length $L$, and the numerical word is nonautomatic in all integer bases greater than one. See the [transfer to arbitrary floor quotients](IMark/Research/GrowthBox.lean) and [the quantitative complexity bound](IMark/Research/GrowthWeight.lean).

## 15. Uniform tests by outcome accuracy

Write $E(a,m)$ for the number of wrong zero bits among the first $m$ heaps of a legal trajectory, counting the $v$ free entries. Let $(W,K)$ be $(108,55)$ or $(36,19)$. The following three statements are equivalent for either row and any fixed cutoff $A$.

1. There is a uniform bound for the full numerical game.
2. There is a common $N$ such that for every $a\ge A$ and every legal guess, some $1\le m\le N$ satisfies $2E(a,m)\le m$.
3. The same assertion holds with $WE(a,m)<Km$.

Removing the common upper bound on $m$ in either test gives exactly pointwise convergence. Negating the third statement shows that absence of a uniform bound is equivalent to arbitrarily late legal trials that miss at least $K/W$ of the outcomes on **every** prefix up to any prescribed length. See [AdaptiveAccuracy](IMark/Research/AdaptiveAccuracy.lean) and the [Chinese proof guide](ACCURACY.md).

The [local test](IMark/Research/SplitCount.lean) compares any two trajectories using the same true division values. For a multiple $b$ of $W$ with $b\ge108$ and $a+v\le b$, take the length-$W$ block at $s=b+81$ or $s=b+19$. At most $K-1$ disagreements force permanent outcome agreement from $s+W$. The [comparison model](IMark/Research/SplitCountModel.lean) combines the recurrence, a disagreement in each preceding complete history and a binary counter. The resulting implications use the two checked resolution proofs.

Restarting the **same trajectory** after each successful prefix allows the strict improvements $Km-WE$ to be added. After $K(W-K)+1$ successes the accumulated improvement exceeds that possible on the last incomplete block of a still-separated pair. For half accuracy, stop instead at the first crossing of 22,221 or 3,763 heaps. This gives numerical bounds $N+22713$ and $2N+8209$ at $A=0$. Separate [fixed-prefix and aligned-window tests](IMark/Research/SplitCount.lean) use only the all-zero guess.

## 16. Extreme densities and numerical frequencies

For $Z(a,N)$ the number of true zeros in $[a,a+N)$, both games satisfy

$$
3N\le10Z(a,N)+144,\qquad 5Z(a,N)\le2N+6.
$$

Given a uniform bound $c$ and $L=\lceil c/72\rceil$, [Floor14](IMark/Research/Floor14.lean) and [Floor23](IMark/Research/Floor23.lean) give

$$
6N+\lfloor\max(N-144,0)/(72L)\rfloor\le20Z(a,N)+615.
$$

The proof assigns a bounded potential to 72-heap cuts. Equality in a strengthened comparison transports an alternative history that disagrees with truth. This cannot persist for $L$ consecutive comparisons under the uniform hypothesis.

The lower endpoint $3/10$ can be approached on arbitrarily long intervals if and only if arbitrarily many consecutive [30-heap tiles](IMark/Research/TilesClause.lean) occur from a multiple of six. All six offsets divisible by five are zero. In game one add offset 13 and one from each of $\{3,7\}$ and $\{22,23\}$. In game two add 19, 29 and one of $\{9,11\}$. Only these nine offsets in a tile are zero. A [half-scale consequence](IMark/Research/HalfTiles.lean) couples arbitrarily long intervals of density exactly $3/10$ starting at $2x$ to intervals starting at $x$ with at least 276 or 282 zeros per aligned 720 heaps. See the [detailed count statements](COUNTS.md).

If pointwise convergence fails, [GrowthFrequency](IMark/Research/GrowthFrequency.lean) fixes the frequencies of values 0, 1, 2 and all higher values at $24/60,19/60,17/60,0$. In every interval of $N\le2^k$ heaps the absolute count errors are $O((k+1)^2)$ uniformly in its location, with $O(k+1)$ for 0 and 4. Under a uniform bound, values at least three instead have [positive lower density](IMark/Research/GrowthColour.lean). Unbounded weight is equivalent to [arbitrarily large smooth squares](IMark/Research/GrowthThree.lean) with every value at distance at most 28 from every cell at most two. In that case any fixed radius can replace 28 in the construction.

## 17. Additional restrictions on the actual word

**Multiples of sixty.** For every $d$ with $5\mid d\mid60$, pointwise convergence is equivalent to both arbitrarily late zeros on multiples of $d$ and ternary interior for the corresponding multipliers. The [local transfer](IMark/Research/SparseTwelve.lean) sends $G(30x)=0$, $x\ge9504$, to $G(60y)=0$ with $1\le d\le2592$ and $\lvert3x-dy\rvert\le4536$. The [prefix counts](IMark/Research/SparseTwelveDensity.lean) and [five consecutive hits](IMark/Research/Transfer14FrontFive.lean) are described in [MARKS](MARKS.md).

**Reading the start.** Assuming a uniform bound $c$, each word of $c+311$ consecutive outcomes starting at $a\ge200000$ determines $a\bmod6$ in either game. Thus any shift $p$ not divisible by six gives at least $\lfloor N/(c+311)\rfloor$ mismatches on the next $N$ comparisons. See [TwinSix](IMark/Research/TwinSix.lean).

**Missing residues.** Under the same hypothesis let $D=c+257$ or $c+73$. For every residue $r$, every length-$D$ interval has a zero in the pair $r\pm(3-u)$ modulo five. For every prescribed two residues there are at least $\lfloor N/D\rfloor$ zeros outside them in every interval of length $N$. See [FlankCounts](IMark/Research/FlankCounts.lean). The eight-row obstruction of Section 13 can be reduced to just $d=1,2,3$ with arbitrary projected residues. In this case [FlankTriple](IMark/Research/FlankTriple.lean) gives $B<A+6c+1542$ or $B<A+6c+900$. A [one-directional version](IMark/Research/OddMassBound.lean) for the second game uses a different hypothesis on a chain of scales related by powers of three.

**Aligned centres.** For $6^k\mid n$ and $w(n)+2\le2^{k+1}$, [the exact projected cost](IMark/Research/SparseAligned.lean) $2w(n)+2$ is the minimum of $2^i(3^j+1)$ over $n=2^i3^j y$ with $i+j\le k$ and $G(y)=0$. For every fixed positive $T$, sub-square-root growth $w(n)=o(\sqrt n)$ implies arbitrarily large $i,j$ simultaneously with $G(T2^i3^j)=0$. In particular [uniform convergence implies this growth condition, which implies pointwise convergence](IMark/Research/SparseAlignedBridge.lean). Uniform bounds restricted to starts of weight zero or of weight one already suffice for uniformity. See [the exact examples](RAYS.md#starting-exactly-at-the-anchors).

**Neighbours for the second game.** For positive $x$ divisible by $6^k$, suppose all $x/(2^i3^j)$ with $i+j\le k$ have a zero one step to their right. Existence of such triangles of arbitrary depth is equivalent to [simultaneous copies of arbitrarily long opening words](IMark/Research/Neighbours23Square.lean) at the positive offsets after the cells of smooth squares. It would imply [pointwise convergence](IMark/Research/Neighbours23Return.lean). With both subtraction followers nonzero throughout a square, [a dichotomy](IMark/Research/Neighbours23Reduce.lean) yields either triangles with left hits or a mixture with isolated left rows. The latter yields [repeated right words with different centre bits](IMark/Research/Neighbours23Horizontal.lean). These are implications about configurations whose unlimited occurrence is open here.

## 18. One comparison at a single delay

Fix **one** of the following comparisons for the entire game. Use $X_a$ for the legal all-zero initialization, $Y_a$ for the all-one initialization, and $m=a+d$. At each start $a\ge v$, compare $[X_a(m)=0]$ with one of

$$
[G(m)=0],\qquad [Y_a(m)=0],\qquad [X_{a+1}(m)=0].
$$

For each fixed choice, existence of a full numerical uniform bound is equivalent to existence of **one** $d\ge36$ for which every comparison succeeds. The third choice queries the next restart at delay $d-1$. A successful test at every start gives a bound of $d+697$ or $2d+1093$ respectively. The [one-bit criterion](IMark/Research/OneBit.lean) differs from the permanent tail comparison in Section 2. Its conclusion has explicit slack and the tests use only one observation per start.

If $b\ge108$ is a multiple of 36 and $a+v\le b$, sixty consecutive successes from $b$ with the same test and delay imply that every trajectory at $a$ gives the correct outcome from $b+36\lfloor d/36\rfloor+96$ on. Existence of arbitrarily late such groups with no restriction on their delays beyond $d\ge36$ is equivalent to pointwise convergence. For the uniform question, [the negative answer](IMark/Research/OneBitIntervals.lean) is equivalent to the following. For every $A,N,T$ there is a common interval of $72N$ starts beginning at a multiple of 36 at least $A$. Each mode at each delay $36\le d\le T$ fails at least $N$ times there.

The [factorization](IMark/Research/OneBitFilter.lean) separates a pair of short initial histories from the times at which two reference trajectories differ. Both reference traces must follow the binary recurrence driven by the same true division inputs from a start at or before $a+1$, with arbitrary initial bits. Once the rank has dropped to two, a late mismatch between the tested predictions occurs exactly when they differ somewhere at delays 36 through 39 and the two reference trajectories disagree at the queried heap. The reference pair must still disagree at some heap at least 36 steps from the restart. This heap can be before or after the query.

Using $A,B$ from [the long examples](RAYS.md), the following are the **first** delays at least 36 with sixty successful starts, for each specified block and mode. These are finite-block thresholds. A single success need not persist at larger delays.

| First start of the block | Truth | All ones | Next start |
|---|---:|---:|---:|
| $A-219353+12$ | 3,694,316 | 3,694,333 | 3,694,326 |
| $B-2204474+14$ | 3,149,487 | 3,149,492 | 3,149,489 |
| $3B-2300981+5$ | 3,926,096 | 3,926,095 | 3,926,094 |

[Exact theorem](IMark/Research/OneBitTimes.lean) · [Proof guide](ONEBIT.md) · [Separate replay](scripts/replay-rays.mjs)

## 19. Winning positions on one progression

For the first game, fix any $h$ in $\{1,4,6,11,16,19,21,24,29\}$. For the second, take either 17 or 23. Then pointwise convergence is equivalent to **infinitely many winning heaps** $30n+h$. Each individual choice suffices. For each listed residue modulo 30 there is a bounded version with a specified finite search interval for every requested minimum index. The progression $10n+1$ also suffices in the first game. The subprogression $30n+1$ gives a finite interval for it by multiplying the subprogression indices by three.

Under a uniform bound, the winning heaps in each listed progression have positive lower density relative to the progression. This follows by bounding how many centre windows can be charged to a single winner. The constants and [progression tables](COLUMNS.md) are explicit. See the proofs for [subtractions 1 and 4](IMark/Research/Column14Density.lean) and [subtractions 2 and 3](IMark/Research/Sample30Density.lean).

## 20. Multiplicative chains and high scores

**A chain in the second game.** For each $N$, ask for $x>0$ such that the heaps immediately to either side of every $6^j x$, $0\le j\le N$, are both winning. Such chains of arbitrary length are equivalent to unbounded weight, a sufficient obstruction to a uniform bound. One can instead require two losses at offsets $-3,-2$ or at $+2,+3$. A chain of $i+j+2$ vertices with winning neighbours forces

$$
c\ \ge\ 5\left\lfloor\frac{3\min(2^i,3^j)-2}{2}\right\rfloor+3
$$

for every full bound $c$. [Interpolation](IMark/Research/GrowthLadder23.lean) between $m$ and $6m$ fills a triangular region by repeated doubling. A [variable-ratio version](IMark/Research/GrowthPath23.lean) permits factors 6 and 12, with an additional test for 24. It is unknown here whether the game admits arbitrarily long such chains.

**Both games.** The [high-score theorem](IMark/Research/GrowthRough.lean) identifies four equivalent properties. The sets in the first three are all defined using the actual numerical values.

1. The set $H=\{n:G(n)\ge3\}$ has positive lower density.
2. The subset of $H$ excluding multiples of six with $n/6\in H$ has positive lower density.
3. The subset $R$ of $H$ with at least one nonzero subtraction follower has positive lower density.
4. The upper limit of the proportion of losing heaps in prefixes is strictly less than $2/5$.

Counting $R$ also gives an exact pointwise test. Pointwise convergence is equivalent to the count below $3^k$, divided by $k+1$, tending to infinity. Pointwise failure is equivalent to a common cap on the number of elements of $R$ in all sufficiently late intervals $[n,3n)$.

## 21. General finite rules

For finite nonempty positive subtractions and any finite list of divisors greater than one, a [computable periodic table](IMark/Research/ProbeGenerator.lean) prescribes two seeds and a value to test at each start. Seed entries are clipped to the legal range. A common delay passing the prescribed single-bit comparison at all starts is equivalent to a full uniform bound. The table is fixed before choosing the delay. It may be enormous. The test is still quantified over all starts.

This uses [zero entropy of the joint word](IMark/Research/QuotientCode.lean) of actual values and division inputs. It supplies an upper bound on how many distinct short patterns can arise. A finite covering argument selects a table hitting each target on a consecutive run of restarts. Under a uniform bound a [smaller frontier of products](IMark/Research/QuotientFrontier.lean) suffices, giving polynomial complexity whenever there are at most two divisors or all divisors belong to a finite geometric progression with a positive integer initial term and integer ratio. See [the proof guide](PROBES.md) for formulas, the window versions and the weighted residue test.

## 22. A common progression, repeated blocks and projected reset gaps

* **One progression for both games.** Pointwise convergence is equivalent to infinitely many changes of outcome along $30n+17$. The eventual constant in the failure case would be a win in the first game and a loss in the second. [Common17](IMark/Research/Common17.lean) gives finite cutoffs. Under a uniform bound [both symbols have positive lower density](IMark/Research/Common17Density.lean). For game two, wins at $30n+18$ alone, simultaneous wins at offsets 12 and 22, or simultaneous wins at offsets 18 and 23 each give a further infinite-occurrence test. See [TernarySamples23](IMark/Research/TernarySamples23.lean) and its [connection to descent](IMark/Research/ThreeBridge23.lean).
* **Long repetitions.** Four equal outcome windows at phases spaced six apart modulo 36 have a thirty-periodic interior. A thirty-periodic segment $[a,b]$ satisfies $b+v\le a+c+2742$ under any uniform bound $c$. With $b-a\ge2734$ there are ten possible patterns, each with either nine or twelve losses in every thirty consecutive heaps. If the score-one indicator also repeats with period thirty, only nine losses are possible. Arbitrarily long simultaneous repetitions would imply pointwise but nonuniform convergence. Existence is open. The [guide](REPETITIONS.md) includes the shift-mismatch bounds from [ThirtyDefects](IMark/Research/ThirtyDefects.lean).
* **Projected reset gaps.** A successful start resets all binary histories after 36 or 28 updates in the two games. Uniform convergence is equivalent to pointwise convergence together with bounded forward waits from the floor halves and floor thirds of successful starts. [IndependentStars](IMark/Research/IndependentStars.lean) allows arbitrary multiplicatively independent bases and a two-sided search. [RankProjection](IMark/Research/RankProjection.lean) extends the test to general finite games by applying it separately at each rank of the memory transformation. See [the quantitative bounds](PROJECTIONS.md).

## 23. Two short tests for unbounded offset weight in game two

For a given $N$ and positive $x$, put $B=4^N x$. Start at $n=B$ and take $N$ steps. Use $3n/2$ when $3n<4B$, otherwise $3n/4$. The $N+1$ centres are distinct integers in $[B,2B)$. At every centre test for losses at $n-2,n+2,n+42$. The **centres** are constrained to this interval. The sample heaps may extend outside it.

Existence of such a successful chain for every $N$, with $x$ allowed to depend on $N$, is equivalent to unbounded offset weight. A chain of $6k+17$ steps forces $c\ge10(2^k-1)+3$. A second equivalent test uses $n=2^{N-j}3^jx$ for $0\le j\le N$ and checks losses at just $n-3,n-18$. Now $10k+17$ steps give the same lower bound on $c$. See [GrowthOrbit23](IMark/Research/GrowthOrbit23.lean) and the [interpolation step](IMark/Research/GrowthOrbit23Step.lean).

For a different hypothesis, arbitrarily deep right-neighbour patches together with automaticity of the outcome in **one** integer base greater than one imply a uniform bound. This uses a [reset from simultaneous opening copies](IMark/Research/Neighbours23Uniform.lean). The [sampled linear recurrence](IMark/Research/Neighbours23Linear.lean) and the [left-hand strip constraint](IMark/Research/Neighbours23Left.lean) impose further conditions. Neither patch depth nor automaticity has been assumed in the unconditional shift estimates.

## Scope

The local tests, tables and bounds have Lean proofs. The statements with antecedents such as existence of arbitrarily deep empty grids, a correct finite automaton, or absence of late zero-valued multiples of five retain those antecedents. The public [source comparison](PRIOR-ART.md) explains overlaps with earlier work. No claim of priority or peer review is made.
