# Exact values and three long zero-indicator paths

[The Lean entry point](IMark/Extremes.lean) gives the exact fixed-start times for full numerical agreement. To check the zero indicators independently, run `node .\scripts\replay-rays.mjs` with Node.js 22 or later from the repository root. [This script](scripts/replay-rays.mjs) reads no other files. It recomputes every division input it needs from the rules of the game. The separate [numerical replay](scripts/replay-full.mjs) recomputes the complete scores from the rules. Run `node .\scripts\replay-full.mjs` to verify the jumps, the common end times and the two equalities below.

Let $P(n)$ be 1 when the true Grundy value is zero. An exact division by 2 or 3 that reaches a true zero blocks a zero at the current heap. With $H$ denoting this block, every zero-indicator trace obeys

$$p(n)=\neg(p(n-u)\lor p(n-v)\lor H(n))$$

after its first $v$ positions. A seed mask lists the first $v$ indicators in binary, oldest first. Its lowest bit is the most recent indicator. All masks are available at the large starting heaps used here by choosing initial Grundy values in $\{0,1\}$.

| Subtractions | Anchor | Starting heap $a$ | Last difference $m$ | $m-a+1$ |
| --- | --- | --- | --- | ---: |
| 1, 4 | $A=\lfloor3^{79}/64\rfloor$ | $A-219353$ | $A+3474992$ | 3,694,346 |
| 2, 3 | $B=5\cdot2^{63}\cdot3^{92}$ | $B-2204474$ | $B+945031$ | 3,149,506 |
| 2, 3 | $3B$ | $3B-2300981$ | $3B+1625119$ | 3,926,101 |

At $m$ the zero indicator is the complement of the most recent initial indicator. The next $v$ positions agree across all masks. From there, the recurrence preserves agreement. The resulting synchronization times refer to the zero indicator at these specific starts.

| Anchor | Actual seed | Time at $a-1$ | Time at $a$ within the even masks | Time at $a$ within the odd masks |
| --- | --- | ---: | ---: | ---: |
| $A$ | 0010 | 7 | 6 | 6 |
| $B$ | 000 | 11 | 10 | 7 |
| $3B$ | 100 | 11 | 10 | 2 |

## From winning and losing to the full game

Write $T=m-a+1$. For the three starting heaps above, $G(m)=0$ and

$$
 f(m)=0\quad\Longleftrightarrow\quad f(a+v-1)\ne 0.
$$

These are claims for every trajectory respecting the update rule. The last seed position has a true nonzero value. When it is filled with zero, the error remains visible at $m$. The agreement on outcomes at all later heaps does not immediately give agreement on the positive numerical values.

Let $F$ be the least nonnegative offset for which all legal trajectories give identical numerical values at **all** heaps starting at $a+F$. The last two columns give the exact value of $f(a+F-1)$ for each choice of the final guessed value.

| Anchor | $T$ | $F$ | $F-T$ | $f(a+v-1)=0$ | $f(a+v-1)\ne0$ |
|:--|--:|--:|--:|--:|--:|
| $A$ | 3,694,346 | **3,694,354** | 8 | 1 | 3 |
| $B$ | 3,149,506 | **3,149,508** | 2 | 3 | 1 |
| $3B$ | 3,926,101 | **3,926,109** | 8 | 2 | 3 |

There are legal histories of both types. The [`Numerical` structure](IMark/Research/SparseFull.lean) combines the last-value formula and permanent agreement. Its `exact` theorem proves minimality. For $A$ the last distinction travels from $m$ through $m+4$ to $m+8$. For $3B$ one tracks the presence of value one at $m+3$, then the value at $m+6$ and finally $m+8$. For $B$ the two histories already agree from $m+3$ onwards. The proofs track just enough nearby numerical information to check the final common update window. See [`SparseFull14`](IMark/Research/SparseFull14.lean) and [`SparseFull23`](IMark/Research/SparseFull23.lean).

### Exact numerical jumps

| Anchor | $F(a-1)$ | $F(a)$ | Increase | Proof |
|---|---:|---:|---:|---|
| $A$ | 26 | 3,694,354 | 3,694,328 | [AdjacentFull14](IMark/Research/AdjacentFull14.lean) |
| $B$ | 16 | 3,149,508 | 3,149,492 | [AdjacentFull23](IMark/Research/AdjacentFull23.lean) |
| $3B$ | 25 | 3,926,109 | 3,926,084 | [NestedFull23](IMark/Research/NestedFull23.lean) |

Let $x=B-766994$ and $n=3x$. In the third row $n=a-1$. Both floor quotients by 2 and by 3 stay the same from $n$ to $n+1$, although the available divisions change. For every integer $0\le t\le3926099$ the [exact profile](IMark/Research/NestedFull23.lean) is

$$
F(n+t)=\begin{cases}25&t=0,\\3926110-t&t>0,\end{cases}
\qquad
F(\lfloor(n+t)/3\rfloor)=1712028-\lfloor t/3\rfloor .
$$

The two times agree only for $t=3321122,3321123$. These finite profiles do not establish unbounded jumps.

For an independent calculation the numerical replay uses base-five memories and propagates their set until every admissible seed agrees. Each exact quotient interval is computed by the same procedure at smaller heaps, with a direct prefix as base case. To check the millions of starts with a common last disagreement $e-1$, the script carries a table backwards. Each entry gives the output at $e-1$ and the memory after $e+v-1$. For every start, the final memories must be identical and the outputs at $e-1$ must differ for at least two legal seeds.

### Reset words and consecutive starting heaps

Use the [two minimal reset dictionaries](WORDS.md). Each row gives **consecutive** occurrences by their start offsets from $a$. Here an occurrence means the start of any word in the relevant dictionary. The fourth column is the longest prefix of the input beginning at $a+v$ with no complete dictionary word. The final column gives the number of consecutive starts $a+j$, beginning at $j=0$, for which $T(a+j)=T(a)-j$ holds, with no further starting heaps giving that absolute outcome deadline.

| Anchor | Left offset | Right offset | Word-free length | Starts |
|:--|--:|--:|--:|--:|
| $A$ | 3 | 3,694,329 | 3,694,344 | 3,694,326 |
| $B$ | 2 | 3,149,506 | 3,149,505 | 3,149,504 |
| $3B$ | 2 | 3,926,101 | 3,926,100 | 3,926,099 |

The [first](IMark/Research/SparseRay14Results.lean) and [second](IMark/Research/SparseRayResults.lean) game files prove the times at $a-1,a$, the endpoint tests, the exact first hit lengths and the consecutive starts. The script separately calculates the history equivalence classes, the two words, the masks above and the itineraries below.

### The last seventeen starts

The [exact first-game range](IMark/Research/SparseRange14.lean) and [two second-game ranges](IMark/Research/SparseRange23.lean) identify **all** starts with the given absolute outcome deadline. For $A$ and $3B$, $F(a+j)=T(a+j)+8$ on the whole indicated range. Their starts sharing the full deadline are exactly those sharing the outcome deadline.

For $B$ the same outcome deadline splits into two numerical deadlines. For $0\le j\le3{,}149{,}503$,

$$
T(a+j)=3{,}149{,}506-j,\qquad
F(a+j)-T(a+j)=
\begin{cases}
2 & 0\le j\le 3{,}149{,}486,\\
8 & 3{,}149{,}487\le j\le 3{,}149{,}503.
\end{cases}
$$

[`ray_offsets23`](IMark/Research/SparseRangeTail.lean) verifies both cases. The final seventeen restarts keep the absolute outcome deadline $a+3{,}149{,}506$ but the full deadline changes from $a+3{,}149{,}508$ to $a+3{,}149{,}514$. At this boundary moving one step to the right shortens the outcome wait by one and **lengthens** the numerical wait by five.

## The paths

Offsets start at 0 at $a$. For every incoming history whose newest bit is 1, the next vertex of an edge also has bit 1. These bits describe guessed zeros. The script checks this property locally at every edge. It also checks that each destination carries exactly the newest seed bit as a function of the entire seed.

* At anchor $A$, start at offset 3, jump by 8 to 11, then take 738,866 steps by 5. The path ends at offset 3,694,341.
* At anchor $B$, start at offset 2. Jump by 5 and then 6 to reach 13. Take 629,894 steps by 5 to reach 3,149,483, jump by 4, then take three more steps by 5. The path ends at offset 3,149,502.
* At anchor $3B$, start at offset 2. Jump by 5 and then 6 to reach 13. Take 785,217 steps by 5 to finish at offset 3,926,098.

The first two paths end at $m-v$, the third at $m-u$. The corresponding legal subtraction prevents a zero at $m$ whenever the path carries a 1. The full replay verifies the opposite outcome for every remaining seed.

## Why the huge heap indices are manageable

The script uses integer arithmetic for each absolute heap index. To compute a window ending at $t$, only two shorter quotient windows ending at $\lfloor t/2\rfloor$ and $\lfloor t/3\rfloor$ are needed. A fixed small prefix is computed from heap 0. At larger indices each window starts with all possible seed masks in parallel. Each bit in a machine word represents one mask. A word of all zeros or all ones gives the exact result regardless of the unknown earlier history. If the requested suffix contains any mixed word, the script increases the preceding margin and repeats. It caches certified suffixes, allowing all quotient paths that reach the same endpoint to reuse them.

The search examined windows near products and quotients of powers of two and three. It kept intervals where competing seed states survived across unusually large margins, then tested neighboring multiples and recovered the last disagreement. These observations establish no claim about a maximum length over all starts or about unbounded growth.

### Starting exactly at the anchors

The [aligned calculation](IMark/Research/SparseAlignedRays.lean) for the second row tests $B$ and $3B$ themselves, using the previously checked intervals. The [weight](IMark/Research/OffsetGrid.lean) measures how long a particular step-five obstruction can survive below a heap. It can be small even when the waiting time at that heap is large.

| Start | Weight | Outcome time | Numerical time |
|---|---:|---:|---:|
| $B$ | 1 | 945,032 | 945,034 |
| $3B$ | 0 | 1,625,120 | 1,625,128 |

Both $G(B/2)$ and $G(B/3)$ are zero, and so is $G(3B)$. The two weights displayed in the table suffice individually as tests for uniformity. For any $0<u<v$ with divisors 2 and 3, it is enough to have one shared numerical bound on **all** starts of weight zero, or on **all** starts of weight one. The additional cost is at most $v+3$ or $2v+8$, respectively. In particular, the existence of a numerical waiting bound depending arbitrarily on the weight at the start is equivalent to existence of a uniform constant. See [`bound_iff_weight_function`](IMark/Research/SparseWeightTests.lean).
