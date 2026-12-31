# Sharp convergence in eleven i-Mark games

*Research note · Lean 4 formalization · [Theorems](IMark.lean) · [Verification](VERIFY.md) · [Prior work](PRIOR-ART.md)*

We establish optimal convergence constants for all eleven unstarred finite entries in Table 1 of Nivasch and Rubinstein [NR, Section 4](https://arxiv.org/pdf/2503.23196#page=8). We also obtain uniform convergence for subtraction by one with any finite nonempty divisor set, a coprimality criterion for a larger family, and an explicit formula for the game with subtraction set $\{1,2\}$ and divisor set $\{2,3\}$.

The numerical targets come from [NR]. Earlier public Lean developments cover all eleven constants and several general results. See the [corrected comparison](PRIOR-ART.md). The arguments and Lean implementation in this repository were developed with AI assistance. This note has not undergone independent peer review.

## 1. Conventions and statements

A heap $m\in\mathbb N$ has subtraction followers $m-s$ for $s\in S$ with $s\le m$. It has division followers $m/d$ for $d\in D$ with $d\mid m$ and $m>0$. The sets are finite, the subtractions positive, and the divisors greater than one. The Sprague–Grundy value $G(m)$ is the minimum excluded nonnegative integer (mex) of the follower values. In particular $G(0)=0$. Lists represent sets of moves in Lean. Repetitions leave the mex unchanged.

Write $s=\max S$. At a start $a$, assign guesses at $a,\dots,a+s-1$. In the convention of [NR, Section 2](https://arxiv.org/pdf/2503.23196#page=3) each guess is between zero and the number of available moves at that heap. For $m\ge a+s$ compute

$$
f(m)=\operatorname{mex}\bigl(\{f(m-u):u\in S\}
\cup\{G(m/d):d\in D,\ d\mid m\}\bigr).
$$

The division followers always use **true** values. A uniform bound $c\ge s$ means that for all starts and all legal seeds the traces agree throughout $[a+c,a+c+s)$. Agreement then propagates forever. We count heap offsets, so the first seed is at offset zero.

For a singleton $S=\{s\}$, [`IMark.Sharp`](IMark/Classification.lean) asserts an upper bound for *all* natural-number seeds and minimality even when testing only legal seeds. With two subtractions we specify both conventions separately in [`IMark.Pair.sharp`](IMark/PairSharp.lean) and `IMark.Pair.unrestricted`.

| $S$ | $D$ | Proved upper bound in [NR] | Optimum $c$ | Witness $a$ | Heap $a+c-1$ |
|---|---|---:|---:|---:|---:|
| 1 | 2, 3 | 64 | 10 | 60 | 69 |
| 1 | 2, 4 | 19 | 5 | 4 | 8 |
| 1 | 2, 5 | 23 | 10 | 46 | 55 |
| 1 | 3, 4 | 149 | 14 | 795 | 808 |
| 1 | 3, 5 | 231 | 13 | 5781 | 5793 |
| 1 | 4, 5 | 406 | 18 | 5768 | 5785 |
| 2 | 2, 3 | — | 14 | 2 | 15 |
| 2 | 3, 4 | — | 18 | 3 | 20 |
| 3 | 2, 3 | — | 24 | 4357 | 4380 |
| 1, 2 | 2, 3 | — | 21 | 1 | 21 |
| 1 | 2, 3, 5 | — | 12 | 28066 | 28077 |

For singleton $S$, compare the constant zero and constant one seeds. All listed starts are at least $s$, so these seeds are legal. With $S=\{1,2\}$ compare $(0,0)$ to the true seed $(1,2)$. The witnesses are sufficient for sharpness and need not be the earliest possible ones. The combined statement is [`IMark.table_one`](IMark.lean).

## 2. A uniform argument for one subtraction

Fix $S=\{s\}$. Write $P(m)$ for $G(m)=0$. Call $m$ a **gate** when a division follower of $m$ is a zero, and denote this predicate by $H(m)$. For $m\ge s$,

$$
P(m)\quad\Longleftrightarrow\quad \neg P(m-s)\ \land\ \neg H(m).
$$

**Reset.** At a gate every updated guess is nonzero. If $H(m)$ holds and $H(m+s)$ fails, every trace updated at both positions has value zero at $m+s$. The traces now agree on that residue class forever. This extends the reset mechanism in [NR, `3] to a successor which can still have division moves, provided none reaches zero.

If a trace is wrong at $a+cs$, then in the list $H(a+s),\ldots,H(a+cs)$ there is no true-to-false transition. Call such a list rising. Proving that no such list exists, for each $a\ge0$, proves convergence at offset $cs$. Indeed, for a later mismatch move the window to end at that mismatch. This is [`convergence_of_no_rise`](IMark/Reset.lean).

**Run lemma.** Suppose that on every progression of step $s$, gates occur in runs of at most $r$. Let $d\in D$ with $\gcd(s,d)=1$. Then

$$
C=s\bigl(d(r+2)+r\bigr)
$$

is a uniform bound. To see this, every $r+2$ consecutive positions along a progression contain a zero. Otherwise the last $r+1$ would all be gates. Now choose $1\le i\le d$ such that $a+is=dq$. Among $q,q+s,\ldots,q+(r+1)s$ there is a zero $q+js$. Hence $a+(i+dj)s$ is a gate, with index at most $d(r+2)$. A rising window of $d(r+2)+r$ updates would end with at least $r+1$ gates. This contradicts the hypothesis. See [`convergence_of_runBound`](IMark/Bound.lean).

**Arbitrary finite $D$ for $s=1$.** Let $M=\operatorname{lcm}(D)$. Every block of $M$ integers contains a position congruent to 1 modulo $M$. It admits no division. Take $r=M-1$ in the lemma to obtain

$$
C=d(M+1)+M-1,\qquad d\in D.
$$

This extends [NR, Theorem 2] to arbitrarily many divisors. For any fixed such game, the interval algorithm of [NR, `2.1] therefore applies. The convergence bound is formalized in [`subtract_one`](IMark/Unit.lean). The complexity implication here uses the published algorithm.

### A criterion for other step sizes

Assume no $d\in D$ divides $s$. Then a uniform bound exists **if and only if** some $d\in D$ is coprime to $s$.

*Necessity.* Without a coprime divisor the progression $1+ks$ contains no legal division. From $a=1+s$, constant zero and one seeds stay out of phase on that progression. This implication requires no condition on divisors of $s$.

*Sufficiency.* Every progression of step $s$ contains, among its first $M$ terms, a term divisible by none of $D$. To prove this, let $g=\gcd(x,s)$, $q=x/g$, $t=s/g$. There exists $0\le i<M$ with $\gcd(q+it,M)=1$. One construction is to divide $M$ repeatedly by its gcd with $q$ until the remainder $k$ is coprime to $q$. Each removed factor divides $q$ and is coprime to both $k$ and $t$. Thus $q+kt$ is coprime to all removed factors and also to $k$. Reduce $k$ modulo $M$. Now $\gcd(x+is,M)$ divides $g$, hence divides $s$. No member of $D$ can divide $x+is$. Apply the run lemma with $r=M-1$.

The arithmetic construction is in [Arithmetic.lean](IMark/Arithmetic.lean) and the equivalence in [Classification.lean](IMark/Classification.lean). For instance $s=6,D=\{4,9\}$ fails the test despite having no common factor greater than one across all moves. The sufficient direction does not cover every game where a divisor divides $s$.

### Two divisors, with no restriction on the step

Suppose $D=\{d,e\}$ with $\gcd(s,e)=1$. Then the same convergence criterion holds even if $d\mid s$. Here is the whole additional argument. Choose $x$ among $a,a+s$ not divisible by $e$, possible since $e\nmid s$. Consider

$$
\begin{matrix}
x & \longrightarrow & x+ds \\
x+es & \longrightarrow & x+es+ds .
\end{matrix}
$$

If all four were gates, the left column would have to use divisor $d$. Two positions $ds$ apart cannot both use $d$ since their quotients are $s$ apart and cannot both have value zero. Thus the right column must use $e$, impossible because its positions are $es$ apart. This gives $r=d+e+1$ in the run lemma. Swap $d,e$ if necessary. The converse follows from the same residue-class obstruction as above. See [`rectangle_bound` and `classification_two`](IMark/TwoDivisors.lean).

## 3. Exact constants for subtraction by one

Two gates caused by the same divisor $d$ are at distance at least $2d\ge4$. Their quotients are distinct zeros and cannot be consecutive. Therefore $r=2$ works for two divisors and $r=3$ for three. With the least divisor $d$, the bounds become $4d+2$ and $5d+3$. This already gives four of the six two-divisor constants in the table. See [Spacing.lean](IMark/Spacing.lean).

For $\{2,4\}$ every odd heap from 5 onwards has value zero. Start at 5, then use the intervening nonzero even heap and the absence of odd division moves. Gates at 4, 8 and $10+4k$ are followed by non-gates. Each window of five updates contains one such reset. See [Even.lean](IMark/Even.lean).

**The extremal case.** Suppose a rising window has length $d(r+2)+r-1$. In the run lemma the first multiple of $d$ must occur at index $d$, say $a+d=dq$. Every position $q,\ldots,q+r$ must be nonzero, since an earlier gate would leave room for $r$ further updates. Consequently $q+1,\ldots,q+r$ are all gates, and $q+r+1$ is a zero. A second run of $r$ gates starts at $d(q+r+1)$. See [Extreme.lean](IMark/Extreme.lean).

- With $D=\{3,5\}$ this would force $3(q+3)+1$ to be a multiple of 5, so $5\mid q$. Neither $q+1$ nor $q+2$ is divisible by 5. They cannot both be divisible by 3. This proves 13.
- With $D=\{2,3,5\}$ put $u=2(q+4)$. Neither $u+1$ nor $u+2$ can be a gate via 2. The former is odd, and the latter would require a zero at $q+5$, adjacent to the zero at $q+4$. Thus $u+1,u+2$ must be covered by 3 and 5. Requiring $q+1,q+2,q+3$ all to have a divisor in $D$ leaves only $q\equiv13\pmod{30}$. Then $q+1$ and $q+3$ would both have to be gates via 2, violating the spacing lemma. This proves 12.

## 4. Larger single subtractions

For subtraction by two with either $\{2,3\}$ or $\{3,4\}$, an odd heap is a zero exactly when it is 1 modulo 4. This follows by induction, since the only possible division of an odd heap is by 3. Among odd heaps the gates are precisely those congruent to 3 modulo 12. A gate followed by a non-gate occurs inside seven updates.

For even heaps write $P_x=P(2x)$ and $H_x=H(2x)$.

- For $\{2,3\}$, each $x\equiv1\pmod4$ gives a gate via 2. If $H_{x+2}$ holds, it must use 3. Then $H_{x+1}$ and $H_{x+3}$ cannot both hold, as they would require zeros at $x+1,x+3$. Hence seven updates suffice. See [Stride.lean](IMark/Stride.lean).
- For $\{3,4\}$, every $x\equiv2\pmod8$ gives a gate via 4. For odd indices $y$ with $3\nmid y$, $H_y$ is false. These facts force a reset within nine updates except possibly just before a multiple of 24. The key extra observation is that for $6\mid x$, $x>0$, failure of $P_{x-1}$ implies failure of $P_{x/3}$. Indeed $P_{x-2}$ must hold. Of the indices $x-2,x-4$, at least one is always a nonzero position by the forced nonzeros at residues 2, 10, 14, 20 modulo 24. This forces $P_{x-4}$ to fail. As $P_{x-3}$ also fails, $H_{x-3}$ holds via 3, so $P_{x/3-1}$ holds. Now at least one of $H_{24t-4},H_{24t-3},H_{24t}$ holds for $t>0$. Otherwise $P_{6t-1},P_{8t-1},P_{8t}$ all fail. This forces $H_{8t}$, but the observation just proved rules out both division options. The non-gate at $24t+1$ completes the argument. See [TwoFour.lean](IMark/TwoFour.lean).

For subtraction by three and $D=\{2,3\}$, a heap not divisible by 3 is a zero exactly when odd. In those progressions a heap congruent to 2 modulo 4 is a gate followed by a non-gate. On multiples of three write $H'_x=H(3x)$. In a rising window of eight updates use an index $x$ congruent to 1 or 5 modulo 6, which forces $H'_x$. At residue 1 the forced gates at $x+1,x+3$ require zeros three apart via halving. At residue 5 both possible causes of the gate at $x+1$ conflict with the gates at $x+3,x+4$. The choice of index ensuring enough room is formalized in [Three.lean](IMark/Three.lean).

## 5. The game with two subtractions

Let $S=\{1,2\},D=\{2,3\}$. The values from 0 through 12 are

$$
0,1,2,0,1,2,3,0,2,1,0,2,4.
$$

For $m\ge13$, the residues 1 and 2 modulo 3 have values 0 and 1 respectively. For $m=3t\ge13$ write $t=2^u3^v w$ with $\gcd(w,6)=1$. Then

$$
G(3t)=2+\bigl((u+v+\mathbf{1}_{w\in\{5,11\}})\bmod 2\bigr).
$$

In particular the zeros are 0, 3, and all heaps $m\ge7$ congruent to 1 modulo 3. Heap 12 is the only heap of value 4. The formula uses only a logarithmic number of divisions by small constants.

**Proof.** The bit determining 2 or 3 toggles under either doubling or tripling of $t$. Verify the proposed recurrence up to heap 38 directly. At $m\ge39$ all division followers are in the formula range. At a nonmultiple of three the two subtraction moves and the optional halving give the claimed low value. At $3t$ the two subtraction moves give 1 and 0. If $2\mid t$ or $3\mid t$, at least one division gives the opposite high value, and the other, if present, gives that same value or a low value. When $t$ is coprime to 6 it is at least 13 and hence outside the two exceptional cores. The mex is 2. The recurrence determines the sequence uniquely by strong induction. See [PairFormula.lean](IMark/PairFormula.lean).

**Synchronization.** Code each value $v$ by $\min(v,2)$. The coded mex is determined by which of 0 and 1 are present. At heaps $m\ge36$ the coded division options have period 18. A reset at $(b,r)$ means that any two initial codes at $b,b+1$ yield the exact pair $(0,1)$ at $b+r,b+r+1$. Checking nine coded pairs gives the following covering family.

| Start $a$ | Seed window starts at $b$ | Updates $r$ | Exact from |
|---|---:|---:|---:|
| 1–16 | 16 | 6 | 22 |
| 17–24 | 24 | 7 | 31 |
| $25+18k$ through $36+18k$ | $36+18k$ | 7 | $43+18k$ |
| $37+18k$ through $42+18k$ | $42+18k$ | 10 | $52+18k$ |

For $a=0$ only $(0,0)$ and $(0,1)$ are legal. Both synchronize by 13. Thus the uniform bound is 21. The legal guesses $(0,0)$ at heap 1 give 3 at heap 21, where the true value is 2. This proves optimality. If arbitrary initial pairs are allowed, $(1,1)$ at zero also disagrees at heap 21. Moving the start forward one position gives the matching upper bound 22. See [PairSync.lean](IMark/PairSync.lean) and [PairSharp.lean](IMark/PairSharp.lean).

## 6. Checking the finite witnesses

For singleton $S$, only two bit planes are necessary. Bit $i$ of $Z$ records $G(i)=0$, and bit $i$ of $O$ records $G(i)=1$. For a plane $B$, let $T(B)$ mark heaps having a follower in $B$. The checked prefix equations, restricted to the low $N$ bits, are

$$
Z=\neg T(Z),\qquad O=T(Z)\land\neg T(O).
$$

Shifting a plane by $s$ propagates subtraction options. Spreading bit $i$ to position $di$ propagates division options, clearing the division signal at zero. [Bits.lean](IMark/Bits.lean) verifies these operations for every bit. [Certificate.lean](IMark/Certificate.lean) proves that satisfying the two equations makes the planes correct by induction on the heap size.

The generator supplies two numerals. Their correctness is checked in the kernel, as is replay of the guesses. It suffices to take $N=\lfloor(a+c-1)/2\rfloor+1$ because only division followers must be queried. For the largest certificate this is 14,039 entries. A difference of codes proves unequal full values. None of the uniform upper bounds is inferred from a finite sample of starting heaps.

### The other four rows

[`IMark.other_rows`](IMark.lean) collects the remaining statements. For subtraction by 2 with divisors **2 and 4** the odd progression never sees a division. For subtraction by 1 or 3 with divisors **2 and 3**, we use [NR, Section 5, Lemma 11](https://arxiv.org/pdf/2503.23196#page=8). At start 24 the seed $(0,1,2)$ yields zero at every subsequent multiple of four. The true value at every such heap is nonzero. See [Negative.lean](IMark/Negative.lean) for the induction. These two non-convergence results are prior work.

For the two **starred** measurements we obtain the following improvements over the bounds in [NR]. Both use divisors 2 and 3. Compare a constant zero seed with a constant one seed.

| $S$ | Reported experiment | Start $a$ | Disagreement heap $m$ | Required $c\ge m-a+1$ |
|---|---:|---:|---:|---:|
| 1, 4 | 6,551* | 9,410,922 | 9,438,277 | **27,356** |
| 2, 3 | 5,816* | 12,483,196 | 12,510,067 | **26,872** |

In both examples the first trace is zero at $m$ and the second is nonzero. The authors of [NR] explicitly warn against extrapolating these experimental values. The examples leave open whether the two games have finite uniform bounds.

[LongGame.lean](IMark/LongGame.lean) defines both games using their full mex recurrences. [LongCheck.lean](IMark/LongCheck.lean) proves that a single bit plane for the true zeros and a pair of shorter bit planes for the guesses suffice. A true position is zero exactly when all legal followers are nonzero. Each guessed plane obeys the same condition on its subtraction followers and reads its division signals from the true plane. Only the true prefix through $\lfloor m/2\rfloor$ is needed.

[Scatter.lean](IMark/Scatter.lean) implements bit spreading with simultaneous shifts of whole groups of bits. At each stage it halves the group width and doubles the number of groups. The proof checks the low and high halves separately. [Blocks.lean](IMark/Blocks.lean) and [BlockSound.lean](IMark/BlockSound.lean) verify the prefix in blocks of 49,152 bits, rounded up to the next block boundary. Every block starts on both division grids. A read spanning two blocks is checked by relating its bits to their absolute positions. Candidate literals are assembled from chunks of 4,096 bits for efficient kernel replay and export. [Starred.lean](IMark/Starred.lean) invokes the verified checker on both witnesses.

## 7. Certified evaluation at a large heap

[Fast.lean](IMark/Fast.lean) gives a memoized version of the window method for a single subtraction. For a proved bound $c$, the computation at $n>c$ requests all division followers of the positions in $(n-c,n]$. It then guesses a zero seed at $n-c$ and uses only the subtraction chain leading to $n$. The theorem `Fast.eval_correct` proves the output equals ordinary play. In particular, `IMark.fast235` specializes this to $c=12$ and $D=\{2,3,5\}$.

There is a separate proof about the actual number of keys in the computed hash map. Let $N$ be the original heap, $p$ the product of divisors on a query path, and $n$ the current query. The invariant is

$$
n\le\lfloor N/p\rfloor\le n+c.
$$

If $q=m/d$ is an exact division request with $n-c<m\le n$, the discrepancy before division is at most $2c$. Dividing by $d\ge2$ preserves the invariant for $q,pd$. Each exponent in $p$ is bounded by the recursion fuel $\lfloor\log_2 N\rfloor+1$. For each such product there are at most $c+1$ integers in its interval. Counting tuples of exponents, even when they produce repeated products, gives

$$
|\mathrm{keys}|\le(c+1)(\lfloor\log_2 N\rfloor+2)^{|D|}\qquad(N\ge1).
$$

This is [`Fast.cache_size`](IMark/Size.lean). It bounds the number of stored keys. The number of keys is polynomial in the bit length for fixed rules. [Tests.lean](Tests.lean) compares the implementation against direct play and the first column of [NR, Table 2].
