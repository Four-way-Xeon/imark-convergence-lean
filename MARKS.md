# 从单个零分堆到三连和 60 的倍数

[首页](README.md) · [三进制区间定理](TERNARY.md) · [Lean 三连定理](IMark/Research/TripleInterior.lean) · [30 倍数定理](IMark/Research/Thirty.lean) · [定量计数](IMark/Research/TripleBands.lean)

本页同时讨论减法为 1、4 和减法为 2、3 的两组游戏。都允许整除 2、3。记 $G(x)$ 为真实分值，$P(n)$ 表示 $G(5n)=0$。三连指 $P(n),P(n+1),P(n+2)$ 同时成立。

**逐点收敛**允许等待时间随起点改变。**统一收敛**要求一个有限时间对所有起点都有效。以下定理没有判定两组游戏是否满足这两种性质。

## 1. 哪些检查是等价的

对任意一组游戏，下列命题互相等价。

1. 游戏逐点收敛。
2. 有无穷多个 $n$ 满足 $P(n)$。
3. 有无穷多个三连起点。
4. 有无穷多个 $m$ 满足 $G(30m)=0$。

第 4 项中的 30 换成 10、15、20 或 60 也成立，见第 5 节。更强的是，对上面任意一种下标集合，把它的元素分别除以适当的 3 的幂，使比值落入 $[1,3]$，其极限点集要么为空，要么含有一个非退化区间。只要集合无穷大就必属后一种。不同集合对应的区间可以不同。

第 1、2 项的等价见 [FiveTest](IMark/Research/FiveTest.lean)。第 3、4 项显然分别蕴含第 2 项。反向证明的难点在于，一个零分 5 倍数不必位于三连中，它附近也不必有零分 30 倍数。证明要到更小的尺度寻找。

## 2. 两个局部结论

设 $n\ge15552$ 且 $P(n)$。可以检查以下两类目标。

| 目标 | 要找的下标 $m$ | 允许的偏移 $m-\lfloor n/d\rfloor$ | 除数范围 |
|---|---|---:|---|
| [三连](IMark/Research/Transfer14FrontTriple.lean) | $P(m),P(m+1),P(m+2)$ | $[-12,10]$ | $d=2^i3^j,\ 0\le i,j\le4$ |
| [30 倍数](IMark/Research/SparseSix.lean) | $6\mid m$ 且 $P(m)$ | $[-9,9]$ | 同上，另有 $d\le432$ |

减 1 或 4 时，两项各自都能找到见证。减 2 或 3 时，每一项都允许一个额外分支

$$
 n\not\equiv0\pmod 3,\qquad P\!\left(\left\lceil n/3\right\rceil\right).
$$

两项的见证可以不同。三连本身必有一个下标能被 3 整除，因此从足够晚的三连出发，第二行的额外分支可以排除。

局部证明把各行的胜负、可否整除以及减法前驱写成布尔条件。Lean 核验[三连子句的解释](IMark/Research/Transfer14FrontTripleModel.lean)和[30 倍数子句的解释](IMark/Research/SparseSixModel.lean)，再逐步核验有限反证。下文从这些结论走向任意大的堆数。

## 3. 为什么不能永远走额外分支

把一个满足 $P$ 并且不能走额外分支的下标称为停止点。设 $j$ 是 3 的倍数，考虑

$$
 (j-1)3^k<n\le j3^k.
$$

若从 $n$ 退回 $\lceil n/3\rceil$，它仍在同一个 $j$ 所标记的区间中，只是 $k$ 减少了 1。退到 $k=0$ 时，只剩 $j$ 本身。因为 $3\mid j$，至迟必须在这里停止。

[更一般的引理](IMark/Research/ScaleTransfer.lean)对每个整数进制 $b\ge2$ 都适用。设一个集合在某段比例区间里，每个开子区间都能在任意晚的尺度被命中。在任一这样的子区间里，可以先挑一个足够细的格子，使它的右端下标 $j$ 是 $b$ 的倍数。再取更晚的命中并按上述方法回退，不会越过这个格子。因此停止点保留了原来的整段区间。形式化陈述为 `GrowthScale.Visits.stop`。

由[已有的三进制区间定理](IMark/Research/TernaryStars.lean)，若 $P$ 无穷，就有这样的区间。对其中的停止点使用第 2 节，每个点都能在有限种除数和有界误差内找到目标。如果每种目标投影的极限集都不含区间，就可以依次在原区间内挑选更小的开区间，避开有限多个投影。固定的加法误差除以不断增大的 3 的幂后趋于零，无法跨过留下的正间隔。矛盾。

该论证还允许有限多种正有理数比例。任意把三连起点分成有限类，若三连起点无穷，至少一类的归一化极限集仍含一个区间。见 [`Interior.rational` 和 `Interior.piece`](IMark/Research/ScaleTransfer.lean) 以及 [`coloured_triples`](IMark/Research/TripleInterior.lean)。

## 4. 统一界会迫使三连有多密

这一节额外假设存在统一界 $c$。设 $v$ 是较大的减法步长，令

$$
 R=\lfloor(c-v)/5\rfloor+1,\qquad W=2\,660\,000R.
$$

对任意 $N$ 都有

$$
 \#\{0\le m<N:P(m),P(m+1),P(m+2)\}\ \ge\ \lfloor N/W\rfloor ,
$$

$$
 \#\{0\le m<N:G(30m)=0\}\ \ge\ \lfloor6N/W\rfloor .
$$

三连按起点计，可以相互重叠，末两项可以越过 $N-1$。如果要求三项都在前 $N$ 个下标内，把第一个下界的分子换成 $\max(N-2,0)$。常数没有优化。这些是前缀计数下界，单凭计数无法给出相邻三连的最大间隔。

### 怎样避免把同一组三连算很多次

1. [窗口覆盖](IMark/Research/UniformMultiples.lean)表明，每段 $R$ 个连续正整数都含有某个 $em$，其中 $e=1,2,3$ 之一且 $P(m)$ 成立。否则把初值末格填零就能让错误传得太久。
2. 取最小的 $B=3^k\ge R$。对每个正整数 $i$，将上一步的窗口放到以 $93312iB$ 结束的位置。因为 $j=93312i/e$ 是 3 的倍数，回溯在 $((j-1)3^h,j3^h]$ 的某层停止，并且 $0\le h\le k$。由第 2 节得到一个目标下标 $q$。
3. 设 $p=7776\cdot3^h/(ed)$。这里 $7776=2^5 3^5$，所以 $p$ 是整数，形如 $2^a3^b$，其中 $0\le a\le5$，且 $p\le23328R$。把两种偏移和取整误差都留进去，得到
   $$
   (12i-7)p<q\le(12i+5)p.
   $$
4. 固定正整数 $K$，只取 $8K<i\le9K$。对同一 $p$，这些区间两两不交，边界恰好一开一闭。对于两个不同的 $p$，大数至少是小数的 $9/8$ 倍。这可约去共同的 3 的幂，再对至多 5 的二次幂指数做有限检查。所有区间都在 $((96K+5)p,(108K+5)p]$ 中，其右端与左端的比值严格小于 $9/8$。所以不同 $p$ 也不能重复命中同一个 $q$。
5. 这给出 $K$ 个不同的下标，且都小于 $KW$。取 $K=\lfloor N/W\rfloor$ 即得三连的结论。对第二个目标使用长度 $6N$ 的前缀，每个命中下标都能除以 6，得到不同的 30 倍数下标。

核心证明为 [`Bands.Locates.cover`、`Bands.disjoint`、`Bands.Locates.count`](IMark/Research/TripleBands.lean) 与 [`count_thirty`](IMark/Research/Thirty.lean)。

## 5. 把步长提高到 60

若 $x\ge9504$ 且 $G(30x)=0$，则存在 $1\le d\le2592$ 和 $y$，满足

$$
G(60y)=0,\qquad \lvert 3x-dy\rvert\le4536.
$$

当 $x$ 为偶数时直接取 $y=x/2$ 即可。困难在奇数情形。证明用[新的局部检查](IMark/Research/SparseTwelve.lean)在不同尺度上寻找 60 的倍数。因为允许的比例只有有限种、偏移有界，第 3 节的投影论证依然适用。反方向由整除关系立即得到。

因此对 $d=5,10,15,20,30,60$ 中的每一个，**逐点收敛、零分的 $d$ 倍数无穷、这类下标的三进制极限点集含区间**三者等价。见[`pointwise_iff_step60` 和 `pointwise_iff_step60_interior`](IMark/Research/SparseTwelveInterior.lean)。若在 $n\ge24638256$ 已知一个三连，还能直接找到 $G(60y)=0$，其中

$$
1\le d\le2239488,\qquad
\lfloor n/d\rfloor-6\le y\le\lfloor n/d\rfloor+7.
$$

令 $T_d(N)$ 表示 $0\le m<N$ 中满足 $G(dm)=0$ 的下标个数。对任意 $N$，无须假设收敛就有

$$
T_{30}(\lfloor N/3\rfloor)\le4752+9353T_{60}(N).
$$

每一个 $y$ 的奇数来源按比例分别计数，合计至多 9,352 个，再加上唯一的偶数来源。若有统一界 $c$，沿用第 4 节的 $W$，可得 $T_{60}(N)\ge\lfloor N/(4677W)\rfloor$。见[计数证明](IMark/Research/SparseTwelveDensity.lean)。

## 6. 统一界还会迫使五连出现

这一节需要更强的统一收敛假设。设

$$
D=279936\max(15,\lfloor(c-v)/5\rfloor+2)^2 .
$$

对每个正整数 $x$，都能找到 $s=2^i3^j\le D$，其中 $i\ge1,j\ge2$，以及 $sx-15\le m\le sx+11$，使得从 $m$ 开始有连续五个下标满足 $P$。并且在 $0\le m\le N$ 中至少能选出 $\lfloor\max(N-11,0)/(6D)\rfloor$ 个这样的五连起点，彼此相距至少 10。最后四个下标可以超出 $N$。见 [`five_cover` 与 `five_count`](IMark/Research/Transfer14FrontFive.lean)。

这里的五连是五个连续的**下标**，实际石堆大小分别为 $5m,5m+5,\ldots,5m+20$。尚未无条件证明五连能在任意晚的位置出现。
