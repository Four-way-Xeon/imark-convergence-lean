# 两款 i-Mark 游戏的采样与收敛

[原论文](https://arxiv.org/abs/2503.23196) 的 Table 1 给两款游戏标了星号。它们都允许整除时除以 2 或 3，减法步长分别为 {1,4} 和 {2,3}，下文简称 S14 和 S23。

**两局是否存在有限统一收敛界，仍未判定。** 这里证明了三个可以单独检验逐点收敛的等差数列、若干足以推出或排除统一界的条件，以及两局真实序列满足的无条件计数不等式。最值得区分的是以下两种失败方式。

* 在文中第 2 节的任一采样线上找到一个指定长度的空窗口，就能证明对应游戏存在永久分歧。
* 如果 S23 的 12 倍数上有任意长的非零区间，则每个固定起点都会收敛，但等待长度没有统一上界。

两个前提都还没有得到证明。特别地，前缀中的正下密度可以与任意长的局部空档并存。

[首页](README.md) · [共同读数](CROSS.md) · [两局计数检验](LOCAL.md) · [复核](VERIFY.md)

## 1. 游戏、初值与量词

令 $(u,v)=(1,4)$ 或 $(2,3)$。从非负整数堆 $m$ 出发，可减去 $u$ 或 $v$，也可在 $m>0$ 且整除时除以 2 或 3。减法不能使堆变成负数。真实 Grundy 值 $G(m)$ 是所有可达值中缺少的最小非负整数。记 $Z(m)$ 为 $G(m)=0$，即先走者在该局面必败。

给定起点 $a$，先猜测 $a,\ldots,a+v-1$ 上的值，每个猜测都在 0 与该处合法走法数之间。从 $a+v$ 起，减法走法使用已猜测或递推的值，除法走法始终使用真实的商处值。见 [LongGame.lean](IMark/LongGame.lean)。

* **逐点收敛**允许每个起点 $a$ 有自己的等待长度。此后，从该起点出发的所有合法猜测都一致。
* **统一收敛**要求存在同一个 $c\ge v$，使所有起点的合法猜测从 $a+c$ 起一致。Lean 的 `PaperBound u v c` 只需检查从这里开始的连续 $v$ 位，因为这已决定全部后续值。

若某个合法除法能到达零值，就称当前位置受到阻断。对于零与非零的二值递推，某处为零恰好需要两个减法来源都非零且此处没有阻断。**全文中的 $D$ 表示采样步长，除法集合始终是 {2,3}。** 采样下标与实际堆大小不同，闭区间含两个端点，计数使用的半开区间只含左端点。

## 2. 用一条等差数列检验逐点收敛

表中每一行单独给出一个充要条件。任取其中一行，称第三列条件成立为一次命中。

| 游戏 | 观察的堆 | 命中条件 | 闭区间的右端点 $E(N)$ |
| --- | --- | --- | --- |
| S14 | $60j+24$ | $G(60j+24)\ne0$ | $104976N+119406$ |
| S23 | $60j+48$ | $G(60j+48)\ne0$ | $23328N+26902$ |
| S23 | $60j+41$ | $G(60j+41)=0$ | $6912N+1148$ |

对该行所属游戏，下面三件事等价。

1. 逐点收敛。
2. 有任意晚的命中。
3. 对每个整数 $N\ge0$，都存在 $N\le j\le E(N)$ 的命中。

因此**一个完整的无命中窗口**就足以证明永久分歧。反过来，验证再多有限窗口都有命中，仍然缺少“对每个 $N$”这一步。即使逐点收敛成立，表中的窗口长度也随 $N$ 增长，不能由此读出统一界。

### 为什么第三行能看见全部中心

称 $Z(5n)$ 为一次中心命中。若 $n\ge29$，一次 S23 中心命中保证有正整数 $d\mid288$ 与下标 $j$ 满足

$$
2n-311\le dj\le2n+316,\qquad Z(60j+41).
$$

证明先写 $5n=144b+t$，其中 $144\le t<288$。在 32 条商行上，一行的原点为 $3456b/(2^i3^k)$，其中 $0\le i\le7$、$0\le k\le3$。如果所有被检测的 $60j+41$ 都非零，中心零值就与商行的递推矛盾。行系数能被 12 整除，这给出 $d\mid288$，行内坐标的范围给出上述两端的误差。

为了把“任意晚”换成明确的窗口，取 $N>0$。只要不小于 $5(144N+12)$ 的某个 5 倍数为零，[前驱窗口定理](IMark/Research/PredecessorBounds.lean) 就能在有限范围内找到这样的中心。代入上式，利用 $1\le d\le288$，得到 $N\le j\le6912N+1148$。$N=0$ 直接使用 $Z(41)$。

反方向用到[射线分类](IMark/Research/RankRays.lean)。若逐点失败，足够晚的 $Z(20r+1)$ 只能发生在 $3\mid r$ 的位置。由于 $60j+41=20(3j+2)+1$，表中第三行的命中最终全部消失。

对应定理在 [RightFortyOne](IMark/Research/Transfer14RightFortyOne.lean) 的 `locate`、`pointwise_iff`、`bounded_iff` 与 `persistent_iff`。表中前两行见 [Single60Window](IMark/Research/Transfer14Single60Window.lean)。它们共用较宽的定位式。对 $n\ge260$ 的中心命中，存在 $2\le d\le1944$ 和目标下标 $j$，满足 $n-2203\le dj\le n+805$。其中 S23 只有 $5n$ 模 108 余 65、70、97 时需要更深的商表。

前两行还有一个统一收敛的必要条件。若统一界 $c$ 存在，令 $W=2660000(\lfloor(c-v)/5\rfloor+1)$，则 $0\le j<N$ 中至少有 $\lfloor N/(200W)\rfloor$ 次命中。这里利用了三个相邻中心同时命中时的五种尺度选择，每个样本最多对应 195 个这样的三连起点，再吸收最前面的五个起点。见 [Single60Count](IMark/Research/Transfer14Single60Count.lean)。

## 3. 从一个数列构造无限多个计数判据

S23 的另一条数列 $R=\{j:Z(20j+1)\}$ 本身不能靠“是否无限”区分逐点收敛。**无条件地，每个 $[N,72N+284]$ 都包含 $R$ 的元素。** 证明从 $[20N+65,6(20N+65))$ 中找到一个零值 $x$，满足 $5\mid x$ 或 $x$ 模 10 余 9。再由 20 条商行的有限推导，找到 $j\in R$，使 $x\le20j+72$ 且 $20j+1\le12x+1023$。见 [RightTwenty.interval](IMark/Research/Transfer14RightTwenty.lean)。

可以改问一个窗口右移一步时，命中数是否会增加。对任意整数底 $b\ge2$ 和任意自然数集合 $P$，定义

$$
C_{b,P}(n)=\#(P\cap[n,bn)),\qquad
\operatorname{Rise}_b(P)=\{n:C_{b,P}(n+1)>C_{b,P}(n)\}.
$$

一般定理 [rise_interior_iff](IMark/Research/Transfer14RightRise.lean) 说明，$P$ 的 $b$ 进制有效数字极限集含有非退化区间，当且仅当 $\operatorname{Rise}_b(P)$ 也有这个性质。这里说的区间，是指存在一个正区间，其中每个开子区间在乘以任意大的某些 $b^k$ 后都能碰到集合。正向结论保留同一个区间。

证明只用观察一个变化量。令 $[n\in P]$ 为 0 或 1，则

$$
C_{b,P}(n+1)-C_{b,P}(n)
=\sum_{i=0}^{b-1}[bn+i\in P]-[n\in P].
$$

如果某个位置没有增长，子下标 $bn+i$ 中至多一个命中，有一个命中就迫使父下标 $n$ 命中。假如整个子区间从某个尺度起都没有增长点，就能先在两个不同子区间中找到更深的命中，再各自沿除以 $b$ 取整的方向回推，迫使同一个父下标有两个命中的子下标。反方向从增长点选取一个命中的子下标，误差至多 $b-1$。

把这个定理用于 S23。固定任意 $q\ge1$，取 $b=3^q$。从 $R$ 开始反复施加 $\operatorname{Rise}_b$，**任意固定的正阶结果无限，当且仅当逐点收敛**。若逐点收敛，上一节的 $60j+41$ 命中下标具有三进制内点，映射 $j\mapsto3j+2$ 把这一性质带到 $R$。若逐点失败，则存在共同阈值 $B$ 与一个正整数 $s$，使

$$
\#(R\cap[n,3^q n))=q s\qquad(n\ge B,\ q\ge0).
$$

这是因为两个非零余数的子下标最终都不命中，剩下的下标满足 $3j\in R\iff j\in R$。于是三倍区间的计数从某处起恒定，把相邻的三倍区间相加即可。所有正阶增长集合在同一 $B$ 之后都为空。见 [RightLayers](IMark/Research/Transfer14RightLayers.lean) 的 `layer_iff`、`rise_iff_pointwise` 和 `failure_iff_constant`。

## 4. S23 的另一条失败路线，十二倍数上的长空档

令 $T=\{i:Z(12i)\}$。说 $[A,B]$ 是空档，指这个闭区间与 $T$ 没有交点。一个长空档会同时约束原下标尺度和两个更小的尺度。

**原下标尺度。** 若 $B\ge A+104$，则有同一个 $r\in\{0,1,2,3,4\}$，使

$$
A+50\le x\le B-50 \quad\Longrightarrow\quad
\bigl(Z(x)\iff x\equiv r-2\text{ 或 }r+2\pmod5\bigr).
$$

注意右边检查的是堆 $x$，而空档假设检查的是堆 $12x$。[第一步](IMark/Research/Transfer14Twelve.lean) 在相邻的 18 位区间中固定一对缺失余数。[第二步](IMark/Research/Transfer14Shape.lean) 恢复其余零值并排除中心余数。若存在统一界 $c$，则每连续 $c+136$ 个采样下标至少有一个属于 $T$。

**两条商行。** [PairTest.long_iff](IMark/Research/Transfer14PairTest.lean) 证明，$T$ 有任意长的空档，等价于对每个长度 $L$ 都能找到一个满足 $3\mid x$ 的共同起点 $x$，使每个 $0\le j<L$ 的以下四个堆全部为零值。

$$
4x+30j+1,\quad 4x+30j+12,\quad
6x+30j+12,\quad 6x+30j+25 .
$$

若 $B\ge A+15k+97$，正向可取 $A+46\le x\le A+60$、$L=2k$。反向若 $L=3(k+2)$，就得到空档 $[x+2,x+15k+27]$。平移 $x$ 到 $x+15$ 时，两条商行分别向前移动 60 和 90，正好相当于两轮与三轮检查。

**无条件计数。** 任取半开区间 $[A,A+N)$，记 $C$ 为满足 $Z(x)$ 的下标数，$S$ 为属于 $T$ 的下标数。对 $d=2$ 或 $3$，再记 $T_d$ 为满足 $A\le dj<A+N$ 且 $j\in T$ 的下标数。则

$$
2N\le5C+140S+138,\qquad N\le113S+15T_d+112.
$$

第一式在每个空档使用原尺度的五周期图样，再按采样零值分段。第二式利用长空档强制的两条商行，在二分与三分尺度分别找回成等差数列的采样零值。不同空档不会重复计算同一投影。令 $A=1$，此时 $T_d\le S$，从而 **$12,24,\ldots,12N$ 中至少有 $\lfloor N/128\rfloor$ 个零值**。若 $[A,B]$ 与 $[dA,dB]$ 同为空档，则 $d(B-A)<112$。见 [ShapeScale](IMark/Research/Transfer14ShapeScale.lean) 和 [PairCount](IMark/Research/Transfer14PairCount.lean)。

如果空档长度无界，任意晚都能找到五个相邻的非零样本，这已足以推出逐点收敛。另一方面，每 $c+136$ 位必须命中的结论排除了任何统一界。因此该情形会产生任意大的有限等待时间跳变和精确递减区间。见 [PairTest.outcomes](IMark/Research/Transfer14Single60Joint.lean)。证明还没有把“不能同时出现两段对齐空档”加强为“单段空档长度有界”。

## 5. S23 的一个周期位置与统一收敛

### 投影权重的含义

投影权重 $w(n)$ 在零值处为零。在非零处，先各向左移动最少的若干个五步，直到可以除以 2 或 3。设 $a=n\bmod2$、$b=(2n)\bmod3$，则两个投影为 $h=(n-5a)/2$ 与 $t=(n-5b)/3$。这里按 Lean 的自然数规定，减法低于零时取零。递推为

$$
w(n)=1+\min\{2w(h)+a,\ 3w(t)+b\}.
$$

它度量沿这两种投影寻找零值的代价。已有的 [OffsetGrid](IMark/Research/OffsetGrid.lean) 结果表明，权重无界足以排除统一收敛。单独的权重有界条件是否足以保证统一收敛仍有待证明。

### 一个右邻全为零的等差数列

在 S23 中，$Z(1)$ 成立。假设某个 $D>0$ 使 $Z(Dn+1)$ 对每个 $n\ge0$ 都成立。令 $x=Dn$，$n>0$。由于可以减 2，$Z(x-1)$ 不成立。更一般地，假定所有这样的左邻均非零且权重有界，若 $x\bmod3\ne2$，则

$$
Z(12x-14),\qquad Z(8x-9),\qquad Z(12x-13).
$$

它们依次阻断 $24x-28,24x-27,24x-26$。这三个连续位置已经足够让所有零值猜测合并。若 $3\mid D$，每个下标都能用。否则至多跳过一个下标。[LeftStep](IMark/Research/Transfer14LeftStep.lean) 得到下表中的统一界。

| 条件 | 零值层上界 | 完整 Grundy 值上界 $U(D)$ |
| --- | --- | --- |
| $3\mid D$ | $24D+2$ | $48D+689$ |
| $3\nmid D$ | $48D+2$ | $96D+689$ |

[RightPeriods](IMark/Research/Transfer14RightPeriods.lean) 进一步证明，只要第一处正零值沿 $1+Dn$ 重复，长度为 $L>0$ 的正前缀就会在某个 $p\le6DL^2$ 的所有非负倍数后完整重复，且 $D\mid p$。即对 $1\le t\le L$，所有 $n\ge0$ 都有 $Z(pn+t)\iff Z(t)$。不同 $L$ 可有不同的周期。这种每个正位置各有重复周期的性质称为单侧 Toeplitz 性，在这里与存在一条完整的右邻零值数列等价。

### 从最终周期区分两个分支

假设真实的 $Z(Dn+1)$ 从 $n=A$ 起以 $p>0$ 为周期。任选 $m$ 使 $pm\ge A$，检查 $G(Dpm+1)$。

* **等于零。** 同一周期从 $n=0$ 已生效，正前缀具有上述重复性质，完整统一界为 $U(Dp)$。
* **不等于零。** 该值的非零性沿整个二三倍数轨道延续，迫使投影权重无界。于是没有统一界，且从 $A$ 起，$Z(Dn+1)$ 恰好发生在堆数模 5 余 2 或 3 的位置。

这是 [Period.dichotomy](IMark/Research/Transfer14RightCriterion.lean) 的条件判据。一次取样能区分两支的前提是已经证明整个无限尾部都服从该周期。

负分支的模 5 限制来自[两局通用的定理](IMark/Research/Transfer14RightTail.lean)。若权重无界，任意非负偏移 $t$ 上的 $Z(Dn+t)$ 一旦最终以 $p$ 为周期，就有 $5\mid Dp$，且整个给定尾部的零值恰好落在堆数模 5 余 $u$ 或 $v$ 的位置。证明把同一个样本沿 $5p$ 的整数倍平移，分别在 $x,2x,3x,4x$ 附近的四段普通五周期中读取。四个答案相同迫使 $x$ 被 5 整除。

对于 S23 的 $D\in\{1,2,4,5,10,20\}$，第 3 节的 $20j+1$ 无穷多个零值排除了负分支。两种输赢在每条这样的采样线上都出现无穷次。若存在最终周期 $p$，它从第一项就成立，并且 $Dp$ 必须超过第 6 节中对应余数的步长上限。这里没有假定任何一条采样确实具有最终周期。

### 从两段禁止的开局复制得到更强的周期整除条件

这一节仍在讨论 S23。记 $M=2^8\cdot3^6=186624$。若 $D\mid20$ 且 $Z(Dn+1)$ 从某个下标起有正周期 $p$，令 $X=Dp$ 为堆大小上的实际周期差，则

$$
M\mid X,\qquad X\ge1306368,\qquad
5\mid X\ \Longrightarrow\ X\ge4665600.
$$

**特别地，$Z(20n+1)$ 的每个最终正周期 $p$ 都必须满足 $46656\mid p$ 且 $p\ge233280$。** 这里没有断言任何一个这样的周期存在。

关键是两个关于真实开局的无条件排除定理。只检查 $t=1221,1241,\ldots,4441$ 这 162 个位置。对任意 $b\ge30$，若偏移量 $Y=Mb+M/2$ 或 $Y=Mb+2M/3$，就至少有一个所检位置的 $Z(Y+t)$ 与 $Z(t)$ 不同。两张商表的内部原点为 $\lfloor Y/(2^i3^j)\rfloor$。两种余数都把每张表中每层的整除相位固定下来，因而一次证明覆盖所有 $b$。

由 [RightTwenty.periodic](IMark/Research/Transfer14RightTwenty.lean)，上述周期假设先给出从下标 0 起的纯周期。于是每个 $X$ 的正倍数都必须复制这 162 个位置。若 $256\nmid X$，可取正整数 $a\le93312$ 使 $Xa\equiv M/2\pmod M$。若 $729\nmid X$，则可取 $a\le124416$ 使 $Xa\equiv2M/3\pmod M$。两种情形都可把 $a$ 再加 $30M$，使商达到 30 而余数不变。因此即使只假设全部 $1\le a\le5723136$ 都复制了该段，也能推出 $M\mid X$。

最后，已有的[真实零值证书](IMark/Research/Neighbours23Giant.lean)给出 $Z(5\cdot2^{63}\cdot3^{93}-1)$。纯周期使每个 $X$ 的正倍数加一处均为零，所以相应的减一处必须非零。故 $X$ 不整除 $5\cdot2^{63}\cdot3^{93}$。写 $X=Mk$，即排除 $1\le k<7$，以及 $5\mid k$ 且 $k<25$ 的全部情形。

见 [PeriodClock.clock](IMark/Research/Transfer14RightClock.lean) 与 [挑选倍数的算术证明](IMark/Research/Transfer14RightClockArithmetic.lean)。这里的整除结论约束的是任意候选周期，不需要预先规定搜索上限。

## 6. 左邻零值的正下密度与两个长分歧窗口

记 $C_-(D,N)$ 为 $1\le n\le N$ 中满足 $Z(Dn-1)$ 的下标数。若 $Dr>1$ 且 $Z(Dr-1)$，则

$$
C_-(D,N)\ \ge\ \left\lfloor\frac{\max(0,N-r)}{M}\right\rfloor.
$$

* 若 $5\nmid D$，取 $\rho(D)=39003(30D+714)$，可用 $M=108\rho(D)^2(Dr-1)^2$。
* 若所有权重都小于 $R$，任意正步长都可用 $M=72R^2(Dr-1)^2$。

这两种条件满足任一种时，存在一次左邻零值就等价于存在固定 $K>0$ 使每个 $N$ 都有 $\lfloor N/K\rfloor\le C_-(D,N)$。因此若权重有界却没有统一界，则每个正步长的左邻零值都有正下密度，常数可依赖步长。证明在复制正前缀时直接利用被复制的偏移本身提供的整除性，这让所需的投影矩形缩小了 144 倍。见 [LeftStepPull](IMark/Research/Transfer14LeftStepPull.lean) 与 [LeftStepDensity](IMark/Research/Transfer14LeftStepDensity.lean)。

还可以从两段已验证的长分歧中找到最初的一次命中。取 $H=(5\cdot2^{63}\cdot3^{92})/24$。将[两段分歧](IMark/Research/SparseRayResults.lean)换算到三连阻断所需的坐标，得到

$$
[H-91851,H+39377],\qquad[3H-95872,3H+67714].
$$

若 $x=Dn$ 落入任一窗口且 $x\bmod3\ne2$，则第 5 节的三连阻断不能出现。在 $5\nmid D$ 时，[有限候选表](IMark/Research/Transfer14LeftStepFinite.lean) 迫使某个 $Z(Dr-1)$ 成立，其中 $Dr>1$ 且

$$
n-48363720\le r\le48\rho(D)^2n.
$$

这一结论适用于合格窗口元素的任意大因子，只需该因子不被 5 整除。新表只用 $24x$ 处的一次右邻命中就能向下产生三处所需零值，最大检验倍率降为原表的 $1/36$。

令 $b=D\lfloor H/D\rfloor$。只需考虑 $b,b+D,3b,3b+D,3b+2D,3b+3D$ 六个候选。对下表中的每个步长，符号不等式保证至少一个合格候选，证明无需逐个枚举步长。于是 [LeftStepWindows](IMark/Research/Transfer14LeftStepWindows.lean) 得出如下保证。

| $D$ 模 3 的余数 | 保证有左邻零值及正下密度的范围 |
| --- | --- |
| 0 | $1\le D\le163587$ |
| 1 | $1\le D\le107002$ |
| 2 | $1\le D\le81797$ |

**若 $5\nmid D$，上表无条件成立。若 $5\mid D$，上表需要权重有界。** 若已经有第 5 节的右邻周期正分支，则权重有界且步长 $Dp$ 完全缺少左邻零值，因而 $Dp$ 必须超出对应的一行。

## 7. 两局的短重置与 S14 的开局复现

触发重置时，从任意二值初始历史出发的递推都会合并。把一次除法阻断记为 1，未阻断记为 0。初始猜测占用 $n,\ldots,n+v-1$，第一次更新在 $n+v$。下表给出最少更新次数、相应的阻断序列和一个只看真实值就能保证出现该序列的充分条件。

| 游戏 | 最少更新次数 | 阻断序列 | 从 $n$ 开始的观察 | 已验证起点 |
| --- | --- | --- | --- | --- |
| S14 | 7 | `1001001` | 偏移 0、3、6、10 非零，8 为零 | 50 |
| S23 | 3 | `111` | 连续六个位置非零 | 47 |

这些是最快的合并。若信号能在任意晚的位置出现，则逐点收敛。若每个闭区间 $[a,a+C]$ 都含有信号起点，则完整数值统一界可分别取 $C+500$ 与 $2C+691$。在 S14 中，连续四次更新至多两次受阻断。否则至少两次来自同一除数，迫使两个相邻的商都是零值，这与减 1 规则冲突。利用这条限制才能确定表中的最小长度。见 [Observation](IMark/Research/Transfer14Observation.lean)。

还有一种恢复信号的办法。取正整数 $x$，在 $y=2^i3^jx$ 的每个格点检查一次 $Z(y+3-u)$，其中 $0\le i\le k+1$、$0\le j\le k$。如果全部通过，那么从 $2^{k+1}3^kx$ 之后起，前 $2^kv$ 个正偏移的零值情况和真实开局相同。每多一层，两个商行能保证的复制长度就翻倍。中心位置本身不必一致。

* 对 $k=5$，若每个 $[A,A+C]$ 都有合适的 $x$，可将上表的信号间隔参数换成 $15552(C+1)+n_0$，其中 $n_0$ 是表中已验证起点。
* 若任意大的 $k$ 都有正整数见证，记作 `Deep`。这足以推出逐点收敛。若再假设某个进制下有有限自动机准确识别零值，则可推出统一收敛。

见 [ObservationCopy](IMark/Research/Transfer14ObservationCopy.lean) 与 [ObservationAutomatic](IMark/Research/Transfer14ObservationAutomatic.lean)。

### S14 只需沿一条线检测

[History.deep_iff_lines](IMark/Research/Transfer14ObservationCross.lean) 把 S14 的 `Deep` 转成两项一维测试。两者之中只需有固定的一项对所有 $k$ 都有见证。

1. **三倍链。** 存在 $x>0$，使所有 $n=2^{k+3}3^{j+1}x$、$0\le j\le3k+1$ 都满足 $Z(n-3)$ 与 $Z(n-5)$。
2. **公比为 $3/2$ 的链。** 存在 $x\ge705$，使每个 $n=2^{2k-j}3^jx$、$0\le j\le2k$ 左边 182 位都符合 [oddWord](IMark/Research/Transfer14ObservationProfile.lean) 指定的图样。最低位对应 $n-1$，1 表示零值。

两条链来自开局复现方阵中的两种可能结构。在 [ObservationFan](IMark/Research/Transfer14ObservationFan.lean) 中，向左一位的零值沿格点传播，每次把二的指数减一，三的指数可以加一或减一。提取内部方阵后，左邻要么全非零，要么按两指数之和的奇偶性交替为零，且中心与左邻恰有一个为零。前者能用三倍链恢复，在三个相邻链点同时满足第一项条件时，中间点除以 2 也满足条件。后者用两段有限历史交替恢复，182 位与 350 位相互推出。每次只需检查四个未知初始位的 16 种选择。

### S14 统一收敛要求足够多的八连零值

称 $m,m+5,\ldots,m+35$ 全部为零值为一组八连。若存在统一界 $c$，则有

$$
K=\operatorname{limit}(c)\le72\cdot6^7\cdot432^6(c+44)^{11}.
$$

对每个正整数 $x$，存在 $s=2^a3^b\le K$，其中 $a,b\ge3$，使一组八连的起点 $m$ 与 $sx$ 模 5 同余，并满足 $sx-205\le m\le sx+285$。以 $N$ 为最后一个允许的堆，起点被 5 整除和不被 5 整除的两类八连各可选出至少 $\lfloor \max(0,N-320)/(150K)\rfloor$ 组，同类中选出的起点间距至少 374。

证明利用向六分之一和十二分之一两个方向的传播。若局部找不到八连，就会形成一片能维持分歧的内部方阵。方阵过大会与给定的 $c$ 冲突。这给出[八连覆盖](IMark/Research/Transfer14FrontEight.lean)和[多项式上界](IMark/Research/Transfer14FrontEightScale.lean)。[方向引理](IMark/Research/Transfer14FrontEightCone.lean) 允许更一般的非负整数方向 $(a,b),(c,d)$，条件为 $bc=ad+1$。[同步选择](IMark/Research/Transfer14FrontEightSchedule.lean)还能对可数多个有限覆盖各固定一种选择，使任意有限前缀保留共同尺度性质。

## 8. 两种足以排除统一界的长零值图样

第一种只需要主行。设 $A\ge2592$ 且 $6\mid A$，在每个 $n=A+30j$、$0\le j<L$ 处检查下表。最后一列的选择可以逐块变化。

| 游戏 | 必须为零的偏移 | 至少有一处为零的偏移 |
| --- | --- | --- |
| S14 | 14 | 6、11、21 |
| S23 | 2、3 | 12、17、22 |

如果每一块都通过，则统一界必须满足 $30\max(0,L-75)+v\le c$。因此，若有统一界，在任何 $[A,A+c+2280]$ 内，模 5 的每种余数上都得有一个 6 的倍数起点不通过测试。见 [SingleRow.bound](IMark/Research/Transfer14BandRow.lean)。

第二种只需要部分商行。对 $h\ge5$，定义 `Guard(h,L)` 为以下条件。凡是 $45\le t$、$2t\le720+5L$ 且 $t$ 模 15 属于指定集合的位置，都有 $Z(54h+t-60)$。S14 取 {6,9}，S23 取 {2,3,8,12}。

在该条件下，从 $108h$ 开始的预测，若在 $108h+10+5k$、$0\le k\le L$ 为零，所有更早的同列位置也必须为零。全 1 初值却在这些位置始终给出非零。因此只要第 $k$ 个位置的真实值为零，就有 $10+5k<c$。还可以不指定真实末端值。若 `Guard(3h,L)` 与 `Guard(h,⌊L/3⌋)` 同时成立，则 $5L<4c+20$。见 [BandPump](IMark/Research/Transfer14BandPump.lean) 与 [BandPumpPair](IMark/Research/Transfer14BandPumpPair.lean)。

任一测试如果有任意长的合格区段，都能排除相应的统一界。目前证明了测试的充分性，区段是否可以任意长仍然未知。

## 9. 不需要收敛假设的计数与预测限制

沿用 $\rho(D)=39003(30D+714)$，设 $B(D)=2\rho(D)^2$。两局都满足以下结果。对每个 $5\nmid D$ 的正步长，

$$
\#\{1\le m\le N: Z(Dm)\}\ \ge\
\left\lfloor\frac{N}{15B(D)}\right\rfloor
\ \ge\ \left\lfloor\frac{N}{25261733652174720D^2}\right\rfloor.
$$

排除 $5\mid Dm$ 的位置后仍至少有 $\lfloor N/(60B(5D))\rfloor$ 次命中。若模数 $D$ 与起始余数 $A$ 至少有一个不被 5 整除，还可以考察 $A$ 经反复乘 2、乘 3 所能到达的全部余数。前 $N$ 个正整数中，落在这组余数上、非 5 倍数且值为零的位置至少有 $\lfloor N/(60DB(5D))\rfloor$ 个。这是对整个余数集合的估计，不能直接拆分给每个余数。

[证明](IMark/Research/Transfer14Coprime.lean)在投影矩形的角点分两种情况。权重较小时，直接找回一个零值。权重较大时，局部出现足够长的普通五周期区段，在其中按指定步长寻找同余的零值。平移量对全部输入固定，再用[轨道计数](IMark/Research/Transfer14CoprimeCount.lean)控制重复。

这也限制了预测器。对 $b=2$ 或 $3$，真实零值 $Dm$ 总能与非零的 $bDm$ 配对。任取预测函数 $f$，记 $E(N)$ 为前 $N$ 个正下标上预测零与非零出错的次数，$X(N)$ 为同一范围内满足 $f(Dm)=0$、$f(bDm)\ne0$ 的次数，则

$$
E(N)+X(\lfloor N/b\rfloor)\ge\left\lfloor\frac{N}{15bB(D)}\right\rfloor.
$$

不同真实零值产生的配对互不相交。每一对要么有错误，要么预测器必须改判。特别地，若某个二进制或三进制有限自动机在每个正前缀后不断追加 0 时最终稳定，则它在上述每个步长上都有正下密度的错误。[CoprimeErrors](IMark/Research/Transfer14CoprimeErrors.lean) 也证明，若存在进制 $b>1$ 且 $5\nmid b$ 的精确自动机，则有共同的 $e>0$，使正比例的下标沿 $b^{ek}Dm$ 对所有 $k\ge1$ 都命中。这里仍允许其他类型的有限自动机。

## 10. 有限商行上不能直接外推的两件事

这里的四份表都是**有限边界模型**。对每局保留 $0\le i,j\le3$ 的 16 条内部行，第 $(i,j)$ 行取周期 $6480/(2^i3^j)$。各内部行严格满足二值递推，且除以 2 再除以 3，与反过来除到达同一商行。边界外有 8 行数据可以自由指定。

1. [下层同步不保证顶层同步](IMark/Research/Transfer14PeriodicExamples.lean)。15 条严格商行从任意起点都能在 4000 步内合并，16 条内部行在每个模 5 余数类中都有零值与阻断。顶行仍有两条不同的解，每个长度为 $v$ 的窗口中都有分歧。
2. [全部同步不保证每个余数都命中](IMark/Research/Transfer14PeriodicPairExamples.lean)。全部内部行从任意起点都能在 6700 步内合并。顶行的 5 倍数与二分行模 5 余 $u$ 的位置全部为零。虽然每条内部行中每对相差 $u$ 的余数至少有一类出现零值，顶行的余数 $u,v$ 却永远不出现零值。

这些表说明，只验证相邻有限层的同步与余数分布，并不足以推出真实游戏的全局结论。尚未证明给定的边界行可以继续延伸，或能与原游戏的固定开局相容。

## 11. 复核方式与证明入口

从仓库根目录运行下列命令。Lean 版本见 [lean-toolchain](lean-toolchain)。如果只想从最主要的采样结论读起，先构建 [Transfer14RightLayers](IMark/Research/Transfer14RightLayers.lean)，它也会导入第 2 至 6 节中除最后的周期整除结论外的结果。后者单独从 [Transfer14RightClock](IMark/Research/Transfer14RightClock.lean) 进入。

~~~powershell
lake build IMark.Research.Transfer14RightLayers IMark.Research.Transfer14RightClock
lake env leanchecker IMark.Research.Transfer14RightRise IMark.Research.Transfer14RightLayers --verbose
~~~

其余入口按主题分组。下列命令与上面的构建命令合起来覆盖这组研究涉及的 95 个模块。`lake build` 会按导入关系构建所需依赖。`leanchecker` 独立回放指定的已编译模块，第二条命令展示的是只回放两个入口文件的用法。

~~~powershell
lake build IMark.Research.Transfer14ObservationCross IMark.Research.Transfer14FrontEight
lake build IMark.Research.Transfer14BandPumpPair IMark.Research.Transfer14BandRow
lake build IMark.Research.Transfer14CoprimeCount IMark.Research.Transfer14CoprimeErrors
lake build IMark.Research.Transfer14PeriodicExamples IMark.Research.Transfer14PeriodicPairExamples
~~~

局部有限证明使用[归结检查器](IMark/Research/Transfer14Check.lean)。求解器提供一系列可检查的推导，Lean 检查每次归结并验证从游戏走法到输入子句的对应关系。覆盖所有自然数的结论还需要上文的区间传递、算术或归纳证明。

若要独立检查有限数据，可用 Node.js 22 或更高版本。脚本只读取仓库中的 Lean 源文件，无需安装第三方包或求解器。

~~~powershell
node scripts/replay-transfer-all.mjs
node scripts/replay-transfer-clock.mjs
~~~

[第一条命令](scripts/replay-transfer-all.mjs) 顺序执行十项检查。[第二条命令](scripts/replay-transfer-clock.mjs) 另行重算开局前 4442 位并核对两份周期整除证书。也可以单独运行任意一项，例如 `node scripts/replay-transfer-right41.mjs`。下表九类脚本均重建原始子句，检查每次归结并以空子句结束。

| 独立脚本 | 对应结论 | 证书数 | 证书行数 | 二元归结次数 |
| --- | --- | --- | --- | --- |
| [books](scripts/replay-transfer-books.mjs) | 八连及两类长带 | 7 | 26396 | 514009 |
| [twelve](scripts/replay-transfer-twelve.mjs) | 十二倍数空档 | 1 | 3081 | 44579 |
| [shape](scripts/replay-transfer-shape.mjs) | 五周期图样 | 1 | 1651 | 32906 |
| [pair-test](scripts/replay-transfer-pair-test.mjs) | 四条同时命中的数列 | 1 | 2342 | 49747 |
| [single60](scripts/replay-transfer-single60.mjs) | 三连到六十步采样 | 2 | 311 | 6785 |
| [window](scripts/replay-transfer-window.mjs) | 单中心到六十步采样 | 3 | 3302 | 80777 |
| [right20](scripts/replay-transfer-right20.mjs) | 20j+1 | 1 | 1835 | 47564 |
| [right41](scripts/replay-transfer-right41.mjs) | 60j+41 | 1 | 5963 | 147900 |
| [clock](scripts/replay-transfer-clock.mjs) | 两个禁止的周期余数 | 2 | 13626 | 225576 |
| 合计 | | 19 | 58507 | 1149843 |

另两项分别检查[四份周期网格](scripts/replay-transfer-grids.mjs)与[十项有限历史测试](scripts/replay-transfer-history.mjs)。这些脚本用于独立核验有限数据。定理的量词、初始条件和无限情形的证明以 Lean 源文件为准。
