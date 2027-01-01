# 改变两个减法步长，哪些游戏会收敛？

[首页](README.md) · [参数计数](IMark/Research/ParameterDensity.lean) · [逐点与统一的分离例](SEPARATION.md) · [其他参数族](FAMILIES.md) · [复核](VERIFY.md)

固定除法为 2 和 3，允许恰好整除时使用。任取两个正整数 $u<v$ 作为减法。起点 $a$ 之后的前 $v$ 个位置可在各自的合法范围内猜值，随后减法用自己的预测，除法用真实值。若有一个常数 $c$ 使每个起点、每个合法猜法在 $a+c$ 起全部正确，称这对参数**统一收敛**。$c$ 可以依赖参数对。

## 1. 两种结局各占正比例

在所有 $0<u<v<N$ 的整数对中，令 $N$ 趋于无穷。[Union.proportions](IMark/Research/ParameterUnion.lean) 给出两个总体下界。

| 性质 | 所占比例的下极限至少为 |
|---|---:|
| 有统一上界 | $163/29160$，约 $0.559\%$ |
| 无统一上界 | $917/2160$，约 $42.454\%$ |

“下极限至少为 $p$”在这里有一个不涉及小数的表述。取任意小于 $p$ 的非负有理数 $r/s$，从某个 $N$ 起，在每个范围内都能列出超过 $r(N-1)(N-2)/(2s)$ 个互不重复且具有该性质的参数对。这正是 Lean 中的 [Lower](IMark/Research/ParameterTiles.lean)。没有断言比例有极限，也没有断言所列下界最优。

### 怎样处理交集

**有统一界的两份清单互不相交。** [第 4 节](#4-正例来自哪里)的多项式上界清单里，一个步长能被 3 整除而不能被 9 整除，另一个能被 9 整除。加入[两步长中因子 3 的个数相同且为正的完整分类](ODD-ORDER.md)，其中的正例绝不会与前一份重合。由此得到

$$
\frac{11}{5832}+\frac1{270}=\frac{163}{29160}.
$$

**无统一界的清单有交集。** [双偶数及旧的奇数余数条件](EVEN-ALIGNED.md)已给出 $13/54+13/72=91/216$。等正阶分类中无界的参数占全部参数的 $7/135$，其中有些已经被这两份清单计入。只加入两步都为奇数、模 4 同余、含有同样多个因子 3 且至少各含一个的无界参数。它们逐项避开了前面的两组条件。

把约去公共 3 的幂后的步长写成 $x,y$。在第一层按模 12 计，新加入 4 个余数对。在第二层按模 36 计，新加入 12 个。所有更深的层可由同时乘 9 不重不漏地获得。和[完整分层计数](ODD-ORDER.md#7-所有参数中占多大比例)一样，这给出

$$
\frac{81\cdot4+12}{80\cdot36^2}=\frac7{2160},
\qquad \frac{91}{216}+\frac7{2160}=\frac{917}{2160}.
$$

见 [extra、uniform 和 fails](IMark/Research/ParameterUnion.lean)。[独立程序](scripts/replay-parameter-union.mjs)重新枚举各个余数方格，检查通分和交集条件。

### 较早的有限清单

[ParameterTiles.coexistence](IMark/Research/ParameterDensity.lean) 的两个下界分别为 $11/5832$ 和 $59/144$。它们来自下面的有限清单，其中正例还有统一形式的显式期限。

* 令 $k=\lfloor N/1296\rfloor$。[正例清单](IMark/Research/CongruenceGrid.lean)中有 $1584k^2$ 对，可取 $c=5160uv(v-u)$。[另一张清单](IMark/Research/CongruenceDensity.lean)中有 $264k(k-1)$ 对，只需 $c=688v$，对应下比例 $11/34992$。
* 令 $h=\lfloor(N-1)/144\rfloor$。[反例清单](IMark/Research/ParameterDensity.lean)中有 $4248h(h-1)$ 对。将步长范围按每 144 个数分块，让小步长所在块严格早于大步长所在块。每对块包含 $144^2$ 种余数组合。[余数表](IMark/Research/ObstructionTiles.lean)中有 8496 个位置能用下文的不收敛定理排除，所以总数是 $8496h(h-1)/2$。

有限表只记录算术条件。它的每个标记都有对任意大小参数成立的证明。

## 2. 两个无限不收敛族

下列两个结论都不限制步长比例。

| 条件 | 结论 | Lean |
|---|---|---|
| 两步都被 3 整除，且一奇一偶 | 无统一上界 | [ThirdOrbit.mixed](IMark/Research/ThirdMixed.lean) |
| 两步都是偶数，且能连续除以 2 的次数不同 | 无统一上界 | [EvenOrbit.mixed](IMark/Research/EvenMixed.lean) |

对双偶数步长还有更强的[必要条件](EVEN-ALIGNED.md)。特别是 $u=2$ 且 $v>2$ 为偶数时，有统一界当且仅当 $v\equiv 2\pmod{24}$，此时可取 $13v$。

例如 $(3,12)$ 属于第一行，$(4,24)$ 属于第二行。第二行在 Lean 中写为 $u=ka,v=kb$，$k$ 是正偶数且 $a+b$ 是奇数。对满足表中条件的数，取 $k$ 为最大的公共 2 的幂即可。

### 两个证明共用的局部规律

令 $w=u+v$，用 $G(n)=0$ 表示先手必败，$G(n)\ne0$ 表示先手必胜。若某格 $n$ 是零分，$n+u$ 和 $n+v$ 就必定非零，因为它们能减回 $n$。于是只要 $n+w$ 不能除到一个零分，就有 $G(n+w)=0$。只要中间两格已经进入更新区，同一规律也适用于预测。[Tracks](IMark/Research/Tracks.lean) 还给出如下推论。

假如有统一界 $c$，取 $n\ge v-1$。若 $n+w,\ldots,n+cw$ 这些间距为 $w$ 的位置都没有除法零点，便有 $G(n+cw)=0$。在 $n$ 处结束一段全 0 初值，最后的 0 会一直复制到该位置，届时必须和真实值相同。

下面的“段”都沿步长 $w$ 取样。段长按采样点个数计算。

### 两步都是 3 的倍数，和为奇数

取不被 3 整除的起点 $x$，整段都不可能除以 3。现在只剩除以 2。

先构造任意长的全胜段。假设偶数 $x\ge2w$ 开始有 $2H$ 个全胜位置。观察 $2x-w+2iw$，$0\le i\le2H$。这些是奇数，不受除法阻断。相邻两项之间的偶数 $2x+2iw$ 的一半是原来的全胜位置。因此只要观察到一个零，后面的零就会一路复制。

看中间项即可。若它非零，则前 $H+1$ 项都是胜局。若它为零，则后 $H+1$ 项都是败局，统一加上那个偶数减法步长，就变成 $H+1$ 个奇数胜局。每个奇数胜局之前相距 $w$ 的偶数也必为胜局，否则零能复制到该奇数。这样得到连续 $2H+2$ 个胜局。

从空段出发可以一直增长。[ThirdGrowth](IMark/Research/ThirdGrowth.lean) 甚至给出起点范围。给定下限 $N$，可取 $x\ge N$ 且 $x+2(H+1)w\le(4w+6N+2)2^H$。

反设存在统一界 $c$。取 $H>w$ 且 $H\ge c+2$。若 $x$ 开始有 $H$ 个胜局，则 $2x+(c+1)w$ 开始有 $H$ 个败局。因为对应的半商都还在原段内，逐点应用上面的局部推论即可。

反过来，将全败段平移 $u$ 或 $v$ 都能得到全胜段。再翻倍又得到两个全败段。从起点 $y$ 出发，两种新起点分别是 $2(y+u)+(c+1)w$ 和 $2(y+v)+(c+1)w$。按二进制选择分支，可以得到起点相差 $2t(v-u)$ 的两个全败段，其中 $t$ 为任意非负整数。

取 $t=\lfloor(w+1)/4\rfloor$。因为 $w$ 为奇数，$4t=w\pm1$。于是 $2t(v-u)$ 模 $w$ 等于 $\pm u$。选取两段内的第 $u$ 和第 $2t$ 个偏移，就得到两个相差 $u$ 的零分位置，矛盾。见 [ThirdFinite](IMark/Research/ThirdFinite.lean)。

若一条这样的列从某处起输赢恒定，还能直接构造永久出错的合法全零初值。见 [ThirdOrbit](IMark/Research/ThirdOrbit.lean) 和[奇数子列](IMark/Research/ThirdOdd.lean)。全族结论只需长度无界，允许各段起点不同。

### 两步都是偶数，公共的 2 因除尽后和为奇数

若 $3\mid w$，在模 6 的单位余数中可以找出两条相差 $u$、都没有除法的列。统一收敛会迫使两列最终都是零分，矛盾。见 [SumSix.even_steps](IMark/Research/SumSix.lean)。

若 $3\nmid w$，从奇数出发就只剩除以 3。给定长度 $H\ge1$ 的全胜段，$3x+iw$，$0\le i<3H$，只在 $3\mid i$ 时可除以 3，商都是原来的胜局。于是这一段一旦出现零，后面全为零。在第 $H$ 个偏移分开，取前缀或平移后缀，就得到 $H+1$ 个胜局。初始的单个胜局总能在 1 和 $1+u$ 中找到。[EvenGrowth](IMark/Research/EvenGrowth.lean) 也证明，若有统一界 $c$，对 $H\ge c+2$，全胜段会把 $3x+(c+1)w$ 开始的同样多项变成全败段。

这次两个后继起点的差为 $3(v-u)$。继续分支后，已有的差乘 3，再加上 $-3(v-u),0,3(v-u)$ 三者之一。这是平衡三进制。因此可以使两个起点相差任意非负整数倍的 $3(v-u)$。形式证明 [pairs](IMark/Research/EvenMixed.lean) 只需对任意 $t$ 退到 $\lfloor(t+1)/3\rfloor$，无需引用进制展开定理。

写 $u=ka,v=kb$。$a+b$ 与 6 互素，故 $t=\lfloor(a+b+1)/6\rfloor$ 满足 $6t=a+b\pm1$。利用 $(a+b)u=aw$，两段中偏移下标 $a,3t$ 对应的两个零分位置恰好相差 $u$，再次矛盾。

## 3. 两个奇数步长的判据

本节假设 $u,v$ 都是奇数且 $u\bmod3\ne v\bmod3$。以下条件等价。

1. 存在统一收敛上界。
2. 每个固定起点都能纠正全部初值。
3. 同时满足以下四项整除限制，并存在某个 $L$ 使 $[L,L+2v)$ 中没有零分的偶数。

$$
 4\nmid u+v,\qquad 9\nmid u+v,\qquad
 9\nmid 3u+v,\qquad 9\nmid u+3v .
$$

第三条成立时可取 $c=18L+78v$。这段有限窗口保证此后永远没有偶数零点。第三条失败时，存在一种固定的 0、1 交替初值，从每个充分晚的起点开始，在此后每段连续 $2v$ 个石堆中都至少有一个偶数位置猜错输赢。见 [OddDichotomy](IMark/Research/OddDichotomy.lean)、[OddNine](IMark/Research/OddNine.lean) 和 [OddWitness](IMark/Research/OddWitness.lean)。

尚未给出对所有参数都能停机判定窗口是否存在的算法。$(3,7)$ 满足四项算术限制，但每个末位为 6 的数都是零点，所以没有这样的窗口。见[精确公式](IMark/Research/OddThreeSeven.lean)。反过来，$(1,3),(7,51),(33,49)$ 都有空窗口，却各自违反一项算术限制。

| $(u,v)$ | 最后一个偶数零点 | 已证统一上界 |
|---|---:|---:|
| $(1,5)$ | 18 | 642 |
| $(7,23)$ | 52 | 2334 |
| $(11,15)$ | 142 | 3474 |
| $(1,9)$ | 332 | 6696 |
| $(9,17)$ | 108 | 3288 |
| $(9,25)$ | 92 | 3624 |

[这些上界](IMark/Research/OddExamples.lean)未主张是最优值。上面关于逐点与统一等价的结论依赖模 3 不同这一前提。去掉它就有[反例 $(3,15)$](SEPARATION.md)。

## 4. 正例来自哪里

令 $x,y$ 是 $u,v$ 的一种排列。假设 $x$ 为奇数，$3\mid x$ 且 $9\nmid x$。以下余数条件中任一项成立时，[统一界](IMark/Research/CongruenceUnordered.lean)为 $5160uv(v-u)$。

$$
 y\equiv33x,\ 57x\ \text{或}\ 129x\pmod{432},
 \qquad\text{或}\qquad y\equiv9x\pmod{648}.
$$

每 1296 个数中有 144 个这样的 $x$，每个 $x$ 在每块里对应 11 个 $y$。其中 $9\mid y$、$9\nmid x$，排序不导致重复，得到第 1 节的正例清单。当 $x=u$ 且 $3u\le v$ 时，另有更紧的线性界 $688v$。

证明先处理非 3 倍数的石堆。在两个奇数步长都为 3 的倍数且模 4 同余的情形，从 $B=10uv(v-u)$ 起，非 3 倍数的石堆恰好在奇数处为零分。见[余数归纳](IMark/Research/ThirdResidues.lean)和[显式阈值](IMark/Research/ThirdWeight.lean)。之后用按余数分类的位表，记录各分值可能出现、可能缺失的情形。只要预测与真值仍有分歧，它们中较小的分值必在表中保留一条前驱。表为空时便得到统一上界。见[分值范围](IMark/Research/CongruenceTruth.lean)、[分歧传播](IMark/Research/CongruenceErrors.lean)和[证书](IMark/Research/CongruenceLift.lean)。

还有一族允许任意大的 3 的幂。若 $k\ge1$，$0<x<y$，$x$ 是不被 3 整除的奇数且 $x\equiv y\pmod{12}$，则减法 $u=3^k x,v=3^k y$ 有[统一上界](IMark/Research/ThirdAligned.lean)

$$
 c=6^k\cdot10uv(v-u)+22v .
$$

## 5. 余数表还用了哪些不收敛条件

* 若 $12\mid u+v$，则无统一界。若 $18\mid u+v$ 且 $3\nmid u$，也无统一界。见 [SumSix](IMark/Research/SumSix.lean)。更一般地，若 $3^a\mid u$、$3^{a+1}\nmid u$ 且 $18\cdot3^a\mid u+v$，则无统一界，见 [SumLayers](IMark/Research/SumLayers.lean)。
* 若 $u=ka,v=kb$，$k$ 为正偶数，$a,b$ 都是奇数且模 3 不同，则两种初值在每个奇数且不是 3 倍数的位置持续相反，或由无除法列排除统一收敛。见 [EvenScaleParity](IMark/Research/EvenScaleParity.lean)。

余数表只使用可在模 144 下识别的部分，包括偶数公因子 $k=2,4,8$ 的测试。它不会把未通过排除测试的参数自动归为收敛。

## 6. 两个减数有同样多的因子 3，且这个数为正

[奇数阶与偶数阶的完整分类](ODD-ORDER.md)覆盖所有 $k>0$，包括具有额外公因子的情形。取 $u=3^kx$、$v=3^ky$，且 $3\nmid x,\ 3\nmid y$。若 $k$ 是奇数，有统一界当且仅当 $x$ 是奇数且 $x\equiv y\pmod{12}$。例如 $(3,15)$ 和 $(3,195)$ 都没有统一界，前者却逐点收敛，后者有永久分歧。整个等正阶家族占所有步长对的 $1/18$，该家族内部有界的极限比例恰为 $1/15$。

### 偶数阶的证明思路

若 $3^k$ 整除 $u,v$，$3^{k+1}$ 对两者都不整除，且 $k>0$ 为偶数，则**存在统一上界当且仅当**

$$
 u,v\ \text{均为奇数},\qquad u\equiv v\pmod 4,\qquad 3^{k+2}\nmid u+v.
$$

设 $x=u/3^k,\ y=v/3^k$，也就是同时除去全部因子 3。等价的检验是 $x,y$ 都是奇数、模 4 相同且 $9\nmid x+y$。这里允许 $x,y$ 仍有其他公因子。见 [equal_even_order 和 even_classification](IMark/Research/OppositeEvenOrder.lean)。

| $u,v$ | $x,y$ | 结论 |
|---|---|---|
| $9,45$ | $1,5$ | 有统一界 |
| $45,225$ | $5,25$ | 仍有统一界 |
| $9,153$ | $1,17$ | 无统一界，约化后的和为 18 |
| $9,63$ | $1,7$ | 无统一界，模 4 不同 |

前三行约化后模 3 余数不同，最后一行余数相同。对满足三项检验的减数，若 $x,y$ 模 3 相同，直接使用 [ThirdLayers.family](IMark/Research/ThirdAligned.lean)。若两者模 3 不同，写 $x+y=6h$，则 $h$ 与 6 互素。设 $Z(n)$ 表示 $G(3^k n)=0$。困难在于排除任意晚的偶数 $n$ 仍有 $Z(n)$。

1. [关键余数类](IMark/Research/OppositeCritical.lean)把偶数零点归约到 $n\equiv6\pmod{12}$。在这列内，足够晚的零点能往回退 $12h$，所以一旦在某个模 $12h$ 的类上缺了一次，往后这个类都不会再有零点。只剩有限个类有可能一直为零。它们可以用 $n\bmod h$ 编号。
2. 对 $p=x,y$，[仿射回溯](IMark/Research/OppositeAffine.lean)给出从 $Z(18(n+p))$ 逆推 $Z(n)$ 的规律，另有乘数 162 的版本。模 $h$ 时相关映射都是置换。若某些类一直为零，对应集合在置换下封闭。两种平移之差为 $y-x\equiv-2x\pmod h$。因 $h$ 为奇数，便能消去平移，再利用 $18^2=2\cdot162$ 得到对乘 2 的封闭性。见 [ThirdAffine.closed](IMark/Research/ThirdAffineClosed.lean)。
3. 在这个集合里，[奇数零点会被排除](IMark/Research/OppositeLive.lean)，而晚期 3 倍数翻倍时一定改变输赢。写 $y-x=4^{b+1}d$，其中 $4\nmid d$。选取适当的 $n\equiv6\pmod{12}$，再按 $d$ 的奇偶选 $i=b$ 或 $b+1$。此时奇数 $2\cdot4^i n+x$ 的两个减法后继分别因翻倍规律和[低一层的除三阻断](IMark/Research/OppositePowers.lean)而非零，且这堆没有其他合法走法。于是得到一个本应被排除的奇数零点。见 [最终矛盾](IMark/Research/OppositeFork.lean)。
4. 所以一直为零的关键类为空。所有足够晚的偶数都非零，进而用[降秩和回溯](IMark/Research/OppositeSync.lean)得到统一期限。

本节的判据只需要算整除和余数。充分性给的是上界存在性。它没有声称每组参数的最小等待时间都已求出。

## 7. 复核

仓库根目录的 PowerShell 7 命令如下。

```powershell
lake build IMark.Research.ParameterDensity IMark.Research.ThirdAligned IMark.Research.OddDichotomy
lake build IMark.Research.OppositeEvenOrder IMark.Research.ParameterUnion
lake env leanchecker IMark.Research.ParameterDensity --verbose
lake env leanchecker IMark.Research.OppositeEvenOrder --verbose
node .\scripts\replay-parameter-union.mjs
node .\scripts\congruence-masks.mjs
node .\scripts\odd-ranks.mjs .\IMark\Research\OddRank.lean
node .\scripts\odd-prefixes.mjs .\IMark\Research\OddExamples.lean
```

四条 Node.js 命令作独立复算，Lean 证明不读取它们的输出。完整核验见 [VERIFY.md](VERIFY.md)。

原论文的两道星号题中，两个步长一奇一偶且不同时被 3 整除。这里没有据此判断它们是否统一收敛。
