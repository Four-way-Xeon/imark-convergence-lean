# 二倍、三倍方格与星号局的样本周期

[首页](README.md) · [取样定理](IMark/Research/PulseFirst.lean) · [三处读数](IMark/Research/PulseReachCount.lean) · [复核](VERIFY.md)

以下定理都在 Lean 中验证。两局按减法步长分为 1、4 和 2、3 两种，除法步长均为 2、3。记第一个减法步长为 $u$，$Z(t)$ 表示真实游戏值 $G(t)=0$，即局面 $t$ 先手必败。取样时从 1 开始编号，第一局 $R(n)=Z(30n-13)$，第二局 $R(n)=\neg Z(30n-7)$。

这两局是否存在有限的统一收敛上界仍未判定。以下所有周期判据都明确依赖于关于无限序列的假设。固定步长和有限次试验不能单独证明周期存在。

## 只检查一个周期倍数

**如果已经证明** $R(n)$ 从 $N$ 起以 $p>0$ 为周期，可以在 $N$ 后的第一个周期倍数 $n_0=p(\lfloor N/p\rfloor+1)$ 处检查一次。

| 观测结果 | 第一局 | 第二局 |
|---|---|---|
| $R(n_0)$ 成立 | 统一界可取 $180p+499$ | 统一界可取 $360p+689$ |
| $R(n_0)$ 不成立 | 有猜法永不纠正 | 有猜法永不纠正 |

[Lean 证明](IMark/Research/PulseFirst.lean)还给出更多信息。第一行中，$p$ 从第一项起就是周期。第二行中，从 $N$ 起每个被取样的 $R$ 都不成立。表中一格只判断对应游戏。两局不要求有相同的周期。

## 导入与复核

以下四个入口覆盖正文。末节的三处读数另有一个入口。各节里的构建命令可以独立运行。

```lean
import IMark.Research.ScaleChangeEquivalence
import IMark.Research.SmoothDrop
import IMark.Research.PulseTriple
import IMark.Research.PulseOddLimit
```

只检查已收录的 Lean 证书不要求额外的 Node.js 环境。独立重建脚本使用 Node.js 22 以上和 CaDiCaL 3.0.1，没有 npm 包依赖。以下示例在仓库根目录的 PowerShell 7 运行，`lake env` 让脚本使用 Lean 随附的求解器。每个脚本都可用 `--help` 查看用法，默认只读比对。不同版本的求解器可能产生同样有效而文本不同的证明。

## 有向二倍、三倍变化

导入 `IMark.Research.ScaleChangeDensity`，命名空间为 `IMark.Long.ScaleChange`。默认命令核验两份证书。附加 `--stats` 查看规模，附加 `--stdout 1` 或 `--stdout 2` 输出对应游戏的证书。

```powershell
lake build IMark.Research.ScaleChangeDensity
lake env node .\scripts\reproduce-scale-change.mjs
```

本节从 $n=1$ 开始编号。第一局用 $R(n)=[G(30n-13)=0]$，第二局用 $R(n)=[G(30n-7)\ne0]$。两列的首项分别是 17 和 23。记 $D(n)$ 表示 $R(n)$ 成立而 $R(2n),R(3n)$ 至少有一个不成立，记 $M(n)$ 表示三项不全相同。以下等价与计数对两局分别成立。

* `force`。取 $n\ge1$。若下表第 2 列中每个 $a$ 都满足 $R(an)$，则 $R(144n+1)$ 成立，且 $R(d(144n+1))$ 不成立。证明直接连接仿射游戏规则与两份有限归结证书，分别使用 154 和 104 条中间结论。没有假设 $R(n)$。

| 游戏 | 需要检查的 $a$ | $d$ |
|---|---|---:|
| 减 1、4 | 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36, 48, 54, 108 | 3 |
| 减 2、3 | 6, 8, 9, 12, 16, 18, 24, 32, 36, 48, 72, 96, 144 | 2 |

* `detect`、`closed_iff_empty`。从任何满足 $R(n)$ 的正编号出发，以下 11 个编号至少有一个满足 $D(m)$。
  $$
  m\in\{n,2n,3n,4n,8n,9n,16n,18n,36n,48n,144n+1\}.
  $$
  若前十处都没有这种变化，就能沿二倍、三倍逐层推出表中全部输入，最后一处因此必有变化。于是从任何给定阈值以后，$R$ 对二倍和三倍都封闭，当且仅当从该阈值以后 $R$ 为空。
* `pointwise_iff`、`pointwise_iff_diff`、`pointwise_iff_bounded`。逐点收敛等价于 $D(n)$ 无限多次成立，也等价于 $M(n)$ 无限多次成立。更精确地，从任意 $N$ 开始可只查 $N<m\le144(H(N)+1)+1$ 内的 $D(m)$，第一局取 $H(N)=144(216\max(20,\lfloor(N+5)/3\rfloor)+5)+2$，第二局取 $H(N)=54(24\max(8,\lfloor(N+2)/2\rfloor)+4)$。
* `finite_bound`、`mismatch_bound`、`leave_le`。用 $R_N,D_N,M_N$ 分别统计 $1\le n\le N$ 中满足三个条件的编号个数。以下不等式无需任何收敛假设。
  $$
  D_N\le R_N\le11D_{144N+1},\qquad D_N\le M_N\le3R_{3N}.
  $$
  原因是给定 $m$ 后，只要知道所用的 11 种比例中的哪一种，就能用整数除法恢复 $n$。最后一种比例也有 $\lfloor(144n+1)/144\rfloor=n$。
* `density_iff`、`mismatch_iff`、`density`、`no_uniform`。三种集合具有正下密度的条件互相等价。任一集合的下密度为零均排除统一上界。尚未判定实际下密度。

## 一个固定的仿射关系和方向覆盖三进制区间

导入 `IMark.Research.ScaleChangeReverse`，它包括 `ScaleChangeInterior`、`ScaleChangeRoute`、`Mirror17Anchor` 的相关证明和上一节。默认命令全文核对 `Mirror17AnchorBook.lean`，可选 `--stats` 或 `--stdout`。

```powershell
lake build IMark.Research.ScaleChangeReverse
lake env node .\scripts\reproduce-mirror17-anchor.mjs
```

仍按上一节从 1 开始编号。下面把 $G(5x)=0$ 称为中心 $x$ 命中。一个编号集合有“三进制内点”，是指存在某个正实开区间，其中每个开子区间在乘上任意大的一些三次幂后都会命中这个集合。Lean 用整数端点与三次幂来表述。每个子区间允许不同的指数序列。

* `Mirror17Anchor.at_anchor`。第一局若 $G(2160k)=0$，其中 $k\ge1$，则以下 17 个 $(a,j)$ 中有一个满足 $R(ak+j)$。
  $$
  (9,0),(18,0),(24,0),(24,1),(36,0),(48,0),(72,0),(72,1),(96,0),(96,1),
  (144,0),(144,2),(216,0),(288,0),(288,2),(432,2),(864,1).
  $$
  任取 $x\ge720$ 的命中中心。检查 $x$ 及其右侧最近的 432 的倍数。如果该倍数命中，就用本定理，否则在两者之间的段末使用 `Mirror17.at_end`。这样摆脱了原先“段末小于 $2x$”的乘性误差。
* `ScaleChange.project`、`locate`。两局任一命中中心 $x\ge720$ 都有 $1\le a\le864$、$b\in\{36,432\}$、$y\ge1$ 满足 $|ax-by|\le373248$ 且 $R(y)$。再用 11 个变化起点，就得到 $1\le A\le124416$、$m\ge1$，$|Ax-bm|\le53748144$ 且 $D(m)$。
* `reverse14`、`reverse23`。从任何 $R(n)$ 也能找到命中中心 $x$。第一局可取 $6n-50\le d x\le6n+21$，$d\in\{1,2,3,4,6,8,9,12,16,18,24,27,36\}$。第二局可取 $6n-241\le d x\le6n+118$，$d$ 在前表之外还允许 $32,48,54,64,72,81,96,108,144,162,216$。证明使用半径 24 和 120 的权重邻域以及最小代价公式。
* `pointwise_iff_residue`。对任意给定 $K\ge1$，逐点收敛等价于存在一个固定的 $d\in\{2,3\}$ 和一个固定的 $z<K$，使 $m\equiv z\pmod K$ 且 $R(m)$ 成立、$R(dm)$ 不成立的编号集合有三进制内点。`coloured` 允许任意有限着色。
* `fixed_iff` 还允许任意有限着色 $f(x,m)$。逐点收敛时，可将 $A,b,d$、误差 $Ax-bm$ 以及颜色 $f(x,m)$ 一次性固定，使符合这些条件的命中中心 $x$ 仍有三进制内点。反之，这种固定关系也推出逐点收敛。`pointwise_iff_interior`、`pointwise_iff_sample`、`pointwise_iff_mismatch` 分别给出 $D,R,M$ 三种集合的三进制内点判据。

## 中心与变化的计数等价，适用于任意进制的内点比较

`IMark.Research.ScaleChangeEquivalence` 包含 `ScaleChangeCounts` 和前述 `ScaleChangeReverse`。令 $C_N$ 表示 $0\le x<N$ 中满足 $G(5x)=0$ 的个数，$R_N$ 仍从 1 计到 $N$。不用收敛假设，`to_centres14`、`to_centres23`、`from_centres14`、`from_centres23` 证明以下四式。

| 游戏 | 从关键样本到中心 | 从中心到关键样本 |
|---|---|---|
| 减 1、4 | $R_N\le156 C_{6N+22}$ | $C_N\le720+11836 R_{4N+1864}$ |
| 减 2、3 | $R_N\le1440 C_{6N+119}$ | $C_N\le288+432 R_{2N+55}$ |

`centres_density_iff`。中心、关键样本和定向变化具有正下密度的条件等价。`centres_interior_iff_directed`。固定任何整数进制 $b\ge2$，命中中心集合在这个进制下的有效数字极限集有内点，当且仅当存在一个固定 $d\in\{2,3\}$，使 $R(m)$ 成立而 $R(dm)$ 不成立的编号在同一进制下也有内点。两种集合的区间可以不同。只有在三进制下才援引逐点收敛的独立等价定理。

## 任意余数上的二偏移定向变化

另行导入 `IMark.Research.SmoothDrop`，包含 `SmoothDropClause`、`SmoothDropBook1`、`SmoothDropBook2` 和 `SmoothDropModel`。使用以下命令全文比对两份证书（4006 和 344 条中间结论）。

```powershell
lake build IMark.Research.SmoothDrop
lake env node .\scripts\reproduce-smooth-drop.mjs
```

第一局取 $X(x)=[G(6x-13)=0]$，第二局取 $X(x)=[G(6x-7)\ne0]$，减法下溢时按自然数截断。记 $A(x)$ 为 $X(x)$ 成立而 $X(2x),X(3x)$ 至少一个不成立。下表参数分别为偏移 $s$、起始倍数 $H$ 和上限 $M$。

| 游戏 | $s$ | $H$ | $M$ |
|---|---:|---:|---:|
| 减 1、4 | 10 | 1296 | 3888 |
| 减 2、3 | 5 | 48 | 288 |

* `of_anchor`。任取正整数 $x$，若 $G(Hx)=0$，则存在 $d=2^i3^j\le M$ 使 $A(dx)$ 或 $A(dx+s)$ 成立。
* `quiet_iff`、`consequences`。对每个正整数 $N$，都能找到某个正整数 $x$，使所有 $0\le i,j<N$ 和 $d=2^i3^j$ 都满足 $A(dx),A(dx+s)$ 同时不成立，当且仅当投影权重无界。此条件推出无统一收敛上界、完整游戏值序列的二次因子复杂度下界，以及该序列在任意整数底大于 1 时均非自动。尚未证明实际存在任意大的这种方格；也没有断言每种无统一界的原因都由投影权重无界产生。
* `blank`。权重无界时可同时要求，所有方格顶点 $dx$ 在 $dx+5t$ 处的 $X$ 都不成立，其中 $0\le t\le W$，$W$ 可预先任意指定。
* `count_samples`。若有统一界 $c$，令 $L=\max(15,\lfloor(c-v)/5\rfloor+2)$，其中 $v$ 是较大减法步长。对任意正整数 $T$、每个 $N$，$1\le m\le N$ 中至少 $\lfloor N/(6ML^2)\rfloor$ 个满足 $D(Tm)$ 或 $D(Tm+s/5)$。分母完全不依赖 $T$。这里使用 $A(5n)=D(n)$。

## 一处偏移检测同步重现，尾周期没有非空过渡段

导入 `IMark.Research.PulsePeriod`，它包含 `PulseLine`、`PulseThick`、`PulseOpening`、`PulseModel`、`PulseBook1`、`PulseBook2` 和 `PulseClause`。命名空间为 `IMark.Long.Pulse`。默认命令比对两份证书，含 733 和 27 条中间结论。附加 `--stats` 查看统计，`--stdout 1` 或 `--stdout 2` 输出单份证书。

```powershell
lake build IMark.Research.PulsePeriod
lake env node .\scripts\reproduce-pulse.mjs
```

记 $Z(x)$ 为真实局面 $x$ 必败，称 $x>0$ 为标记点，如果第一局 $Z(x+17)$，第二局 $\neg Z(x-7)$，减法下溢按自然数截断。把所有 $2^i3^j x$，$0\le i,j<K$，称为边长 $K$ 的方格。

* `mark_iff_copies`、`pointwise`。任意大方格能全部标记，当且仅当对任意 $L,K$ 都有边长 $K$ 的方格，其每个顶点 $y$ 后面都同步重现真实开局的前 $L$ 个正位置，即每个 $1\le t\le L$ 都满足 $Z(y+t)\leftrightarrow Z(t)$。任一条件均推出逐点收敛。
* `Tail.dichotomy`、`Tail.criterion`、`Tail.pointwise_iff_pure`。仍使用从 1 开始编号的 $R(n)$。假设存在 $p>0$ 和 $N$，所有 $n\ge N$ 均有 $R(n)\leftrightarrow R(n+p)$。记 $T=216p(N+100)$，第一局 $u=1$，第二局 $u=2$。只需检查 $R(p(N+100)+2-u)$ 即可区分以下两种情形。
  * 如果成立，就有逐点收敛，同一个 $p$ 从 $n=1$ 起就是周期，而且每个正整数 $x$ 都有 $Z(30Tx+3-u)$。
  * 如果不成立，逐点收敛失败，所有 $n\ge N$ 的 $R(n)$ 都不成立，且每个正整数 $x$ 都有 $\neg Z(30Tx)$。

证明先用有限规则表从若干倍数中心的三列样本相等推出某一偏移处命中或中心未命中。命中分支中，开局前四格的复制可以逐层翻倍，所得任意长前缀把尾部周期拉回到开局。未命中分支则把普通相位的任意长片段搬到该周期的倍数上。上述二分都以尾周期存在为前提，没有证明任一实际样本序列具备尾周期。

## 复制开局的起点必须满足整除条件

导入 `IMark.Research.PulseModular`。它包含 `PulseModularClause`、`PulseModularModel` 和四份 `PulseModularBook*`，并已导入上一节。命名空间为 `IMark.Long.Pulse.Modular`。默认命令全文比对四份证书，附加 `--stats` 查看统计，附加 `--stdout 12`、`--stdout 13`、`--stdout 22` 或 `--stdout 23` 可输出相应源代码。

```powershell
lake build IMark.Research.PulseModular
lake env node .\scripts\reproduce-pulse-modular.mjs
```

仍以 $R(q)$ 表示第 $q$ 个样本的标记，首项从 1 开始。若所有 $0\le i\le a$、$0\le j\le b$、$1\le q\le21$ 都有
$$
R(2^i3^j n+q)\longleftrightarrow R(q),
$$
就称起点 $n$ 在矩形 $(a,b)$ 上匹配。以下结论对任意自然数 $n$ 成立，不需要周期或收敛假设。

| 定理 | 游戏 | 匹配的矩形 | 必要条件 |
|---|---|---|---|
| `binary14` | 减 1、4 | $(7,11)$ | $32\mid n$ |
| `binary23` | 减 2、3 | $(6,13)$ | $8\mid n$ |
| `ternary` | 任一局 | $(34,5)$ | $27\mid n$ |
| `divisor`、`mismatch` | 减 1、4 | $(34,13)$ | $864\mid n$ |
| `divisor`、`mismatch` | 减 2、3 | $(34,13)$ | $216\mid n$ |

证明先排除 $n=7776(k+10)+\delta$ 上的 $(3,3)$ 匹配，其中 $k$ 为任意自然数。第一局用 $\delta=3888$ 或 $1440$，第二局用 $1944$ 或 $1440$。四份局部归结证书各有 912、238、193、854 条中间结论。开局前 640 格由 Lean 单独核验。然后模 32 或模 243 枚举乘法，证明每个不满足相应整除条件的起点都能乘上某个 $2^i3^j$ 到达被排除的数列。余数有限，起点没有上限。

`pure_divisor`、`tail_divisor` 和 `empty_of_period` 把该结果用于周期。若从 $N$ 开始有周期 $p>0$，且还有至少一个 $n\ge N$ 满足 $R(n)$，则同一个 $p$ 从第一项起就是周期，第一局必有 $864\mid p$，第二局必有 $216\mid p$。若周期不满足相应整除条件，就有逐点收敛失败且 $n\ge N$ 时 $R(n)$ 恒假。整除条件只是必要条件，仍未证明存在周期或所有周期都不可能。

## 第一局的三倍链与整条等差数列

导入 `IMark.Research.PulseLeftBack`，包含 `PulseLeft`、`PulseLeftCheck`、`PulseLeftProof`。命名空间为 `IMark.Long.Pulse.Left`。默认命令重建两份证书并比较整份 Lean 源码。附加 `--stats` 查看所用的样本和规模，`--stdout` 输出源码。

```powershell
lake build IMark.Research.PulseLeftBack
lake env node .\scripts\reproduce-pulse-left.mjs
```

本节只讨论减 1、4 的星号局。用 $Z(t)$ 表示真实局面 $t$ 先手必败。记 $L(x)=Z(x-3)$，仍以 $R(n)=Z(30n-13)$ 表示从 1 开始编号的样本。

* `halve`。对任意正整数 $n$，若 $L(6n),L(18n),L(54n)$ 都成立，则 $L(9n)$ 成立。
* `thirteen`。取 $n\ge3$，若 $L(3n),L(6n),L(12n)$ 都成立，则 $Z(12n-13)$ 成立。
* `compare`。取 $n\ge1$，若 $a=24,72,108,216$ 都有 $R(an+1)$，则 $R(12n)$ 与 $R(216n)$ 至少一个成立。
* `from_five`。取 $n\ge1$，若 $a=4,6,9,12,18$ 都有 $R(an)$，则 $L(360n)$ 成立。

前两条直接逐步验证合法走法。证明第一条时，令 $y=18n$。由 $L(y)$、$L(3y)$ 可知 $y-1$ 和 $y-2$ 都必胜。由于 $y-1$ 无法整除 2 或 3，故 $y-5$ 必败。同理 $y/3-5$ 必败，因而 $y-15$ 必胜。若 $y-10$ 必败，则 $y-11$ 必胜。又由 $L(y)$ 可知 $y-7$ 必胜，它只能走向 $y-8$ 或 $y-11$，故 $y-8$ 必败，$y-12$ 必胜。于是 $y-11$ 的两种走法都通向必胜局面，矛盾。因此 $y-10$ 必胜。检查必胜局面 $y-6$ 的四个选项，除以 2 是唯一可能走向必败局面的选项，所得即 $9n-3$。后两条由 Lean 检查有限命题推理的证书，分别有 226 和 52 条中间结论。

令 `Line d` 表示每个 $m>0$ 都满足 $L(dm)$，`Full d` 表示每个 $m>0$ 都满足 $R(dm)$。以下步长均为正。

* `Line.down`、`Line.strip`、`Line.odd_step`。若 $3\mid b$，则 `Line` 的步长可从 $2^a b$ 改成 $3^a b$。一般情形可先把步长乘 3。于是从任何 `Line` 都能得到一条步长为 3 的奇倍数的 `Line`。对于这样的奇数步长 $b$，对每个正整数 $m$ 还都有 $Z(bm+2)$。
* `Full.line`、`Line.full`、`exists_iff`、`Full.normal`。从 `Full d` 可得 `Line (360*d)`，从 `Line d` 可得 `Full (2*d)`。存在任一步长的 `Full`，当且仅当存在步长为 3 的奇倍数的 `Line`，也当且仅当某个步长恰含一个 2 因子的 `Full` 成立。
* `Full.pointwise`、`Line.pointwise`、`pure_full`、`pure_iff`。任一整线推出逐点收敛。若 $p>0$ 是样本的纯周期，则 `Full p` 成立。若只知 $p$ 是尾周期，则它从第一项起就是周期当且仅当 `Full p` 成立。这里没有断言整线或周期实际存在。

## 第一局从一条三倍链到整个方格

导入 `IMark.Research.PulseTriple`，包含 `PulseTripleChain`、`PulseTripleCheck`、`PulseTripleProof` 及上一节。命名空间仍为 `IMark.Long.Pulse.Left`。默认比对 `PulseTripleProof.lean`，附加 `--stats` 查看规模，附加 `--stdout` 输出源代码。三份证书各有 229、193、135 条中间结论。

```powershell
lake build IMark.Research.PulseTriple
lake env node .\scripts\reproduce-pulse-triple.mjs
```

用 $V(n)=Z(30n-3)$，$A(n)=R(n)\land R(n+1)$，$P(n)=R(n)\land R(2n)$。对任一条件 $F$，称它有任意长的三倍链，指对每个 $N$ 都有正整数 $x$ 使得 $F(144\cdot3^j x)$ 对所有 $0\le j<N$ 成立。不同的 $N$ 允许不同的 $x$。

* `double_chain`、`cone`、`square`。任取正整数 $x$，要求 $48\mid x$。若 $V(3^jx)$ 对 $0\le j<M$ 成立，则所有 $2i\le j$ 且 $j+2i<M$ 的位置都有 $V(2^i3^jx)$。关键一步用五处 $V(x),V(3x),V(9x),V(27x),V(81x)$ 推出 $V(18x)$。因此 $M=5N$ 足以保证在起点 $3^{2N}x$ 的整个 $N\times N$ 方格上 $V$ 成立。
* `adjacent_chain`、`paired_chain`。若 $36\mid x$ 且 $A(x),\ldots,A(81x)$ 在五个连续三倍位置都成立，则有 $V(x)$。若 $18\mid x$ 且 $P(x),\ldots,P(27x)$ 在四个连续三倍位置都成立，则有 $V(2x)$。两条规则都要求 $x>0$。
* `vertical_iff`、`adjacent_iff`、`paired_iff`、`copies_iff`。以下五个条件等价，任一个成立都能推出逐点收敛。
  1. $V$ 有任意长的三倍链。
  2. $A$ 有任意长的三倍链。
  3. $P$ 有任意长的三倍链。
  4. 任意大的二倍、三倍方格可以全部满足 $R$。即每个 $N$ 都有正整数 $y$，使 $R(2^i3^jy)$ 对所有 $0\le i,j<N$ 成立。
  5. 在条件 4 中可预先指定任意长度 $W$，同时要求每个顶点 $m=2^i3^jy$ 都满足 $Z(30m+t)\leftrightarrow Z(t)$，其中 $1\le t\le W$。

这里的三倍链只取一个方向，证明中从有限局部规则推出了整条链的任意长度蕴含。没有证明真实游戏里此类链可以任意长，亦没有证明逐点收敛能反推出这些条件。

## 两局的四项重现与统一上界

导入 `IMark.Research.PulseFirst`，包括 `PulseResetCheck`、`PulseResetProof`、`PulseReset`、`PulseDecision` 和前面的 `PulseModular`、`PulseLeftBack`。命名空间为 `IMark.Long.Pulse`。默认比对两份证书所在的 `PulseResetProof.lean`，附加 `--stats` 查看规模，附加 `--stdout` 输出源代码。

```powershell
lake build IMark.Research.PulseFirst
lake env node .\scripts\reproduce-pulse-reset.mjs
```

仍按 $R(q)$ 从 1 起编号。以 $n$ 为测试编号，若下表对应行的每个 $(a,q)$ 都使 $R(an+q)\leftrightarrow R(q)$ 成立，就称这次测试通过。两局分别比较 10、12 次，参照项全部落在开局的前 4 个样本内。

| 游戏 | 需要比较的 $(a,q)$ | 界 $B(C)$ |
|---|---|---|
| 减 1、4 | $(1,1),(2,1),(3,1),(3,2),(4,1),(4,2),(6,1),(6,2),(6,4),(12,4)$ | $180C+499$ |
| 减 2、3 | $(3,1),(4,1),(6,1),(6,2),(9,1),(12,1),(12,2),(12,3),(18,1),(18,2),(36,3),(36,4)$ | $360C+689$ |

* `Frequent.uniform`、`gaps_of_no_bound`。如果任意连续 $C$ 个测试编号中都至少有一次通过，那么 $B(C)$ 是统一收敛上界。反过来，若没有统一上界，就有任意长的连续测试全部不通过。后者是必要条件，目前没有证明它是充分条件。
* `Returns.hit`、`TripleHit.frame14`、`TripleHit.frame23`。第一局通过测试就有 $Z(60n+17),Z(60n+19),Z(90n+27)$。因此 $180n+51,180n+54,180n+57$ 都可以用除法走到输局，而 $180n+55$ 不可除。任意初始输赢经过这些位置，从 $180n+54$ 起的四格都被固定为胜、败、胜、胜。第二局通过测试就有 $Z(90n+25),Z(90n+26),Z(60n+17)$。从 $180n+50$ 起的三格都可以用除法走到输局。两份有限证书分别用 98、118 条中间结论。二值输赢统一后，完整游戏值的上界由仓库已有的层间传递定理给出。
* `Four.uniform`。更简单的充分条件是存在 $p>0$，使所有 $m\ge0$ 和 $1\le q\le4$ 均有 $R(pm+q)\leftrightarrow R(q)$。这样每个测试编号 $pm$ 都通过，故 $B(p)$ 是统一上界。这里不要求 $R$ 整列都以 $p$ 为周期。
* `Tail.first_after`、`Tail.first_hit`、`Tail.first_miss`。假设 $R$ 从 $N$ 开始以 $p>0$ 为周期。只需检查一个样本 $R(n_0)$，其中 $n_0=p(\lfloor N/p\rfloor+1)$，所以 $N<n_0\le N+p$。如果成立，则 $B(p)$ 是统一上界，且 $p$ 从首项起就是周期。第一局必有 $864\mid p$，第二局必有 $216\mid p$。若不成立，则无统一界，逐点收敛失败，且 $n\ge N$ 时 $R(n)$ 恒假。
* `Tail.linear_iff`、`Tail.uniform_iff_pointwise`、`Tail.bound_iff`、`Tail.four_iff`。在同一尾周期假设下，有统一上界、有指定上界 $B(p)$、逐点收敛、$p$ 是纯周期和前四项沿步长 $p$ 全部重现这五个条件等价。若真实情况是逐点收敛而无统一界，则样本不可能最终周期化。
* `SeedLine.uniform`。若所有 $m>0$ 都满足 $Z(30dm+3-u)$，其中 $d>0$，则有显式统一界 $B(46656d)$。第一局的 `Left.Line.uniform` 和 `Left.Full.uniform` 也把此前的整线结论加强为存在统一上界。

周期假设和“每个长度 $C$ 的窗口至少一次通过”都是关于全体起点的无限条件。以上定理尚未证明它们对真实游戏成立。

## 第一个星号局的周期奇数部分

导入 `IMark.Research.PulseOddLimit`，它包含 `PulseOdd`、`PulseOddCheck`、`PulseOddProof` 和 `PulseFirst`。本节命名空间为 `IMark.Long.Pulse.Left`。复核脚本从任意起点的合法走法重建 221 条中间结论，并比对整份 `PulseOddProof.lean`。

```powershell
lake build IMark.Research.PulseOddLimit
lake env node .\scripts\reproduce-pulse-odd.mjs
```

* `odd_part`、`no_dyadic_period`。第一局若 $p=2^ab$ 是正的纯周期，则对每个正整数 $m$ 都有 $R(2bm)$。因此即使没有预先限制 $a$，一个 $R(2bm)$ 不成立的例子也能一次排除所有 $2^ab$ 是非空尾部周期的可能性。证明先把 $R$ 的倍数整线变成 $L$ 的整线，移除其中的 2 因子，再用周期性消去多出的奇数乘数。
* `Signals.reset`、`Regular.uniform`。取
  $$
  S=\{1,2,3,6,9,12,18,27,36,54,72,81,108,162,216,324,648\}.
  $$
  若 $R(2sn)$ 对所有 $s\in S$ 均成立，那么从任意起点 $a$ 出发，只要 $a+4\le180n-39$，试算从 $180n-19$ 起的四格输赢必为胜、败、胜、胜。证书分开编码试算和真实游戏，只有减法选项使用试算值，除法选项一律来自真实游戏。若任意连续 $C$ 个正整数中都有一个这样的 $n$，就有统一上界 $180C+516$。该充分条件没有周期假设。
* `odd_budget`。第一局若 $2^a b$ 是正的纯周期，则 $180b+516$ 是统一收敛上界。因为每个连续 $b$ 个正整数里都有一个 $b$ 的倍数，且该倍数会通过上述 17 个样本的测试。若 `Line d` 或 `Full d` 成立且 $d>0$，也有统一上界 $180d+516$。
* `restrictions`、`minimum14`、`minimum23`。结合仓库已证的必要下界 3,694,354 和 3,926,109，第一局若 $2^ab$ 是正的纯周期且 $b$ 为奇数，必有 $a\ge5$、$27\mid b$ 且 $b\ge20547$。因而第一局的正纯周期至少为 657,504。第二局正纯周期至少为 11,016。
* `small_period`。若样本从编号 $N$ 起有正周期 $p$，且 $p$ 严格小于相应局上面的下界，则该局没有统一收敛上界，逐点收敛失败，样本从 $N$ 起恒假。周期下界适用于非空尾部，恒假的尾部当然可以有任意正周期。

## 每 6 格的三处读数与无条件命中

入口 `IMark.Research.PulseReachCount` 传递包含 `PulseSparse*`、`PulseReach`、`PulseOddLimit` 和 `SmoothDrop`。命名空间为 `IMark.Long.Pulse`，最后一组计数定理位于其子空间 `Reach`。两份证书分别有 1,199 和 133 条中间结论。重建命令默认只读比对，依赖 Node.js 22 以上和 CaDiCaL 3.0.1。

```powershell
lake build IMark.Research.PulseReachCount
lake env node .\scripts\reproduce-pulse-sparse.mjs
```

仍用 $Z(t)$ 表示真实游戏值为零。第一局定义 $X(x)=Z(6x-13)$，第二局定义 $X(x)=\neg Z(6x-7)$。自然数减法下溢时取零。令 $s$ 在第一局取 10，第二局取 5。单个检测值为
$$
P(x)=X(x)\lor\bigl(X(x+s)\land\neg X(2x)\bigr).
$$
Lean 中 $X$ 为 `SmoothDrop.Seen`，$P$ 为 `Probe`。在五倍数处，$X(5n)=R(n)$，$P(5n)=R(n)\lor(R(n+3-u)\land\neg R(2n))$，后者在 Lean 中写作 `Signal u n`。

### 两种单色方格

* `raw_nine`、`at_nine`。对 $x\ge5$，只要每个 $0\le i,j<5$ 都有 $P(2^i3^jx)$，就有 $X(9x)$。五倍数版本可从任何 $n>0$ 开始，检查相同范围内的 `Signal` 可推出 $R(9n)$。
* `positive_iff`、`signal_iff`。$P$ 有任意大全真方格当且仅当 $X$ 有任意大全真方格。在只看五倍数的版本中，`Signal` 与 $R$ 有同样的等价关系。
* `negative_iff`。$P$ 有任意大全假方格当且仅当投影权重无界。证明用 $P(x)$ 和 $P(2x)$ 同时为假推出 $X(x)$ 和 $X(x+s)$ 同时为假，再用两处有向变化的判据。全真和全假两种方格条件没有被假定互斥，也没有被假定至少有一个成立。

### 任意正步长上的稀疏周期

`SparseTail u D p N` 只要求 $D,p>0$ 且每个 $n\ge N$ 都满足 $P(Dn)\leftrightarrow P(D(n+p))$。它没有要求 $X$ 或 $R$ 本身周期化。

* `SparseTail.first`、`SparseTail.decision`。取 $n_0=p(\lfloor N/p\rfloor+1)$。$P(Dn_0)$ 为真当且仅当存在统一上界，为假当且仅当投影权重无界。此处的“当且仅当”都在上述尾周期假设下成立。
* `SparseTail.remove_cutoff`、`SparseTail.ordinary`、`SparseTail.five`、`SparseTail.alternative`。有统一界时，同一个 $p$ 在每个 $Dn\ge3$ 的位置已是周期。权重无界时必有 $5\mid Dp$，且对每个 $n\ge N$、$Dn\ge3$，第一局的检测值恰在 $Dn\bmod5\in\{2,4\}$ 时为真，第二局恰在余数属于 $\{1,2,3\}$ 时为真。
* `no_sparse_period`。若游戏没有统一上界而投影权重有界，那么对每个正整数 $D$，序列 $P(Dn)$ 都不可能最终周期化。

### 所有不被 5 整除的步长上的正下密度

以下不要求周期或收敛假设。任取 $D>0$ 且 $5\nmid D$。记
$$
k=\lfloor\log_2(58D)\rfloor+8.
$$

| 游戏 | $J$ | $M$ |
|---|---|---|
| 减 1、4 | $216\cdot6^k$ | $7776\cdot6^k$ |
| 减 2、3 | $8\cdot6^k$ | $576\cdot6^k$ |

按 $D\bmod 5=1,2,3,4$ 依次取 $t=17,11,29,23$。因此 $Dt\bmod5=2$ 且 $t\bmod6=5$。

* `Reach.either`、`Reach.hit`。对任意正整数 $x$，以下两种情况至少成立其一。第一种是在某个 $m=2^i3^jx$ 处 $P(Dm)$ 为真，其中 $i\le k+12$、$j\le k+7$、$2^i3^j\le M$。第二种是 $X(D(Jx+t))$ 为真。因而在 $x\le m\le Mx$ 内必有 $P(Dm)$ 为真，候选清单只需至多 $(k+13)(k+8)+1$ 个位置。
* `Reach.count_lower`、`Reach.density`。对任意 $N$，在 $1\le m\le N$ 中令 $H_D(N)$ 计数 $P(Dm)$ 为真的位置，则
  $$
  H_D(N)\ \ge\ \left\lfloor\frac{\lfloor N/M\rfloor+5}{6}\right\rfloor
  \ \ge\ \left\lfloor\frac{N}{6M}\right\rfloor.
  $$
  证明只使用 $x=6r+1$。若选到第一类位置，从 $m$ 除尽 2 和 3 的因子就能唯一恢复 $x$，且这类位置模 6 不会余 5。第二类位置模 6 一定余 5，并且也能从 $m$ 唯一恢复 $x$。这样就没有重复计数。

步长条件排除了 $D=5$，因此不能用这个密度结论直接断定 $R(n)$ 无限多次为真。两局的实际统一界问题仍未由上述条件定理解决。
