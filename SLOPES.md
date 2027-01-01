# 一次区间计数，判定给定范围内的所有斜率

[首页](README.md) · [100 个样本](HUNDRED.md) · [增长二分](CASCADE.md) · [Lean 主定理](IMark/Research/RaySlopeSingle.lean) · [复核](VERIFY.md)

记 $Z(a,w)$ 为 $[a,a+w)$ 中的真实必败点个数，$L(N)=2N+7-5Z(0,N)$。若对所有 $3^j\le N<3^{j+1}$ 有 $L(N)=qj+O(1)$，称 $q$ 为有限斜率。这里的 $O(1)$ 是与 $j,N$ 无关的统一常数。

## 两种更短的检验

对给定的非负整数 $p$，两种方法都能一次排除或找出范围 $0\le q\le p$ 内的所有有限斜率。区别在于需要取得哪些计数。以下各节中的 $d$ 分别取所在行的系数。

| 方法 | 第一局 | 第二局 | 位置范围的含义 |
|---|---|---|---|
| 先查必败的 5 的倍数，再按需计数 | $d=92$ | $d=186$ | 所有读取位置至多为 $3^{d(p+1)+57}$ |
| 只数一段区间 | $d=885$ | $d=1731$ | 可取参数 $n=3^{d(2p+2)+5}$，计数从 $120n-s$ 开始 |

### 两步检验

记 $Z(a,w)$ 为 $[a,a+w)$ 中的必败点数，$L(N)=2N+7-5Z(0,N)$。候选斜率 $q$ 指在所有 $3^j\le N<3^{j+1}$ 上有 $L(N)=qj+O(1)$。给出任一上限 $p$，下面的[短检验](IMark/Research/RaySlopeBudget.lean)同时决定所有 $0\le q\le p$。第一局取 $d=92$，第二局取 $d=186$。

1. 令 $N=3^{d(p+1)+41}$。若从 $N$ 到 `Stars.horizon u N` 的闭区间中有必败的 5 的倍数，则所有这些候选值都不成立。
2. 若没有，第一局取 $b=900(447N+1201)$，第二局取 $b=4(3999N+10002)+40$。分别计算 $5(8b-Z(10b-1,20b))$ 或 $5(384b-Z(480b-6,960b))$，所得为真实有限斜率。

所有查询的堆大小至多为 $3^{d(p+1)+57}$。原先双窗口检验的上界分别为 $3^{875(10p+1)+3007}$ 和 $3^{1721(10p+1)+3007}$。新界仍很大。给定一个 $p$ 的检验不能排除更大的有限斜率。

关键是[每条射线最多十个编号](IMark/Research/RayMultiplicity.lean)。从一个足够晚的必败中心收集 $p+1$ 个分离样本。假定有有限斜率，将各样本对应到最终分类中的射线。把正向传播、还原射线和样本归一化所用的 2 的指数相加，只可能是 0 到 9。两个样本若共用同一条射线和同一编号，消去公共因子后，它们的位置比便过于接近 3 的幂，违反收集时的分离条件。每条射线对两局的斜率都至少贡献 10，因此这 $p+1$ 个样本足以排除斜率不超过 $p$。

Lean 入口是 `IMark.Long.OutcomeLoss.SlopeBudget.readThrough`。`readThrough_eq` 证明它和原来的 `slopeThrough` 返回完全相同的答案，`query_bounds` 给出新范围。

如果 $p$ 小于已知下界，程序直接返回 `none`。以下三次运行只使用这一初筛。

```lean
import IMark.Research.RaySlopeBudget

open IMark.Long.OutcomeLoss

#eval SlopeBudget.readThrough 1 4 0      -- none
#eval SlopeBudget.readThrough 1 4 999    -- none
#eval SlopeBudget.readThrough 2 3 1499   -- none
```

### 一次区间计数

[新的单区间定理](IMark/Research/RaySlopeBlock.lean)保留原来的区间和等式。设 $p$ 是待检验的斜率上限，第一局取 $(d,s)=(885,1)$，第二局取 $(d,s)=(1731,6)$。只需任选

$$
n\ge3^{d(2p+2)+5},\quad a=120n-s,\quad w=(3^{10}-1)120n.
$$

对每个 $q\le p$，仍有

$$
2w-5Z(a,w)=10q\quad\Longleftrightarrow\quad q\text{ 是真实有限斜率}.
$$

若 $2w-5Z(a,w)>10p$，恰好排除了不超过 $p$ 的所有候选。令 $n$ 取上述下界，逐点收敛等价于对每个 $p$ 都得到严格不等式。

[五份亏损引理](IMark/Research/RayChargeFive.lean)解释了为什么能减少样本。记 $z(x)$ 为必败点的指示函数，$D(x)=2-Z(x,5)$，$E(x)=4z(x)+3z(x+1)+2z(x+2)+z(x+3)$。滑动计数满足

$$
\sum_{x=a}^{b-1}D(x)+5Z(a,b-a)+E(b)=2(b-a)+E(a).
$$

若全局亏损不大，每个额外必败点的右侧不远处必有亏损。假设某个样本附近的亏损总量又小于 5，把它左右两侧分别分成五个长段，各能挑出一个零亏损段。两段内部都能选出从 5 的倍数开始、恰好符合通常余数模式的五格窗口，起点分别记为 $a,b$。此时 $E(a)=E(b)=3$，两端之间的亏损总量必须是 5 的倍数。它又必须为正，矛盾。因此每个充分分离的样本至少贡献 5 份亏损，所需样本数可由 $10p+8$ 降为 $2p+2$。

Lean 命名空间为 `IMark.Long.OutcomeLoss.SlopeBudget`，定理为 `block_iff`、`block_above_iff` 和 `pointwise_iff_blocks`。

## 原单区间检验与证明背景

[原单区间定理](IMark/Research/RaySlopeSingle.lean) 给出一个只需知道上限 $p$ 的判据。两局分别取 $(d,s)=(879,1)$ 和 $(1725,6)$。任选

$$
n\ge 3^{d(10p+8)+3002},\qquad a=120n-s,\qquad w=(3^{10}-1)120n.
$$

只数一次 $Z(a,w)$。对所有 $0\le q\le p$ 同时有

$$
2w-5Z(a,w)=10q\quad\Longleftrightarrow\quad q\text{ 是有限斜率}.
$$

若 $2w-5Z(a,w)>10p$，则不存在不超过 $p$ 的有限斜率，反向也成立。两条结论分别由 `block_iff` 和 `block_above_iff` 证明。对每个非负整数 $p$ 都取上述最小的 $n$，逐点收敛等价于每次都观测到严格不等式，见 `pointwise_iff_blocks`。单个 $p$ 的测试结果无法排除更大的有限斜率。

证明分两种情况。令 $k=10p+8$。若在 $3^{(d-4)k}$ 以后（含端点）还有必败的 5 的倍数，[单点触发定理](IMark/Research/RayTrigger.lean) 迫使测试区间的亏损至少为 $k-7$。否则，[权重下界](IMark/Research/RayHeight.lean) 和[第一局](IMark/Research/Transfer14Tail.lean)、[第二局](IMark/Research/RankRays.lean) 的定量分类保证从显式起点开始满足射线规律。测试区间恰好由十个连续三倍区间组成，每个贡献真实斜率的数值。

这里有个容易混淆的量词。一次计算能同时排除 $0$ 到 $p$ 的所有斜率，也可能从中找出唯一的正确斜率。要证明不存在任何有限斜率，还需要对**所有** $p$ 证明不等式。这个判据没有给出一个能决定统一收敛的固定搜索终点。

## 原双窗口程序及其他接口

[另一种有限判定方法](IMark/Research/RaySlope.lean) 先检查一个窗口中有无零分的 5 的倍数，需要时再数一个区间。[Linear.no_centers](IMark/Research/RaySlopeCutoff.lean) 保证，若有限斜率等于 $p$，则所有零分的 5 的倍数都严格小于 $3^{(d-4)(10p+1)}$。整个程序查询的堆大小至多为 $3^{(d-4)(10p+1)+3007}$，见 `query_bounds`。

* `slopeThrough u v p` 返回 `some q` 当且仅当 $q\le p$ 且 $q$ 是有限斜率。返回 `none` 就能排除这个范围内的所有候选值。
* `slopeTest u v p` 判断 $p$ 本身是否为有限斜率，`decideLinear` 提供 Lean 的 `Decidable` 值。已知的下界与整除限制会先排除一部分候选。
* [lowerTest](IMark/Research/RayFloorTest.lean) 判断是否有固定的 $K$，使所有 $N\ge1$ 都满足 $L(N)\ge p\lfloor\log_3N\rfloor-K$。这只需检查比 $p$ 小的斜率。若结果为假，则有唯一更小的真实斜率。无论容许多大的固定误差，所有充分大的 3 的幂都会违反要求的下界。

这些程序的终止性和正确性已有证明，最坏情况下的检索范围远超现实计算能力。下面六个输入可在初筛时返回，已用 Lean 4.37.1 运行验证。

```lean
import IMark.Research.RaySlopeSingle
import IMark.Research.RayFloorTest

open IMark.Long.OutcomeLoss

#eval slopeTest 1 4 999       -- false
#eval slopeTest 2 3 1501      -- false
#eval slopeThrough 1 4 990    -- none
#eval slopeThrough 2 3 1499   -- none
#eval lowerTest 1 4 1000      -- true
#eval lowerTest 2 3 1500      -- true
```

## 无条件前缀界和移动区间界

两局都已有 $p=1000$ 或 $1500$ 的对数下界。记 $A(N)=Z(0,N)$，下表各行分别满足

$$
N\ge3^j\quad\Longrightarrow\quad p j+5A(N)\le 2N+C,
$$

以及 $N\ge3^{b+j}$ 时 $p j+5A(N)\le2N$。

| 减法 | $p$ | 新误差 $C$ | 原误差 | 新偏移 $b$ | 原偏移 |
|---|---:|---:|---:|---:|---:|
| $1,4$ | 1000 | 839,908,007 | 8,790,010,000 | 839,909 | 8,790,010 |
| $2,3$ | 1500 | 3,793,881,007 | 38,812,515,000 | 2,529,255 | 25,875,010 |

移动区间的[无条件结果](IMark/Research/RayScaleIntervals.lean)也有改进。若 $3^{j+10}M\le M+w$，则 $p j+5Z(M,w)\le2w$。第一局只要求 $M\ge3^{1668055}$，第二局只要求 $M\ge3^{5040055}$。

[一般误差公式](IMark/Research/RayScalePrefix.lean)适用于任意已经证明的对数下界 $p$，原下界中的常数可以未知。取 $d=834$ 或 $1680$，则 $C=7+p((d+5)(p+1)+69)$ 总能成立。证明对 $p$ 归纳。先用斜率 $p-1$ 的前缀估计控制 $3^{2dp+55}$ 以前的部分，再对剩余区间使用斜率 $p$ 的移动估计。每提高一档斜率，所需的额外误差最多为 $2dp+55+10p+14$。将这些增量相加即得公式。

Lean 命名空间是 `IMark.Long.Cascade.ScaleCost`，主要定理为 `explicit_iff`、`explicit14`、`explicit23`、`moving14`、`moving23`、`shifted14`、`shifted23`。

## 早期显式界及证明方法

令 $j$ 为任意非负整数。[RayExplicit](IMark/Research/RayExplicit.lean) 将[来自 100 个分离样本的渐近估计](HUNDRED.md)改写成以下整数不等式。

| 减法 | $p$ | $E$ | $p(E+10)$ |
|---|---:|---:|---:|
| 1、4 | 1000 | 8,790,000 | 8,790,010,000 |
| 2、3 | 1500 | 25,875,000 | 38,812,515,000 |

分别使用表中的参数，有

$$
\begin{aligned}
N\ge3^j &\implies pj+5Z(0,N)\le 2N+p(E+10),\\
N\ge3^{E+10+j} &\implies pj+5Z(0,N)\le 2N,\\
M\ge3^E,\quad M+w\ge3^{j+10}M &\implies pj+5Z(M,w)\le 2w .
\end{aligned}
$$

第三行不要求区间端点对齐。在较早的尺度，仍可用 $N\ge243$ 时两局共同的 $10\lfloor\log_3N\rfloor+5Z(0,N)\le2N$。

证明利用两种情形。取 $k=10p$。如果有一个零分的 5 的倍数达到 $3^{(d-4)k}$，就能从这个单点推出所有充分晚的乘法区间都至少损失指定的数量。否则，从明确的阈值开始，真实零点服从[有限条三倍轨迹的分类](IMark/Research/RayAligned.lean)。对齐的区间可以直接相加，不对齐时利用五格至多两个零点的不等式处理两端。两种情况给出相同的下界，不需要知道最后一次命中的位置。

更一般地，当 `lowerTest u v p` 返回真，令 $E=10d\max(100,p)$。同样的移位前缀界和滑动区间界成立，所有前缀则有 $pj+5Z(0,N)\le2N+7+p(E+10)$。见 [lower_iff_explicit](IMark/Research/RayExplicit.lean)。

## 复核

在仓库根目录用 PowerShell 7 运行

```powershell
lake build IMark.Research.RayScaleSquare IMark.Research.RayScalePrefix
lake build IMark.Research.RaySlopeBlock IMark.Research.RaySlopeSingle IMark.Research.RayFloorTest
lake env leanchecker IMark.Research.RaySlopeBudget --verbose
lake env leanchecker IMark.Research.RaySlopeBlock --verbose
lake env leanchecker IMark.Research.RaySlopeSingle --verbose
lake env leanchecker IMark.Research.RayFloorTest --verbose
```

以上证明没有判定哪一条增长分支在真实游戏中发生。即使排除了所有有限斜率，所得结论也只是逐点收敛，仍需另外判定等待时间是否存在统一上界。
