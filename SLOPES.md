# 一次区间计数，判定给定范围内的所有斜率

[首页](README.md) · [100 个样本](HUNDRED.md) · [增长二分](CASCADE.md) · [Lean 主定理](IMark/Research/RaySlopeSingle.lean) · [复核](VERIFY.md)

记 $Z(a,w)$ 为 $[a,a+w)$ 中的真实必败点个数，$L(N)=2N+7-5Z(0,N)$。若对所有 $3^j\le N<3^{j+1}$ 有 $L(N)=qj+O(1)$，称 $q$ 为有限斜率。这里的 $O(1)$ 是与 $j,N$ 无关的统一常数。

[单区间定理](IMark/Research/RaySlopeSingle.lean) 给出一个只需知道上限 $p$ 的判据。两局分别取 $(d,s)=(879,1)$ 和 $(1725,6)$。任选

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

## 可以直接调用的 Lean 程序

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

## 无条件的显式界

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
lake build IMark.Research.RaySlopeSingle IMark.Research.RayFloorTest
lake env leanchecker IMark.Research.RaySlopeSingle --verbose
lake env leanchecker IMark.Research.RayFloorTest --verbose
```

以上证明没有判定哪一条增长分支在真实游戏中发生。即使排除了所有有限斜率，所得结论也只是逐点收敛，仍需另外判定等待时间是否存在统一上界。
