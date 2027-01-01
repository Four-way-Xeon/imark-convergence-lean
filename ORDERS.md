# 从零点数判断胜负序列偏离了多少

[首页](README.md) · [对数平方下界](CASCADE.md) · [整次对数](IMark/Research/PhaseExactOrder.lean) · [有理数次幂](IMark/Research/PhasePowerOrder.lean)

取两颗星中的任意一局。设 $u=1$ 或 $2$，允许减去 $u$ 或 $5-u$，可用的除数是 2 和 3。记 $Z(n)$ 为真实分值等于零的指示函数，即必败时取 1。比较的普通图案是模 5 余 $u$ 或 $5-u$ 时取 1，其余取 0。

* $E(n)$ 在真实胜负与这个图案不同时取 1。它比较的是两种胜负序列，与初猜无关。
* $X(n)$ 只计普通图案以外的零点。
* $D(n)=2-\sum_{i=0}^4 Z(n+i)$ 衡量一段五格少了几个零点。
* 令 $A(N)=\sum_{n<N} Z(n)$，定义 $L(N)=2N+7-5A(N)$。与上一个量的联系是 $L(N)-22\le\sum_{n<N}D(n)\le L(N)$。

用 $P_E(N)$、$P_X(N)$ 表示从 0 到 $N-1$ 的和。改在 $[N,3457N)$ 上求和时，记作 $W_E(N)$、$W_X(N)$。表中 $\Theta$ 表示两边之比从某处起夹在两个正的常数之间。写 $\ell(N)=1+\lfloor\log_2N\rfloor$，并取 $\ell(0)=1$。

## 两组精确等价

在每一行中，任选一项成立就能推出同一行的其余各项。各项所用的常数可以不同。

| 任意参数 | $L(N)$ | $P_E(N)$ 与 $P_X(N)$ 各自 | $W_E(N)$ 与 $W_X(N)$ 各自 |
|---|---|---|---|
| 整数 $k\ge0$ | $\Theta(\ell(N)^{k+1})$ | $\Theta(\ell(N)^{k+1})$ | $\Theta(\ell(N)^k)$ |
| 有理数 $0<p/q<1$ | $\Theta(N^{p/q})$ | $\Theta(N^{p/q})$ | $\Theta(N^{p/q})$ |

在第一行，从前缀换到固定倍数区间时，少了一次对数。第二行的幂次不变。**这些等价定理没有预设收敛性，也没有确定真实游戏属于表中哪一行。** 对两行，若只比较大 O 上界，等价仍然成立，而且末列可以换为较短的 $[N,3N)$。例如，对任意 $k\ge0$，

$$
L(N)=O(\ell(N)^{k+1})\quad\Longleftrightarrow\quad
4M-5\sum_{M\le n<3M} Z(n)\le C\ell(M)^k\quad\text{for all }M\ge1
$$

右边要求存在一个与 $M$ 无关的常数 $C$。该式左侧的差至少是 $-7$。

## 计数如何控制图案

局部每个五格都有两个零点，仍有可能沿用另一个模 5 相位。[相位比较](IMark/Research/PhaseOverlap.lean)先对连续 12 个五格都满额的位置确定相位，再沿乘 2 或 3 比较相位的变化。选择两个接近但模 5 余数不同的乘数，若原相位非零，它们在重叠区间给出的预测互相冲突，由此用局部缺口总量控制相位错误总量。

更一般地，若正整数 $s$ 和非负函数 $H$ 满足 $(s+1)H(dn)\le sdH(n)$，其中 $d=2,3$，则任意起点、长度为 $N$ 的区间上 $\sum D\le C H(N)$ 能推出同一区间 $\sum E\le12(6s+4)C H(N)$。反方向可取系数 $5C$。见 [PhaseRate](IMark/Research/PhaseRate.lean)。对数幂先在对数上加 $6k$ 来满足条件，最后再换回原来的量。

把早期多个二倍区间的额外零点送到同一个较晚的宽区间，就能得到逐个宽区间的下界。反过来，在 $[0,N)$ 内装进若干个不交的宽区间即可求和。若已知 $L(t)\le C\ell(t)^p$，还有下面的两尺度估计。对 $1\le m$ 和 $N\ge m^2$，

$$
P_E(m)\le264(6p+2)^p\bigl(L(N)+31+C2^p\bigr).
$$

见 [PhaseTwoScales](IMark/Research/PhaseTwoScales.lean) 和 [PhaseLower](IMark/Research/PhaseLower.lean)。有理数次幂的证明只比较整数幂。例如上界用 $f(n)^q\le C(n+1)^p$，下界用 $(n+1)^p\le C(f(n)+1)^q$。分段求和出现收敛的几何级数，因此不会多出一个对数因子。

## 从必败中心开始的传播误差

若 $x$ 是必败的 5 的倍数，任选下表一行，要求 $x\ge B$。对每个 $n\ge2^i x$，都有 $n\le y<3457n$、$0\le w\le7$ 和 $j\ge0$，使 $y$ 是通常两个余数之外的必败点，且

$$
|2^w y - 2^i3^j x|\le 2^i3^j E.
$$

| 减法 | $i$ | $B$ | $E$ |
|---|---:|---:|---:|
| 1、4 | 6 | 327,473 | 18,978 |
| 1、4 | 7 | 165,473 | 13,115 |
| 2、3 | 6 | 110,315 | 11,311 |
| 2、3 | 7 | 55,158 | 5,656 |

[带初始权重的证明](IMark/Research/RayWeightedStart.lean)在评分表的第 6、7 层直接初始化。每个模 30 为 5 的倍数的余数都允许这样做。对照原有估计时需保留初始因子 $2^i$，这里允许 $w-i$ 为负数，目标区间起点也必须足够大。误差控制的是位置传播，与纠错的等待时间不同。Lean 入口为 `IMark.Long.OutcomeLoss.Weighted.transport`。

## 复核

在仓库根目录用 PowerShell 7 执行

```powershell
lake build IMark.Research.PhasePowerOrder IMark.Research.RayWeightedStart
lake env leanchecker IMark.Research.PhaseExactOrder IMark.Research.PhasePowerOrder IMark.Research.RayWeightedStart --verbose
```

主要入口为 `IMark.Long.PhaseAverage.exact_iff_wide`、`bounds_iff_wide`、`loss_iff_shell_counts` 及 `IMark.Long.PhaseAverage.Power.order_iff_wide`、`below_loss_iff_narrow`。
