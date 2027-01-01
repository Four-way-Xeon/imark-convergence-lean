# 连续减法和一个除数的完整收敛分类

[首页](README.md) · [Lean 总定理](IMark/Research/IntervalAll.lean) · [减 1 或 2 的精确等待](RAY-SINGLE.md) · [独立复算程序](scripts/replay-interval.mjs)

固定整数 $t,d\ge2$。一堆有 $n$ 颗石子，可以减去 $1,\ldots,t-1$ 中任一不超过 $n$ 的数。如果 $n>0$ 且 $d\mid n$，还可以走到 $n/d$。真实分值 $G(n)$ 是全部可达分值中缺失的最小非负整数，称为 mex。零分表示先手必败。

采用 [Nivasch 与 Rubinstein 第 2 节](https://arxiv.org/pdf/2503.23196#page=3) 的约定。在起点 $a$ 猜 $t-1$ 格，每格可猜 0 至当前可用走法数。之后减法读自己的预测，除法读真实分值。**逐点**允许各起点分别有期限。**统一**要求同一个偏移量 $c\ge t-1$ 对所有起点和所有合法初猜都够用。

| 参数 | 每个起点最终纠错 | 统一上界 |
|---|---|---|
| $t=2$ | 是 | 最小值恰为 $3d+1$ |
| $t\ge3,\ d\equiv1\pmod t$ | 是 | 不存在，最坏等待可随起点线性增长 |
| $t\ge3,\ d\not\equiv1\pmod t$ | 否 | 不存在，每个足够晚的起点都有永久分歧 |

例如把除数固定为 5。只减 1 时，最坏等 16 步。若允许减 1 到 3，从 108 开始把前三格全猜成 1，到 151 仍会把真实的 1 分猜成 0 分。若允许减 1 到 4，就有猜法永远追不上。

在命名空间 `IMark.Driven.IntervalSteps` 中，`single_divisor` 和 `persistent` 使用直接列出减法的具体游戏。`all_intervals` 适用于给定列表满足相同减法集合的任意规则。两颗星都允许除以 2 或 3，超出这里的单除数前提。

## 为什么只减 1 有精确答案

真零点的间隔至多为 3。若某一格不是零，下一格也不是零，第二格必须能除到一个真零点。再往后一格不能同时整除，因此必为零。

在任何起点 $a$ 后，至迟到 $a+3d$ 会碰到 $dq$，其中 $G(q)=0$。所有预测都在 $dq$ 给出非零值，在 $dq+1$ 给出零。此后每次只读一个减法前项和相同的除法输入，故不会再分歧。[上界证明](IMark/Research/IntervalUnit.lean)

为证明最优性，从 $a=d(2d-2)$ 分别猜 0 和 1。前 $2d$ 格中恰好偶数堆为零，$2d$ 本身因能除到 2 而非零，$2d+1$ 为零。因此从 $a+1$ 到 $a+3d-1$ 之间没有除法能走到零。两条预测的零与非零一直相反。在 $a+3d-1$ 不能整除，所以它们的值恰为 0 和 1。在 $a+3d$ 同时读到除法输入 0，两个 mex 分别是 1 和 2。这一步已经同输赢，完整分值还要多等一步。[最优性证明](IMark/Research/IntervalSharp.lean)

## 为什么每个起点都能纠错，等待却没有统一界

本节假设 $t\ge3$ 且 $d\equiv1\pmod t$。真实分值的分段结构来自 [Friman 与 Nivasch 定理 1](https://arxiv.org/pdf/2007.00721#page=3)。这里从初始局面和 mex 重新证明该结构，再研究所有猜测轨迹。

令 $s_0=0,\ \alpha_0=d,\ \beta_0=dt$，递推为

$$
s_{i+1}=\beta_i+1,\qquad
\alpha_{i+1}=d(\alpha_i+1),\qquad
\beta_{i+1}=d(\beta_i+1).
$$

第 $i$ 代由左段 $[s_i,\alpha_i)$、边界 $\alpha_i$、右段 $(\alpha_i,\beta_i)$ 和边界 $\beta_i$ 组成。两处边界的值都是 $t$。左段分值为 $(n-s_i)\bmod t$，右段先算 $(n-\alpha_i)\bmod t$，再交换 0 和 $t-1$。详见 [分段证明](IMark/Research/IntervalTruth.lean) 和 [除法输入](IMark/Research/IntervalGates.lean)。

### 一代消除一格错位

1. 假设所有比 $j$ 小的分值都已在正确位置出现。若某格的预测和真值同为 $j$，后面 $t-1$ 格必都不能为 $j$。此后每次决定是否为 $j$ 时，较小分值的出现、前面是否有 $j$、除法是否提供 $j$ 都已一致。故一次命中锁定这一层。[逐层同步](IMark/Research/IntervalMatch.lean)
2. 在足够晚的左段内取一个离左端至少 $t$ 格的真实 $j$。该处或前 $t-1$ 格必有一次预测 $j$，否则 mex 不可能跳过 $j$。若它落在真值 $g>j$ 的位置，就追踪每隔 $t$ 格的下一次预测。
3. 左段内，除法提供的分值只能是 $t$ 或 $(g+1)\bmod t$。对正在追踪的 $j<g$，唯一可能的阻碍是 $j=0,\ g=t-1$，这时下一格是真零，预测也立刻对齐。右段有相似的结论。恰好落在边界前一格时，还要利用相邻两堆不可能同时整除。[跨步引理](IMark/Research/IntervalStride.lean)
4. 若还没合并，跨过两处边界会到 $\beta_i+g$。这是下一代左段，真实值为 $g-1$。包括 $g=1$ 时落在 $\alpha_i$ 的情况都已单独检查。错位每代下降，分值 $j$ 最多占用 $t-j$ 代。[下降证明](IMark/Research/IntervalDescent.lean)

从第一个足够晚的正代开始，依次处理 $0,\ldots,t-1$，至多用 $T=t(t+1)/2$ 代。下一段的前 $t-1$ 格都已完全一致，所以连其余分值也随之确定。`Clock.linear` 得到一个方便写出的充分条件

$$
n+1\ \ge\ d^T\bigl(d(a+t)+2\bigr)\quad\Longrightarrow\quad f(n)=G(n).
$$

这条[线性期限](IMark/Research/IntervalDeadline.lean)甚至允许初值任意大。常数很宽，当 $t=3$ 时另有[更小的期限和精确样本](RAY-SINGLE.md)。

### 越来越晚的错误

对任意 $i\ge1$，从 $a=s_i+2$ 起把前 $t-1$ 格全猜成 1。在 $n=\alpha_i-t$ 处仍有 $f(n)=0$、$G(n)=1$。原因是左段中真值为 1 的这一列不会被除法零分阻断，最初的错位能沿整列保留。写 $Q=d^i(d+1-t)$，则

$$
n-a=Q-t-3,\qquad 2(a-1)\le(t+1)Q.
$$

因此任意统一期限都能被超过，而在这一列起点上，等待的下界也是线性的。`Clock.witnesses` 给出[合法见证](IMark/Research/IntervalClass.lean)。固定 $t=4,d=5$ 时，前三组 $(a,n)$ 为 $(23,26),(108,151),(533,776)$。

## 其余除数为何有永久错误

假设 $t\ge3$ 且 $d\not\equiv1\pmod t$。真零点在 $dt$ 之前恰为 0 模 $t$，从 $dt$ 起恰为 1 模 $t$。这是 [Sopena 定理 4](https://arxiv.org/pdf/1509.04199) 的单除数结论。[RayOneInterval](IMark/Research/RayOneInterval.lean) 将它推广到所有除数模 $t$ 都不余 1 的任意非空有限集合，此时 $d$ 取最小除数。

对单除数，在模 $t$ 意义下选一个同时不同于 1 和 $d$ 的余数 $r$。充分晚以后，这一列永远无法除到真零。初值在该列猜 0，其他列猜 1。连续减法使这一列每隔 $t$ 格都是预测零，但实际都非零，见 [RayOneMissing](IMark/Research/RayOneMissing.lean)。

## 复核

在仓库根目录的 PowerShell 7 下，Lean 使用项目指定的工具链。最后一行需要 Node.js，独立检查有限样本。

```powershell
lake build IMark.Research.IntervalAll
lake env leanchecker IMark.Research.IntervalAll --verbose
node .\scripts\replay-interval.mjs
```

程序直接从零堆计算。默认检查 127 个单步最优见证、133 个分段样本（含截断的末段）、95 个错位见证、265 组缺余数规则的有限前缀。对全部参数的结论由 Lean 的归纳证明给出。
