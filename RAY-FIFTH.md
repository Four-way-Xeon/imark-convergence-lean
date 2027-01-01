# 保留两组减数，只给一个除数

[首页](README.md) · [单除数分类](IMark/Research/RayFifthClass.lean) · [精确等待定理](IMark/Research/RayFifthPairs.lean) · [数据表与样例复算](scripts/replay-ray-fifth.mjs)

保留 [Table 1 两个星号游戏](https://arxiv.org/abs/2503.23196) 的减数 $S=\{1,4\}$ 或 $\{2,3\}$，把合法除法改成**只允许除以单个整数 $d\ge2$**。除以 6 要求堆数是正的 6 的倍数，原题则可以分别除以 2 或 3。两种规则产生不同的除法输入，以下分类没有决定原题。

[已有的单除数定理](IMark/Research/ResidueFamilySingle.lean) 排除了统一收敛上界。现在可以进一步确定**哪些游戏的每个起点仍会收敛**。

| 任意一种减数对 | 结论 |
|---|---|
| $d\equiv1\pmod5$ | 每个起点最终一致。等待时间至多线性增长，在无穷多个起点精确达到线性量级 |
| $d\not\equiv1\pmod5$ | 每个足够晚的起点都有永久分歧的一对合法轨迹 |

划分完全由除数模 5 决定。对应的 Lean 定理是 [classify14 和 classify23](IMark/Research/RayFifthClass.lean)，命名空间 `IMark.Driven.Fifth`。

对逐点收敛的分支，现已证明[全部起点的精确时间](STAIRS.md)。以下是其中一组便于直接书写的等式，另给出最后分歧的两个具体分值。

## 无穷多个起点的精确时间

设 $d=6,11,16,\ldots$，取任意 $h\ge3$，写

$$
P=d^h,\qquad g=\frac{P-d}{d-1}=d+d^2+\cdots+d^{h-1}.
$$

起点为 $a$ 时，从 $a$ 起连续猜 $v=\max S$ 个值，之后减法读取自己的预测，除法读取真实博弈值。$T$ 是所有合法猜测从 $a+T$ 开始完全一致所需的最短时间。

| $S$ | 起点 $a$ | 精确等待 $T$ | 最后分歧位置 $a+T-1$ |
|---|---:|---:|---:|
| $\{1,4\}$ | $P-4$ | $P+g+5$ | $2P+g$ |
| $\{2,3\}$ | $2P-3$ | $3P+3g+4$ | $5P+3g$ |

例如 $d=6,h=3$ 时，$P=216,g=42$。第一局从 212 开始，最后分歧在 474，所有轨迹从 475 起一致。第二局从 429 开始，最后分歧在 1206，所有轨迹从 1207 起一致。两局都有只用 $0,1,2$ 的合法初猜，使最后的两个分值分别为 2 和 3。

任取起点 $a$，写 $u=\min S$。在满足下式的所有位置 $m$，每组合法猜测都等于真实博弈值。

$$
5m\ \ge\ 14\max\{u d^3,\ d(a+v)\}.
$$

此外，真实完整博弈值可以由一台至多 20 状态的机器从高位到低位读取 $d$ 进制堆数后给出。这些结论合在 [one_four 与 two_three](IMark/Research/RayFifthPairs.lean) 中。

## 为什么公式里会出现几何级数

1. **验证真值。** 两组减数各分 $d=6$ 和 $d=11+5k$ 两种情况。用[数字转移表](IMark/Research/RayFifthLetters.lean) 记录正前缀的状态。宽度为 $d$ 的对齐区块只有第一步可能有除法。记录区块左边的少量真值，即可检查所有减法选项。[correct](IMark/Research/RayFifthValues.lean) 证明每个输出都满足真实游戏递推。
2. **压缩猜测。** 最近 $v$ 个分值有 $4^v$ 种可能。经过第一个完整区块时，若两个输入记忆对四种可能的除法分值都产生同一输出，就可选一个代表。[basic](IMark/Research/RayFifthMemory.lean) 将所有记忆归到一张有 30 个代表的表。表的大小是统一取值，未主张最小。
3. **按尺度组合。** [RayFifthLevel](IMark/Research/RayFifthLevel.lean) 对四种情形分别检查完整转移。当 $d=11+5k$ 时，前 11 个子区块之后每五个子区块重复，且取前 11 和前 16 个的复合函数相同。于是所有 $k$ 都被覆盖。宽度 $d^4$ 以后每五层重复。[aligned_effect](IMark/Research/RayFifthBlocks.lean) 用归纳证明这些表对所有高度的实际区块都正确。
4. **追踪最后分歧。** 令 $j=2u-1$。从 $uP$ 起读完 $j$ 个宽度 $P$ 的完整区块，剩余记忆可分入两类。在下一块中跳过 $j$ 个子区块，继续考察第 $j$ 个子区块，编号从 0 开始。两类记忆仍能区分。重复这一过程，累计跳过 $jg$ 个位置。[RayFifthPath](IMark/Research/RayFifthPath.lean) 检查两类记忆的封闭性和可实现性，[RayFifthFront](IMark/Research/RayFifthFront.lean) 定位最后一次分歧，[RayFifthExact](IMark/Research/RayFifthExact.lean) 证明初猜合法并给出一般起点的上界。

## 为什么剩下的除数会永久出错

若某个余数类的真实值从某处起都非零，且在这些位置没有除法能到达真零点，就把初始窗口中这个余数类的位置填 0，其余位置填 1。两个减数之和是 5，一次零猜测会阻止它后面偏移 $u,v$ 的位置为零，因而偏移 5 处再次为零。这组猜测在该余数类上永久出错。

[RayFifthNegative](IMark/Research/RayFifthNegative.lean) 用[已有余数法](IMark/Research/ResidueFamily.lean) 的递推证书构造这样的余数类。还允许非空的多除数集合 $D$，只要满足下面任意一行。

| 全部除数模 5 的余数 | 永久出错的余数类 |
|---|---|
| 只出现 0 和 2 中的一个或两个 | $2u-1$ |
| 全部为 3 | 0 |
| 全部为 4 | 0 |

原题 $D=\{2,3\}$ 跨越了前两行，仍需解决两个除法输入共同作用的问题。

## 单独复核

在仓库根目录的 PowerShell 7 中使用 [Lean 指定版本和标准库](VERIFY.md)。

```powershell
lake build IMark.Research.RayFifthClass
lake env leanchecker IMark.Research.RayFifthClass
```

可选的 `node .\scripts\replay-ray-fifth.mjs` 使用 Node.js 22 或更高版本。脚本从游戏规则重新生成 12 组数据表，包括 55 种不同的区块映射。它还对 16 个实例直接穷举所有合法初猜，每个起点分别有 81 或 27 种。有限计算用于复核，适用于全部除数和高度的证明由 Lean 完成。
