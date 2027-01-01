# 有限状态机给出除法输入时，如何判定收敛？

[首页](README.md) · [判定器](IMark/Research/RayPointwiseGame.lean) · [小例子](IMark/Research/RayPointwiseExamples.lean) · [单除数分类](RAY-SINGLE.md)

设正减数集合 $S$ 有限、非空，$w=\max S$。精确除数集合 $D$ 有限，元素都至少是 2。在起点 $a$ 合法猜测连续 $w$ 项，之后减法使用猜测值，除法始终读取真实值。[Rules](IMark/Research/ComplexityDriverGame.lean) 给出了精确定义。

假设一台 $N$ 状态的有限自动机，从高位到低位读取堆数的 $b$ 进制数字，能正确给出该位置全部合法除法选项的真实分值列表。这里 $b\ge2$，空列表也要正确。**在这个前提下，两种收敛均可判定。** [Source.trichotomy](IMark/Research/RayPointwiseGame.lean) 给出三种互斥的结果。

| `Source.answers` | 实际含义 |
|---|---|
| `(true,true)` | 存在所有起点、所有合法猜测共用的等待上界 |
| `(true,false)` | 每次最终都会一致。在所有起点上等待至多线性增长，沿一条几何级数的起点至少线性增长 |
| `(false,false)` | 从每个足够晚的起点，都能找出一对合法猜测，在之后每个宽度为 $w$ 的窗口里至少一处不同 |

首位表示逐点收敛，第二位表示统一上界。统一上界总能推出逐点收敛。[单除数的实例](RAY-SINGLE.md) 给出了中间情形的无限族。

## 给判定器什么输入

* 已有正确性证明的除法输入机，可以直接用 `Source.answers`。正确性引理是 `Source.answers_sound`，所需前提是 `A.Reads hb R.inputs`。
* 只有一台候选的完整博弈值自动机时，使用 `Candidate.fullVerdict`，再给出有限代表元的搜索上限 $L$。候选必须正确处理前导零。验证成功返回 `some (point,uniform)`，其中两个判断都有证明。返回 `none` 可能源于候选错误，也可能是 $L$ 太小。`Candidate.full_complete` 说明存在成功的 $L$ 当且仅当候选正确且满足前导零条件。
* 用于两个星号游戏的[专用证书](RAY-WEIGHT.md)只需要真实胜负位。这里的通用接口需要更多信息。现有结果没有为两个星号游戏提供经验证的自动机。

## 为什么逐点收敛只需有限检查

设 $M=(|S|+|D|+1)^w$，记录最近 $w$ 个数字的所有可能记忆。给定堆数 $n$ 的除法输入后，推进一步就是在这 $M$ 个状态上作用一个函数。若一个区间的复合函数为常值，所有进入该区间的记忆都会合并。

[settles_iff](IMark/Research/RayPointwise.lean) 证明，逐点收敛等价于从每个正位置出发都能读到一个这样的区间。关键是任意初始记忆经过 $w$ 步更新后，都能当作合法初猜重新开始。这条等价和永久分歧刻画 `failure_iff_persistent` 对任意上述有限规则成立，无须自动机。

对每个数字前缀状态，记录追加 $i$ 位所覆盖的全部 $b^i$ 个位置的复合函数，合称表 $T_i$。下一张表按数字从小到大的次序组合前一张表。先后读入所有非零首位的行，就得到 $[b^i,b^{i+1})$ 的作用，见 [shell_sound](IMark/Research/RayPointwiseScale.lean)。

[两速查找](IMark/Research/RayPointwiseSearch.lean) 让两张表每轮分别推进一层与两层，直到首次遇到 $T_k=T_{2k}$，$k>0$。表总数至多 $(M^M)^N$，故 $k$ 不超过此数。运行时只比较当前的表。此后每 $k$ 层的作用相同。将这一个周期的复合函数重复 $M$ 次，检查它是否为常值。有限函数若最终把全部状态合并，至多 $M$ 次就能做到，见 [pointAt_iff 与 point_decides](IMark/Research/RayPointwiseLoop.lean)。

* 若通过，取 $K=b^{(M+1)k}$。每组合法轨迹在 $m+w\ge K(a+w)$ 时一致。
* 若失败，从每个 $a\ge\max(w,b^k)$ 可构造永久分歧的一对合法轨迹。

统一判据使用[有限层数上界](IMark/Research/ComplexityDriverPump.lean) $(M-1)(N+N^2+N^3)$。若失败，[Source.geometric](IMark/Research/RayPointwiseGame.lean) 找到固定的 $x>0$、$i\ge0$、$1\le p\le N$。对每个 $t\ge0$ 令 $Q=b^{i+tp}$、$a=xQ$，有 $Q\ge2w$，且一对从 $a$ 开始的合法猜测在 $[a,a+Q)$ 内每个完整的 $w$ 项窗口都有分歧。这解释了中间情形的线性下界。两个判定器都可能很昂贵，尤其是 $w$ 较大时。

## 单独复核

在仓库根目录的 PowerShell 7 中使用 [Lean 指定版本和标准库](VERIFY.md)。

```powershell
lake build IMark.Research.RayPointwiseExamples
lake env leanchecker IMark.Research.RayPointwiseGame
lake env leanchecker IMark.Research.RayPointwiseExamples
```

[六个例子](IMark/Research/RayPointwiseExamples.lean) 分为两类。前三个是逐位更新的抽象例子，分别在 2 的幂位置、从不、每步强制合并。后面是实际游戏检查，覆盖纯减一的永久分歧、错误候选的拒绝，以及减一或除二的统一收敛。命名空间均以 `IMark.Driven` 开头。
