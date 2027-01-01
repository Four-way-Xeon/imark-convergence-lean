# 第一局的有限射线分类

[首页](README.md) · [第二局分类](CATALOG.md) · [有限修改](EDITED.md) · [原游戏的计数规律](COUNTS.md) · [复核](VERIFY.md)

第一局允许减 1、减 4，整除时还可除以 2 或 3。令 $f(n)$ 为分值，$Z(n)$ 表示 $f(n)=0$，即当前玩家必败。允许先给定有限个分值，之后始终对自身各个后继取最小缺失非负整数（mex）。这个条件在 Lean 中叫 `SelfTail 1 4 N f`。

**分类定理。** 在五的倍数最终都获胜的这类序列中，把从某处起胜负完全相同的序列归为一类。各类与**任意有限个与 6 互素的正整数组成的集合**一一对应。允许空集。对任意这样的集合，即使要求保留任意长的真实开头，也只需再指定有限个分值，就能使此后的完整 mex 递推实现相应胜负。

对**从零堆开始的原游戏**，逐点收敛失败当且仅当存在唯一的**非空**集合表示真实胜负尾部。这用到了五倍数判据和 [`Later14.interval`](IMark/Research/Later14.lean)。原游戏是否具有这样的尾部仍未确定。模型中的有限修改也会改变以后读到的除法后继，论文里的猜测始终读取真实除法后继。因此这个构造没有判定论文要求的统一收敛界。

## 五格公式

设标记集合为 $S$。把每个标记 $r$ 对应的 $45r,135r,405r,\ldots$ 称为一条射线。记 $E(y)$ 表示 $y=45r\cdot 3^j$，其中 $r\in S$ 且 $j\ge0$。记 $D_2E(y)$ 表示 $2\mid y$ 且 $E(y/2)$。对充分大的五倍数 $x$，一整组五格满足下表。

| 堆数 | 必败的充要条件 |
| --- | --- |
| $x$ | 永不成立 |
| $x+1$ | $\neg D_2E(x+5)$ |
| $x+2$ | 永不成立 |
| $x+3$ | $E(x+5)$ |
| $x+4$ | $\neg E(x+5)\land\neg E(x+10)$ |

例如取 $S=\{1,5\}$。对每个 $y=45\cdot 3^j$ 或 $y=225\cdot 3^j$，公式在 $y-2$ 添加一个必败点，在 $y-6,y-1,2y-4$ 删去通常的必败点。取空集则恰好只在模 5 的余数 1、4 处必败。

每个不能被 3 整除的正整数 $r$ 都可以单独查询。公式在 $45r\cdot3^j-2$ 处必败恰好表示 $r\in S$。这件事对公式的每个 $j\ge0$ 成立，对符合公式的实际序列则从充分大的 $j$ 起成立。两份不同的清单在任意远处都可以区分。

## 怎样证明

给定 $B\ge200$，假定堆数不小于 $B$ 时胜负递推成立，而且其中所有五倍数都获胜。

1. **复用局部证书。** [RayLocal14](IMark/Research/RayLocal14.lean) 把原有的 [131 格证书](IMark/Research/Waves14Book.lean) 用于任意满足上述条件的胜负序列。只要窗口从不小于 $81B$ 的位置开始，证明用到的递推位置就都不小于 $B$。当五倍数 $x\ge82B$ 时，$x-2$ 必败会迫使 $3\mid x$ 且 $x/3-2$ 必败。右侧 $x+2$ 的来源是 $(x-5)/3+2$。
2. **排除不相容的来源。** 连续追溯两次得到模 9 限制。右侧例外若出现在偶数编号的中心，二分位置会被同时要求必败和获胜。奇数编号的右侧例外又必须继承自偶数编号。消去右侧例外后，左侧例外只能留在奇数编号上。
3. **得到有限清单。** 令 $A(n)=Z(5n-2)$。只要 $n\ge17B$ 且 $A(n)$ 成立，就有 $3\mid n$ 且 $A(n/3)$ 成立。从 $n\ge2600B$ 起，$A(n)$ 与 $A(3^j n)$ 对每个 $j\ge0$ 都等价。将这些编号除尽因子 3，标记都不超过 $17B$，并且全是奇数。完整五格公式对所有堆数 $n\ge40000B$ 成立。
4. **反向构造。** 给清单选一个上界 $m$。由于标记是奇数，每个射线中心模 180 的余数都是 45 或 135，满足已有 [`Four.Family.response`](IMark/Research/SparseWaves14.lean) 的条件。保留真实分值在 $[0,a)$ 的部分，在 $[a,M)$ 只按公式填 0 或 1，其中 $M=\max(3a+4,45m)$。从 $M$ 起恢复完整 mex 递推，所有后继都已进入公式适用范围，胜负因此一直符合清单。

**原游戏的线性阈值。** 假定所有 $x\ge N$ 且 $5\mid x$ 的堆都获胜，`actual_law` 给出 [`Phase14.Tail.Law`](IMark/Research/Transfer14Tail.lean) 的七项结论，起始块编号可取 $7800(N+200)$。块编号 $n$ 对应中心 $5n$。

## Lean 入口与复核

命名空间为 `IMark.Long.SparseWaves.RayCode14`。

| 文件 | 入口定理 |
| --- | --- |
| [RayLocal14](IMark/Research/RayLocal14.lean) | `Certificate.at_center` |
| [RaySources14](IMark/Research/RaySources14.lean) | `Tail.no_mirror`、`Tail.odd`、`Tail.triple`、`Tail.left`、`Tail.right` |
| [RayCatalog14](IMark/Research/RayCatalog14.lean) | `Catalog.read`、`Catalog.identify`、`Catalog.realize` |
| [RayLabels14](IMark/Research/RayLabels14.lean) | `Tail.descend`、`Tail.lift_event`、`Tail.catalog`、`Tail.recover_event` |
| [RayClass14](IMark/Research/RayClass14.lean) | `Tail.classification`、`Represents.same_iff`、`classify`、`realize` |
| [RayActual14](IMark/Research/RayActual14.lean) | `actual_law`、`actual_nonempty`、`actual_iff` |

在仓库根目录的 PowerShell 7 中，使用项目指定的 Lean 工具链执行以下两条命令。第一条从源码构建入口和依赖，第二条让独立检查器重放六个模块。

```powershell
lake build IMark.Research.RayActual14
lake env leanchecker IMark.Research.RayLocal14 IMark.Research.RaySources14 IMark.Research.RayCatalog14 IMark.Research.RayLabels14 IMark.Research.RayClass14 IMark.Research.RayActual14 --verbose
```
