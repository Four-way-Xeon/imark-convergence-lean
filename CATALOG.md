# 第二局的有限射线分类

[首页](README.md) · [第一局分类](CATALOG14.md) · [有限修改](EDITED.md) · [原游戏的计数规律](COUNTS.md) · [复核](VERIFY.md)

考虑减法和除法均取 $\{2,3\}$ 的游戏。令 $f(n)$ 表示堆数为 $n$ 时的分值，$Z(n)$ 表示 $f(n)=0$，也就是轮到走的一方必败。允许先指定有限个分值，从某处开始每一步都按原规则求最小缺失非负整数（mex），包括读取 $f$ 自己的二分和三分位置。这个条件在 Lean 中叫作 `SelfTail 2 3 N f`。

**分类定理。** 只看五的倍数最终都获胜的这类序列，把从某处起胜负完全相同的序列归为一类。每一类都恰好对应一个满足以下条件的有限集合 $S$，每个这样的集合也都能实现。

* $S$ 的元素是不能被 3 整除的正整数。
* 若 $r\in S$，则 $2r\notin S$。

集合可为空，也允许同时包含 $r$ 与 $8r$。等价关系只比较零分位置。两个非零分值是否相等并不影响它。

对**从零堆开始的原游戏**，已有的五倍数判据和 [`Later23.interval`](IMark/Research/Later23.lean) 进一步给出一个结论。逐点收敛失败当且仅当存在唯一的**非空**集合 $S$ 表示真实胜负尾部。这个等价关系尚未判定原游戏属于哪种情形，也没有判定统一收敛上界的存在性。论文中的猜测始终读取原游戏的除法后继，有限修改模型中的除法后继会随 $f$ 改变。

## 如何从集合读出胜负

每个 $r\in S$ 给出一条射线。记 $E(x)$ 表示存在 $r\in S$ 与整数 $j\ge 0$，使得 $x=90r\cdot3^j$。这里采用 90 作为起始倍数，能把不同中心的短距离影响分开。把一条射线的起点再乘 3 只会改动有限项。

定义 $L(x)$ 表示中心 $x$ 的左邻必败，$R(x)$ 表示右邻必败。对任意命题函数 $P$，记 $D_dP(x)$ 表示 $d\mid x$ 且 $P(x/d)$。负下标处的命题视为假。令

$$
\begin{aligned}
J(x)&=E(x)\land D_8 E(x),\\
L(x)&=E(x)\lor J(x-5),\\
R(x)&=D_2 L(x).
\end{aligned}
$$

在足够大的五倍数 $x$ 上，完整胜负公式为

| 堆数 | 必败的充要条件 |
| --- | --- |
| $x$ | 永不成立 |
| $x+1$ | $R(x)$ |
| $x+2$ | $\neg L(x)\land\neg D_2R(x)\land\neg D_3L(x+5)$ |
| $x+3$ | $\neg R(x)\land\neg R(x+5)\land\neg D_3R(x)$ |
| $x+4$ | $L(x+5)$ |

**相差八倍的例子。** 取 $S=\{1,8\}$ 和 $y=720\cdot3^j$。因为 $E(y)$ 与 $E(y/8)$ 都成立，$J(y)$ 也成立。于是 $L(y+5)$ 与 $R(2y+10)$ 成立，公式在 $y+4$ 与 $2y+11$ 还会给出两个必败点。若只留下其中一条射线，这两个附加点就会消失。这里必须在求右邻之前先计入左邻的交互项。

**区分两份清单。** 取任意不被 3 整除的正整数 $r$，在堆数 $90r\cdot3^j-1$ 处查询公式，结果为必败恰好表示 $r\in S$。这对公式的每个 $j\ge0$ 都成立，对同一类中的实际序列则从充分大的 $j$ 起成立。两份不同的清单因此能在任意远处区分。

## 为什么两个方向都成立

**必要性。** 假定 $B\ge200$，从堆数 $B$ 起胜负递推成立，且所有不小于 $B$ 的五倍数都获胜。

1. 每组五格的两个通常必败位置至少保留一个。对前一个五倍数的左右邻追溯时，每 180 格出现的整除关系能截断连续继承。新出现的左邻例外只能来自三分位置，新出现的右邻例外只能来自二分位置。
2. 设 $A(n)=Z(10n-1)$。从 $n\ge210B$ 起，$A(n)$ 等价于 $3\mid n$ 且 $A(n/3)$。去掉这些编号的全部因子 3，得到的标记都不超过 $210B$。如果同时含有 $r$ 与 $2r$，把两条射线提升到同一层，二分后继与减法后继的限制就会冲突。
3. 奇数中心的左邻还可能来自八倍交互项。把这条规律连同右邻的二倍关系代入其余两格的递推，得到上表。Lean 中的 `Tail.recover` 给出显式充分阈值，所有 $n\ge10^6 B$ 都满足完整胜负公式。

**充分性。** 给定合法清单 $S$，取其任意非负整数上界 $m$。逐格验证上表，从 $90m+10$ 起，每个位置必败恰好等价于所有合法后继都获胜。证明用到的排斥条件只有相差两倍的标记不能共存。对任意 $a$，保留原游戏在 $[0,a)$ 的完整分值，在 $[a,M)$ 根据公式只填 0 或 1，然后从 $M=\max(3a+3,90m+10)$ 起按完整 mex 更新。此后所有后继都已进入公式适用范围，强归纳保证从 $a$ 起胜负始终符合清单。`Family.realize` 与 `Catalog.realize` 分别给出构造及其参数。

**原游戏的线性阈值。** 假定所有 $x\ge N$ 且 $5\mid x$ 的位置都获胜，`actual_law` 直接给出 [`Rays.Law`](IMark/Research/RankRays.lean) 的六项结论，起始块编号可取 $1700(N+200)$。这是该结构各字段使用的编号，和上表完整公式针对的堆数是两种不同的量。

## Lean 入口与复核

命名空间为 `IMark.Long.SparseWaves.RayCode23`。下列模块依次构成证明。

| 文件 | 入口定理 |
| --- | --- |
| [RayShape23](IMark/Research/RayShape23.lean) | `Family.link_iff`、`Family.law` |
| [RayCatalog23](IMark/Research/RayCatalog23.lean) | `Catalog.read`、`Catalog.identify`、`Family.realize`、`Catalog.realize` |
| [RaySources23](IMark/Research/RaySources23.lean) | `Tail.even_law`、`Tail.right_law`、`Tail.odd_law` |
| [RayLabels23](IMark/Research/RayLabels23.lean) | `Tail.marked_iff`、`Tail.catalog`、`Tail.recover_mark` |
| [RayClass23](IMark/Research/RayClass23.lean) | `Tail.classification`、`Represents.same_iff`、`classify`、`realize` |
| [RayActual23](IMark/Research/RayActual23.lean) | `actual_law`、`actual_nonempty`、`actual_iff` |

在仓库根目录的 PowerShell 7 中，使用项目指定的 Lean 工具链执行以下两条命令。第一条从源码构建入口和依赖，第二条让独立检查器重放六个模块。

```powershell
lake build IMark.Research.RayActual23
lake env leanchecker IMark.Research.RayShape23 IMark.Research.RayCatalog23 IMark.Research.RaySources23 IMark.Research.RayLabels23 IMark.Research.RayClass23 IMark.Research.RayActual23 --verbose
```
