# 第一局的最后例外与六层检查

[两局现状](STARS.md) · [射线分类](CATALOG14.md) · [可执行判据](IMark/Research/RayExitOracle.lean) · [独立复核](scripts/replay-ray-exit.mjs)

研究 [Table 1](https://arxiv.org/abs/2503.23196) 中减数为 $1,4$、精确除数为 $2,3$ 的游戏。记真实分值为 $G(x)$，$Z(x)$ 表示 $G(x)=0$，即局面必败。以下所有下标若无特别说明都是堆数。

**本文没有判定统一收敛上界是否存在。** 它给出一个局部判据。对任意给定的候选 $P$，只要知道 $P/3<y\le P$ 的真实胜负，就能用固定六层的局部计算判断 $P$ 是否为最后例外。如果能找到一个这样的 $P$，就能排除统一上界。要证明不存在这样的 $P$，仍需处理无穷多个候选。即便排除了所有候选，也只得到逐点收敛，仍须另证等待时间是否有统一上界。

## 例外是哪三类位置？

称一个必败位置为**例外**，当且仅当它满足

$$
B(x) = Z(x)\land
  (x\bmod 5=0 \lor x\bmod 5=2 \lor x\bmod 10=8).
$$

它们依次对应必败中心、必败镜像和偶下标的必败事件。例外只依赖这个位置自己的真实分值。用 $P$ 是最后例外表示 $B(P)$ 且所有 $x>P$ 都不满足 $B(x)$。

[基础定理](IMark/Research/RayExitBase.lean)证明，**逐点收敛失败当且仅当最后例外存在**。一边沿用[已有的七条尾部规律](IMark/Research/Transfer14Tail.lean)，另一边用所有必败中心都是例外。已知的[实际样本](IMark/Research/RaySampleExamples.lean)给出 $P\ge2\,250\,025$。

[向前传播定理](IMark/Research/RayExitAdvance.lean)对每个 $x\ge30$ 都成立。若 $B(x)$ 成立，且 $x$ 不属于下列两类，则 $(x,6x]$ 中还有另一个例外。因此最后例外只能满足

$$
P\bmod10=7 \quad\text{或}\quad P\bmod30=28.
$$

再用[近端的分支定理](IMark/Research/RayExitGate.lean)，两类都可以缩小。

* 奇数终点须满足 $P\bmod10=7$ 且 $P\bmod90\ne57$。$P-1$ 的两个减法后继都获胜，因此 $(P-1)/2$ 或合法时的 $(P-1)/3$ 至少一个必败。若是三分位置，它自身是例外。
* 偶数终点须满足 $P\bmod120=28$，而且 $P/4$ 与 $(P-4)/3$ 必须**同时**是较早的例外。它们分别是奇数镜像和偶下标事件。
* 两种情形中，倒数第二个例外 $Q$ 都存在，且 $Q+9\le P\le3Q+4$。这来自终点前八格没有例外，再结合下面的稀疏前驱判据。终点的余数排除了前驱判据中较宽的分支。

以上均为必要条件。

## 有限区间与稀疏检查

对**任意** $P\ge0$，[interval_test](IMark/Research/RayExitWindow.lean) 给出

$$
(\forall x>P,\ \neg B(x))
\quad\Longleftrightarrow\quad
(\forall P<x\le4P+20,\ \neg B(x)).
$$

右端还可以只查下面四行的并集，始终要求 $x>P$。

| 位置 | 检查到的闭端点 |
|---|---:|
| 所有位置 | $3P+4$ |
| $x\bmod30=18$ | $3P+54$ |
| $x\bmod360=48$ | $4P+20$ |
| $x\bmod360=228$ | $4P-40$ |

第二行也可截在 $4P+20$，自然数下标不会为负。这里未声称 $4P+20$ 是最优界。

证明的关键是[有限前驱定理](IMark/Research/RayExitBack.lean)。每个 $x\ge360$ 的例外都有一个更早的例外 $y$，满足以下至少一个条件。

* $x\le3y+4$。
* $x\bmod30=18$ 且 $x\le3y+54$。
* $x\bmod360=48$ 且 $x=4y+20$。
* $x\bmod360=228$ 且 $x+40=4y$。

若 $x$ 是 $P$ 后首个例外，必有 $y\le P$，于是得到表中的范围。小下标由 $2,7,25,78,185$ 五个经内核验证的必败样本覆盖。

### 为什么有限证书能够覆盖无限多个位置？

[向前证书](IMark/Research/RayExitCheck.lean)与[前驱证书](IMark/Research/RayExitPrior.lean)都把位置写成 $ak+b$，其中 $k$ 是任意自然数。对已确定的合法后继，两个端点不能同时必败。若 $6\mid a$，除以 2 或 3 的合法性完全由 $b$ 确定，还可以用“起点必败，或至少一个后继必败”这条约束。最后加上“起点是例外”和“指定范围内没有另一个例外”两个条件，推出矛盾。

[11 组向前证书](IMark/Research/RayExitAdvance.lean)、[24 组前驱证书](IMark/Research/RayExitBack.lean)与[17 组近端证书](IMark/Research/RayExitGateBook.lean)总共含 72 行、1,295 条提示。[近端检查器](IMark/Research/RayExitGateCheck.lean)允许额外指定另一格的胜负，然后证明这种组合与末端条件冲突。[Lean 检查器](IMark/Research/UnitProof.lean)验证每一次推理，余数分类也在内核中完成。实际在余数分类时只需检查模 360 的有限种余数，证明始终保留任意参数 $k$。

## 只读 $P/3<y\le P$ 的六层检查器

这里用布尔值 1 代表必败。候选 $P<10$ 可由小样本立即排除。对 $P\ge10$，令 $t$ 是输入位表，只有 $P/3<y\le P$ 这一段须来自真实游戏。其余位置在读取前被清零。

1. 用已知位初始化第 0 层。$P$ 以后的位全部置 0。
2. 做五轮同步更新。每轮保留前缀，把 $P$ 后三类可能例外的位置固定为 0。其余位置只在上一层的全部合法后继都为 0 时置 1。
3. 第六轮独立检查上表中的各个候选例外位置，放开固定为 0 的限制。若四种可能走法中的所有合法后继在第五层都为 0，就在该位置报警。

[首个报警定理](IMark/Research/RayExitOracle.lean)证明，若有报警，最小报警位置恰为 $P$ 后的首个真实例外。首个报警之后的预测没有这样的保证。没有报警则 $P$ 以后永远没有例外。`scan` 对应后一个判定，`finalTest` 还检查 $P$ 本身的余数和必败位。

六层的原因见[深度函数](IMark/Research/RayExitDepth.lean)和[递推正确性](IMark/Research/RayExitLayers.lean)。在 $P<x\le6P$ 中删去三类候选例外后，每个剩余位置赋予 1 到 5 的深度，每次走到仍未删去的后继时深度严格下降。回到前缀的最后一步一定落在 $P/3$ 之后。故五轮已足够还原首个真实例外之前的全部所需位置，第六轮可以检测首例外。这里的层数指单个输出位的依赖深度。汇总所有报警位置仍然需要遍历或并行归并，且获取输入位本身有计算成本。

### 真实前缀为什么重要？

[单次人工改动](IMark/Research/RayExitEdit.lean)从胜负恰为 $x\bmod5\in\{1,4\}$ 的周期基线出发。它以四格二进制种子开局，此后做真实的最小排除数更新。在 $P\ge17$ 且 $P$ 属于两类候选时，只强制把第 $P$ 格分值改为 0，然后继续让所有走法读取改动后的游戏。相对基线，必败格增加了 $P$，恰好少掉三个位置。

| $P$ 的余数 | 消失的三个必败位置 |
|---|---|
| $P\bmod10=7$ | $P+4,2P,3P$ |
| $P\bmod30=28$ | $P+1,2P,3P$ |

两个候选类别因此都能由改动的前缀实现。[样本对照](IMark/Research/RayExitExamples.lean)证明这些人为位表都能通过检查。取 $P=118$，人为位表通过，真实位表却在 128 首次报警。改动前缀没有满足原游戏的初始条件，因此不能用它排除原游戏的统一上界。

## 假设最后例外存在，原始射线从哪一格起完全正确？

对奇数 $n$，定义 $E(n)$ 表示对所有足够大的 $j$ 都有 $Z(5\cdot3^j n-2)$，对偶数令 $E(n)$ 为假。于是 $E(3n)\iff E(n)$。若 $15n-10>P$，则 $E(n)$ 当且仅当 $n$ 是奇数且 $Z(5n-2)$。所有激活的原始标签，也就是 $E(r)$ 且 $3\nmid r$ 的 $r$，都满足 $5r\le P+10$。见[标签条件](IMark/Research/RayExitLabel.lean)和[旧目录一致性](IMark/Research/RayExitCatalog.lean)。

比较模式 $I$ 从每个原始标签的 $5r$ 开始延拓。它和早先从 $45r$ 才启用标记的目录有相同的原始标签，但两种表示的有限前缀可能不同。下面的精确端点针对 $I$。

| 堆数 | $I$ 预测必败的条件 |
|---|---|
| $5n,\ 5n+2$ | 永远为假 |
| $5n+1$ | 不同时满足 $2\mid n+1$ 和 $E((n+1)/2)$ |
| $5n+3$ | $E(n+1)$ |
| $5n+4$ | $E(n+1)$ 和 $E(n+2)$ 都为假 |

[比较定理](IMark/Research/RayExitModel.lean)与[精确端点](IMark/Research/RayExitLast.lean)证明以下结论。

* 实际多出的最后一个必败位置恰为 $P$。预测为必败而实际获胜的最后一个位置恰为 $3P$。
* 对 $x>P+4$ 的预测必败位置，实际获胜当且仅当一个合法除法走到例外。
* 对所有 $x>2P+12$，有
  $$I(x)\land\neg Z(x)\iff 3\mid x\ \land\ 5\nmid x\ \land\ B(x/3).$$

[七条规律的最早下标](IMark/Research/RayExitLaw.lean)也恰能恢复 $P$。若 `Law b` 表示从块编号 $b$ 开始七条规律同时成立，块中心为 $5b$，则 `Law b` 当且仅当 $b$ 不小于下表的起点。

| 终点 | 最小 $b$ | 再提前一格的障碍 |
|---|---:|---|
| $P\bmod10=7$ | $(3P+4)/5$ | 右侧规则 |
| $P\bmod30=28$ | $(3P+11)/5$ | 三倍规则 |

## 复核

在仓库根目录运行以下命令。前四行编译所有本页的 Lean 模块。最后一行调用独立的 Node.js 脚本重放三组仿射证书，并将 $10\le P\le10000$ 的首个报警与直接递推逐一比较。样本比较用于复核实现，普遍命题由 Lean 证明。

```powershell
lake build IMark.Research.RayExitLaw
lake build IMark.Research.RayExitCatalog
lake build IMark.Research.RayExitExamples
lake build IMark.Research.RayExitGate
node .\scripts\replay-ray-exit.mjs
```
