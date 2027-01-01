# 两颗星的反向极限阵列

[首页](README.md) · [反向唯一性](IMark/Research/InverseLimit.lean) · [两条轨迹](IMark/Research/InverseRank.lean)

固定 $(u,v)=(1,4)$ 或 $(2,3)$，除法为 2 和 3。用 $Z(m)=1$ 表示石堆 $m$ 的真实分值是零。以下论证把原题的统一上界问题改写成一条无限轨迹的唯一性问题。**两局是否存在统一上界仍未判定。**

## 阵列怎样来自真实游戏

取整数指数 $i,j$ 和非负偏移 $t$。有限样本的一行记录

$$
X_{ij}(t)=Z(5q\cdot2^{n+i}3^{n+j}-t).
$$

偏移从零开始，越大表示位置越靠左。称无限阵列**真实可实现**，如果任给 $K$，都能选一组 $n\ge2K+1$ 和正整数 $q$，使整个盒子 $|i|,|j|,t\le K$ 同时匹配真实样本。不同的盒子允许使用不同的 $n,q$。即使固定 $q=1$，也一定有这种极限阵列。证明依次在每个有限盒子上保留无穷多个相同样本，再取对角极限。见 [compact](IMark/Research/InverseCompact.lean) 和 [smooth_exists](IMark/Research/InverseGrid.lean)。

记 $H_{ij}(t)$ 为除法能走到零分的指示位。极限满足

$$
\begin{aligned}
H_{ij}(t)&=[2\mid t]X_{i-1,j}(t/2)\lor[3\mid t]X_{i,j-1}(t/3),\\
X_{ij}(t)&=\neg\big(H_{ij}(t)\lor X_{ij}(t+u)\lor X_{ij}(t+v)\big).
\end{aligned}
$$

整除条件不成立的项取零。中心 $t=0$ 也满足这个递推，因为样本的中心是正整数并且同时被 2 和 3 整除。见 [Limit.law](IMark/Research/InverseGrid.lean)。

## 精确的判据

保持基行的除法输入 $H_{00}$ 不变，寻找另一条轨迹 $p(t)$，满足同一反向递推

$$
p(t)=\neg\big(H_{00}(t)\lor p(t+u)\lor p(t+v)\big).
$$

[uniform_iff 与 no_bound_iff](IMark/Research/InverseLimit.lean) 给出两种等价表述。

* 有统一上界，当且仅当对每个真实可实现的极限阵列，唯一的轨迹都是 $p=X_{00}$。
* 无统一上界，当且仅当存在一个真实可实现的极限阵列和一条轨迹 $p$，在每个连续 $v$ 格的窗口中，$p$ 与 $X_{00}$ 都至少有一处不同。

还能精确数出可能的轨迹条数。真实可实现的极限阵列中，每行都只有一条或两条完整反向轨迹。若有三条两两不同的轨迹，每对选一个能区分它们的偏移。把这三个偏移一起放回同一份足够长的真实样本，就会违背[真实游戏至多留下两类预测](IMark/Research/RankTwo.lean)的结论。因此无统一上界也等价于某份真实可实现的极限阵列的基行**恰有两条轨迹**。见 [Limit.at_most_two 和 two_iff](IMark/Research/InverseRank.lean)。

若有上界 $c$，每段 $c$ 个更新输入都能重置所有二进制初值。把有限盒子放回同一个真实样本，就知道其末尾 $v$ 格必须一致。反过来，若没有统一上界，已有的[第一局](IMark/Research/Transfer14.lean)和[第二局](IMark/Research/Transfer23.lean)二进制归约保证能找到任意晚才出错的预测。在出错之前，两条轨迹不可能在完整的 $v$ 格窗口上相同。选足够长的区间，就能在里面对齐一个 $5\cdot6^n$ 的正倍数，并在左侧留出所需空间。把真实阵列和另一条预测一起取极限，即得上述见证。

这里有两个不同的限制。允许 $q$ 变化，才能直接在任意长区间中选到指定整除度的中心。固定 $q=1$ 时，已证极限存在，尚未证明无统一界时必能在这一子族找到见证。另一方面，只满足反向递推的抽象阵列也未必已证明真实可实现，不能仅凭它有第二条轨迹就断定原题无统一界。

## 抽象阵列能提供什么

[Resolves.inflate 和 Resolves.unique](IMark/Research/InverseReset.lean) 给出一个限制。假设一份阵列的每行均在 $c$ 次更新后重置，另一份仅需满足递推。若两个父行的前 $R$ 个正偏移分别相同，则子行在所有 $t>0$ 且 $t+c\le2(R+1)$ 的偏移上也相同。因为决定该位所需的输入来自 $t$ 到 $t+c-1$，商最多为 $R$。因此所有行的前 $c-1$ 个正偏移已经唯一决定全部正偏移。这仍是整个整数指数网格上的数据。

另有一个将抽象重置传回真实游戏的**充分条件**。在一行中选锚点 $x$，把 $x-t$ 处读作开局第 $t$ 格。在 $6\mid x$、$v\le x$ 时，要求这一行和二分之一锚点的对应行在开局第 $3-u$ 格都为零分。再对二分之一和三分之一锚点递归提出同样的要求。深度 $k$ 可以复制真实开局从 1 到 $2^k v$ 的输赢位。若同一个抽象阵列有任意深度的这种结构，并且各行都在 $c$ 次更新后重置，则真实游戏的二进制重置上界也是 $c$，因而存在完整分值的统一上界。见 [Cone.copy、Deep.sync 和 Deep.uniform](IMark/Research/InverseOpening.lean)。尚未证明每个抽象重置阵列都有这种结构。

## 复核

在项目根目录、已配置 Lean 4.37.1 的 PowerShell 7 中运行

```powershell
lake build IMark.Research.InverseOpening IMark.Research.InverseRank
foreach ($module in @('Compact','Grid','Reset','Limit','Opening','Rank')) {
  lake env leanchecker "IMark.Research.Inverse$module" --verbose
  if ($LASTEXITCODE -ne 0) { throw "复核失败 $module" }
}
```
