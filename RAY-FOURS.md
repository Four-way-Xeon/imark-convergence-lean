# 第一局的 1 和 4，以及一个只看胜负的五格判据

[两局现状](STARS.md) · [有限射线](CATALOG14.md) · [前缀状态数](RAY-STATES.md) · [局部判据](IMark/Research/RayPaidTest.lean)

本页研究 [Table 1](https://arxiv.org/abs/2503.23196) 的第一局，减数为 1、4，精确除数为 2、3。记真实分值为 $G(x)$，分值 0 表示必败。**还没有判定这一局是否有统一收敛上界。** 本页的等价判据针对逐点收敛，即允许等待时间随起点变化。证明逐点失败足以排除统一上界，反向推论不在这里的结果中。

## 五格判据

记 $Z(a,\ell)$ 为 $[a,a+\ell)$ 中分值 0 的个数，$F(a,\ell)$ 为分值 4 的个数。定义两个取值为 0 或 1 的指示量

$$
U(x)=[G(x)=4],\qquad
V(x)=[6\mid x\ \text{且}\ x-4,x-1,x/2,x/3\ \text{中恰有一个必败}].
$$

在这里涉及的正位置上 $U(x)\le V(x)$，因为取值 4 要求四个后继的分值覆盖 0、1、2、3。$V$ 仅查胜负。给定 $W=U$ 或 $V$，令

$$
P_W(n)=Z(5n-1,5)+W(10n-12)+W(5n-7).
$$

以下三个条件等价，见 [failure_iff_exact、failure_iff_covered、failure_iff_single](IMark/Research/RayPaidTest.lean)。

1. 逐点收敛失败。
2. 对所有充分大的 $n$，有 $P_U(n)=2$。把等号放宽为 $\ge2$ 也等价。
3. 对所有充分大的 $n$，有 $P_V(n)\ge2$。

还有一个带**明确有限窗口**的版本，见 `bounded_iff` 和 `cutoff`。逐点收敛当且仅当对每个整数 $B\ge0$，区间

$$
B\le n\le7776(B+15)+177
$$

里都有一个 $P_V(n)<2$。如果某一个窗口没有这样的 $n$，就能保证所有不小于 $180(B+15)$ 的 5 的倍数都是必胜位置。这里的窗口端点是块编号。为使小编号也有定义，Lean 把自然数减法的负结果截为 0。验证任意一个有限窗口不能证明所有窗口都存在命中。

### 反向证明怎样复核

[九行模型](IMark/Research/RayPaidClause.lean) 检查一个必败中心 $5n$ 能否紧跟在必胜中心 $5n-5$ 之后。取 $n\ge270$，九行的块中心为 $\lfloor2n/d\rfloor$，其中 $d=2^i3^j$，$0\le i,j\le2$。对每行中心附近从偏移 $-10$ 到 $+11$ 的 22 个块，假设 $P_V\ge2$，共至多 198 次测试。

* [坐标与整除](IMark/Research/RayPaidCells.lean) 在每行把真实堆数绑定到布尔变量，使用零值的“所有后继非零”规则。
* [标记与两倍坐标](IMark/Research/RayPaidRows.lean) 检查 $V$ 为真时的必要条件。模型只保留用得上的约束，因此每个真实游戏窗口都满足它们。
* [计数与桥接](IMark/Research/RayPaidBridge.lean) 把五个胜负位与两个标记组成七位。任删一位仍至少有一个真位，恰好表示原七位中至少有两个真位。
* [720 行证书](IMark/Research/RayPaidBook.lean) 由[归结检查器](IMark/Research/Transfer14Check.lean)在 Lean 内核中复算。上述条件与新一段必败中心的开头不相容。[独立脚本](scripts/replay-ray-fours.mjs) 不调用求解器，重建 22,017 条输入约束，重放 16,708 次归结并检查最后得到空子句。

任意 $n\ge540$ 的必败中心 $5n$ 都能追溯到一个 $n/2<m\le n$ 的新起点。否则连续向前会同时得到一个正堆数及其两倍都必败，与可以除以 2 冲突。于是 [obstruction](IMark/Research/RayPaidTest.lean) 给出某个 $k$ 满足 $\lfloor n/36\rfloor\le k+10$、$k\le2n+11$ 和 $P_V(k)<2$。再用[已有的有限前驱界](IMark/Research/PredecessorBounds.lean)就得到上述有限窗口。

## 若逐点失败，数值序列必须是什么样？

以下结论都保留**逐点失败**这个前提。记射线事件为 $E(r)=[G(5r-2)=0]$。根据[原游戏的射线定理](IMark/Research/RayActual14.lean)，足够晚的事件位置由有限非空清单乘以 3 的幂产生。

### 数值 1 固定在一个余数类上

[第一个数值定理](IMark/Research/RaySideFirst.lean)证明，所有充分大的 $n$ 都有

$$
G(5n+2)=1.
$$

若已知从 $N$ 开始 5 的倍数都获胜，则 $n\ge1\,404\,000(N+200)$ 就足够。利用[已有的 $30m+7$ 零值判据](IMark/Research/PlusSeven14Test.lean)，$G(5n+2)$ 最终恒为 1、$G(30n+7)$ 最终恒为 1 又都分别等价于逐点失败。见 [two_iff、seven_iff](IMark/Research/RaySideCriterion.lean)。

出现事件时 $G(5n-2)=0$，能把 $5n+2$ 的分值定为 1。在两个事件之间，前一块的分值 1 会排除相邻位置的 1，令规律向前传播。紧邻下一个事件之前的块，需要额外查看三分位置的二分后继。

在中心，记 $A(n)=[G(5n)=1]$。晚期两个减法后继都不能取 1，故 [center_one、stable](IMark/Research/RaySideCentre.lean) 给出

$$
A(n)=\neg\bigl((2\mid n\land A(n/2))\lor(3\mid n\land A(n/3))\bigr),
\qquad A(36n)=A(6n).
$$

### 数值 4 的全部晚期位置

对所有充分大的 $x$，[four、four_half、four_right、four_triple](IMark/Research/RaySideFour.lean) 证明

$$
\begin{aligned}
G(x)=4
&\iff x=10r-12\ \text{且}\ E(r)\ \text{对某个}\ r\ \text{成立}\\
&\iff x\bmod10=8\ \land\ G(\lfloor x/2\rfloor+4)=0\\
&\iff x\bmod10=8\ \land\ G(x+8)=2\\
&\iff G(3x+24)=4.
\end{aligned}
$$

当 $x=10r-12$ 且 $E(r)$ 时，按 $x-4,x-1,x/2,x/3$ 的顺序，四个后继的分值恰为 **0、1、3、2**。这里用到[射线附近的精确数字](IMark/Research/RaySideLetters.lean)。中心 $5n$ 不能在尾段取得 4。

### 零值少掉多少，能直接由 4 来数

对所有充分大的 $n$ 和**任意** $\ell\ge0$，[balance](IMark/Research/RaySideBalance.lean) 证明

$$
Z(5n-1,5\ell)+F(10n-12,10\ell)+F(5n-7,5\ell)=2\ell.
$$

这是五格等式在任意长度上的精确版本。还有一个固定整数 $r\ge100$，对每个充分大的 $x$ 都满足

$$
F(x,2x+24)=r,\qquad Z(5x-1,10x)+2r=4x.
$$

也就是说，每个 $[x,3x+24)$ 里的 4 都有相同的个数。这个个数正是幸存射线的条数，且前缀零值亏损 $2N+7-5Z(0,N)$ 的以 3 为底的对数系数恰为 $10r$。见 [four_rate](IMark/Research/RaySideCount.lean)，下界 100 复用了[已有的射线样本结论](IMark/Research/RayMinimum.lean)。

## 第一局完整分值的前缀状态数

令 $\eta(m)$ 表示从 $m$ 中移除的全部因子 2 和 3 的个数的奇偶性，偶为 0，奇为 1。在逐点失败假设下，普通五格块的分值按顺序为

$$
(G(5m),G(5m+1),G(5m+2),G(5m+3),G(5m+4))
=(1+\eta(m),0,1,2,0).
$$

[first_sparse](IMark/Research/RaySideSupport.lean) 证明，在截止值 $X$ 前可用 $O((1+\log X)^3)$ 次逐位修正使这个公式处处正确。于是[稀疏修改定理](RAY-LETTERS.md)适用于第一局的**所有正堆数**。若 $b=2^a3^s c$ 且 $\gcd(c,6)=1$，准确读取 $1\le n<X$ 的完整分值所需的最小状态数为

$$
\Theta_{b,G}\!\left(X^{\log(bc)/\log(b^2c)}\right).
$$

[first_values、first_all](IMark/Research/RaySideSharp.lean) 给出对应的整数幂表述。对第二局，本页没有把同阶上界推广到所有堆数。

## 复核命令

以下命令在仓库根目录的 PowerShell 7 中运行，版本说明见 [VERIFY.md](VERIFY.md)。定理主要位于 `IMark.Long.Rank.Phase14.Tail`、`IMark.Long.Rank.Phase14.Paid` 和 `IMark.Long.OffsetGrid.StateCost`。

```powershell
lake build IMark.Research.RaySideSharp IMark.Research.RayPaidTest
foreach ($part in 'SideFirst','SideCentre','SideLetters','SideFour','SideBalance','SideCount',
    'SideCriterion','SideSupport','SideSharp','PaidClause','PaidBook','PaidCells','PaidRows',
    'PaidBridge','PaidTest') {
  lake env leanchecker "IMark.Research.Ray$part"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
node .\scripts\replay-ray-fours.mjs
```
