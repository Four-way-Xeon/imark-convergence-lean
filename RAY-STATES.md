# 两个星号游戏需要多少个状态才能算准一段前缀？

[两局现状](STARS.md) · [投影权重](RAY-WEIGHT.md) · [二次界](RAY-QUADRATIC.md) · [主定理](IMark/Research/RayStateSharp.lean)

固定 [Table 1](https://arxiv.org/abs/2503.23196) 中的任一星号游戏。减数为 $\{1,4\}$ 或 $\{2,3\}$，精确除数为 $\{2,3\}$，记真实分值为 $G$。本页给出一个**无条件的权重上界**和一个**有条件的精确增长阶**。两者都没有判定这两个游戏的统一收敛性。

## 前缀长度和状态数

考虑一台从高位到低位读入标准 $b$ 进制正整数的[有限状态机](IMark/Research/ComplexityAutomatic.lean)，$b\ge2$。对每个截止值 $X\ge1$，允许单独选一台机器。研究以下两种要求各自需要的最小状态数 $M_b(X)$。

* **读序号**，输入 $m$，对 $1\le m<X$ 输出 $G(5m)$。
* **读堆数**，输入 $5m$，对 $1\le 5m<X$ 输出 $G(5m)$，不约束其余输入。

**若这个游戏逐点收敛失败**，即存在固定起点的合法猜测永远不能达成一致，写 $b=2^r3^s c$，其中 $\gcd(c,6)=1$。那么上述两种要求各自都满足

$$
M_b(X)=\Theta_{b,G}\left(X^{\alpha_b}\right),
\qquad \alpha_b=\frac{\log(bc)}{\log(b^2c)}.
$$

符号 $\Theta_{b,G}$ 表示上下界只差固定倍数，倍数可以依赖进制和游戏。即使只要求在真实分值为 1 或 2 时区分这两个分值，状态数也有同样的增长阶。直接判断胜负无法区分它们，所以不在这个结论的范围内。上界只保证 5 的倍数处的数值，不能据此推出完整分值序列的匹配上界。

| 进制 $b$ | 去掉所有因子 2、3 后的 $c$ | 指数 $\alpha_b$ |
|---|---|---|
| 2、3、6、12 | 1 | $1/2$ |
| 10 | 5 | $\log 50/\log 500$ |
| 5、7、11 | $b$ | $2/3$ |

[sharp、all_bases](IMark/Research/RayStateSharp.lean) 在 Lean 中使用纯整数表述。对所有 $k$ 和 $(b^2c)^k\le X\le(b^2c)^{k+1}$，存在一台不超过 $C(bc)^k$ 状态的精确机器，并且每台满足上述弱要求的 $N$ 状态机器都满足 $(bc)^k\le CN$。常数 $C$ 对所有 $X,k$ 和两种输入方式共同有效。`smooth` 与 `prime_to_six` 分别直接比较 $N^2$ 和 $X$、$N^3$ 和 $X^2$。

## 不假定逐点收敛失败，仍然有何约束？

写投影权重为 $W(x)$。若 $c\mid b$ 且 $\gcd(c,6)=1$，任选 $J$ 使 $b^J>10^7$。对一次前缀测试，假设机器在 $m<x$、$m\equiv x\pmod 5$、$G(m)\in\{1,2\}$ 三个条件同时成立时准确输出 $f(G(m))$，其中 $f(1)\ne f(2)$。则 [column_lt](IMark/Research/RayWeightPower.lean) 证明

$$
N\le (bc)^{2k}
\quad\Longrightarrow\quad
W(x)<400\,000\,000\,b^{2J}(b^2c)^{2k}.
$$

当整个进制 $b$ 与 6 互素，取 $c=b$ 得到 $W(x)=O_b(N^{3/2})$。 [column_cube、weight_cube](IMark/Research/RayWeightCoprime.lean) 的显式形式为

$$
W(x)^2 < \bigl(400\,000\,000\,(10^7 b)^2\bigr)^2\,(b^4N)^3.
$$

若**额外假设逐点收敛失败**，同一文件的 `frequent_cube` 还证明，在与 6 互素的固定进制下，任何 $N$ 状态预测机都在每个充分晚、长度 $O_b(N^{3/2})$ 的窗口内至少错 $N+1$ 次。出错的位置都是 5 的倍数，且真实分值为 1 或 2。窗口长度和“充分晚”的阈值对预测机和编码都一致。

## 下界从哪里来

[二次界](RAY-QUADRATIC.md)证明两段相距 $H$ 时，为了找到分值不同的一对位置，只需向前搜索与 $H$ 的最大 2 幂因子、最大 3 幂因子中**较小者**成正比的距离。这里仍要求两处都在足够大的高权重邻域中，且 $30\mid H$。

取长度 $B=b^{J+2k}$ 的对齐数字块，每隔 $30B$ 放一块。待比较的距离为 $H=30B\ell$，其中 $1\le\ell\le(bc)^{2k}$。由于 $c$ 与 6 互素，去掉 $c^{2k}$ 完全不改变这两个幂因子。剩余部分至多是 $30b^J b^{4k}$，因此较小幂因子至多为 $\lfloor b^J/500\rfloor b^{2k}$，足够在块内找到差异。于是 $N$ 个状态最多允许 $N$ 块完全准确。见 [count](IMark/Research/RayWeightBase.lean)。

若逐点收敛失败，5 的倍数上的权重有[线性下界](IMark/Research/RankWeightCost.lean)。[prefix_states](IMark/Research/RayWeightPower.lean) 因此能把上述权重界换成前缀状态下界。[divide](IMark/Research/RayStateLower.lean) 说明将序号预测机转成堆数预测机只需记住模 5 余数和商的状态，最多花 $5(N+1)$ 个状态。

## 上界为什么恰好匹配

1. **预测的基准序列。** 对正整数 $m$，令 $h(m)$ 为 $v_2(m)+v_3(m)$ 的奇偶性，其中 $v_p$ 记录能连续除以 $p$ 的次数。偶数对应分值 1，奇数对应 2。$h(5m)=h(m)$，两种输入可共用这个基准。
2. **只记一个余数和两个样本。** 给前缀 $n$ 接 $j$ 位数字，所得位置构成从 $B n$ 开始的整块，$B=b^j$。取刚超过 $B$ 的 2 幂 $P$ 和 3 幂 $Q$。记住 $Bn\bmod PQ$，就知道块中除 $P$ 或 $Q$ 的倍数以外的每个位置的奇偶性。这两类例外各至多一个，分别补存一位。由于 $Bn$ 天然含有因子 $(2^r3^s)^j$，只需记录 $n$ 模 $PQ/(2^r3^s)^j$。总共至多 $24(bc)^j$ 种编码。见 [codes](IMark/Research/RayStateCode.lean)。
3. **不用预知输入长度。** 更短的后缀可以在末尾补零。两个正整数同时乘上同一正数，奇偶性是否相等保持不变，见 [odd_cancel、pad](IMark/Research/RayStateParity.lean)。在截止值 $(b^2c)^k$ 前，先精确记住小于 $6(bc)^k$ 的前缀。对较大的前缀，按还能接多少位数字划分层次，并使用前一步的编码。所有层合计至多 $31(bc)^k$ 个状态。见 [forecast_machine](IMark/Research/RayStateForecast.lean)。[realize](IMark/Research/RayStateMachine.lean) 从所有后缀的输出等价类选取代表，证明存在确定性转移。
4. **逐个修正预测错误。** 若逐点收敛失败，[local_cost、error_cost](IMark/Research/GrowthCost.lean) 把前 $X$ 个中心的例外数限制为 $O((1+\log X)^3)$。[patch](IMark/Research/RayStateMachine.lean) 为每个例外额外保留它的所有数字前缀，[corrected_machine](IMark/Research/RayStateCorrection.lean) 因而可以精确修正。额外状态仅为 $O((1+\log X)^4)$。[upper](IMark/Research/RayStateUpper.lean) 用 $(k+1)^4\le256\cdot2^k$ 把这部分吸收到同阶上界中。

这些是存在性证明。构造用到经典选择，不提供适合大规模运行的最小自动机生成程序。

## 相关工作

[Shallit 1996](https://numdam.org/item/JTNB_1996__8_2_347_0/) 已研究用有限状态机精确算准前缀所需的最小状态数，英文称 *automaticity*。这里采用正整数标准表示，首位直接决定一个状态，零点和空前缀不计入输入要求。[Hu 2016](https://arxiv.org/abs/1605.09403) 已证明上述双素数奇偶序列具有二次片段复杂度，并且在任意进制下都不是自动序列。本页的问题是给定有限截止值后，状态成本怎样随进制和长度变化。这里不主张文献首创。

## 单独复核

定理命名空间为 `IMark.Long.OffsetGrid.WeightBase` 和 `IMark.Long.OffsetGrid.StateCost`。在仓库根目录用 PowerShell 7 运行，依赖见 [复核说明](VERIFY.md)。

```powershell
lake build IMark.Research.RayStateSharp
foreach ($part in 'WeightBase','WeightPower','WeightCoprime','StateParity','StateCode',
    'StateMachine','StateForecast','StateCorrection','StateUpper','StateLower','StateSharp') {
  lake env leanchecker "IMark.Research.Ray$part"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
```
