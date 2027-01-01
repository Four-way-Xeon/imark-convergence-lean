# 从共同获胜次数精确读回两局的例外

[首页](README.md) · [共同胜负计数](THIN.md) · [第一局分类](CATALOG14.md) · [第二局分类](CATALOG.md) · [复核](VERIFY.md)

用 $Z_{14}(x),Z_{23}(x)$ 分别表示减 1 或 4、减 2 或 3 的真实游戏在 $x$ 处必败。两局都允许整除时除以 2、3。令 $W(x)$ 表示两局都获胜，$W(A,N)$ 表示半开区间 $[A,A+N)$ 中两局都获胜的位置数。

**两局都逐点失败，当且仅当存在一个整数 $q$，使每个充分大的 $n$ 都有**

$$
W(120n-6,240n)=48n+q.
$$

若存在，$q$ 唯一，且 $q=1963330$ 或 $q\ge1963333$。这里排除了 1963331 和 1963332，没有断言下端点一定能实现。逐点失败表示有某个起点不能最终纠错。本文没有证明两局是否都逐点失败，也没有判定统一收敛性。

## 怎样读回两类标记

在两局都逐点失败的假设下，对所有充分大的 $i$ 有

$$
Z_{14}(5i-2)\iff W(10i-4),\qquad
Z_{23}(10i-1)\iff W(20i+3).
$$

[CommonRayRecover](IMark/Research/CommonRayRecover.lean) 的 `Rules.read14` 与 `Rules.read23` 分别给出这两条关系。第一式使用第一局的翻倍位置，第二局在对应奇数编号处不能有右侧例外。第二式取第二局编号为 $4i$ 的块，奇数半商分支消失，除三分支由三倍继承规则吸收。

同一模块还证明，两局的额外必败点都落在另一局的普通必败点上。“普通”对第一局指模 5 余 1、4，对第二局指余 2、3。处理第一局的额外必败点时要连续使用两次三分继承，得到模 9 的限制，才能排除第二局八倍相互作用造成的潜在冲突。

## 系数的组成

在两局各自的例外规律成立后，把标记编号限制到一个足够晚的区间 $[b,3b)$。以下是四种稳定的计数，可为不同计数选择不同的起点。

| 记号 | 在对应区间中计数的编号 $i$ |
| --- | --- |
| $r$ | 第一局标记 $Z_{14}(5i-2)$ |
| $e$ | 第二局标记 $E(i)=Z_{23}(10i-1)$ |
| $t$ | 第二局四倍链末端，即 $E(i)$ 成立且 $E(4i)$ 不成立 |
| $p$ | 第二局八倍配对，即 $E(i)$ 成立，$8\mid i$，且 $E(i/8)$ 成立 |

[CommonRayOverlap](IMark/Research/CommonRayOverlap.lean) 与 [CommonRayExact](IMark/Research/CommonRayExact.lean) 证明

$$
q=3r+4e+t+6p.
$$

在 $[120n-6,360n-6)$ 内，第一局必败数为 $96n-2r$，第二局为 $96n-(2e+t+4p)$。共同必败数为 $r+2(e+p)$。用容斥原理计算共同获胜数，就得到开头的公式。对任意 $k\ge0$，还可以合并连续 $k$ 个三倍区间，得到

$$
W(120n-6,120(3^k-1)n)=24(3^k-1)n+kq.
$$

[CommonRayCharges](IMark/Research/CommonRayCharges.lean) 复用已认证的[两组 100 个分离样本](HUNDRED.md)。一般地，每局有 $k$ 个满足分离条件的样本时，$r\ge k$ 且 $e+t\ge2k$。第二个不等式的关键是，每个样本识别出的事件要么就是四倍链末端，可以同时记入 $e,t$，要么还有不同的四倍后继，可在 $e$ 中记两次。不同样本使用的代表互不重叠。结合 $t\le e$ 得 $q\ge8k$，且 $q$ 若超过 $8k$，至少再增加 3。

**把两局的样本分开计费，可以大幅提高共同下界。** 第一局已有 $r\ge100$，第二局的[不合并路径](BRANCHES.md)直接给出 $e\ge t\ge392606$。将各项代回上式，得到

$$
q\ge3\cdot100+5\cdot392606=1963330.
$$

若超过这个下限，至少一个额外的第一局标记使系数增加 3，或第二局的 $e$ 至少增加 1 使系数增加 4，或八倍配对使系数增加 6。单独把 $t$ 增加 1 而保持 $e$ 在最低值是不可能的。这就是排除接下来两个整数的原因。[合并定理](IMark/Research/CommonRayBranch.lean)的 `Exact.charged` 证明了这一点。

## 任意前缀与无条件界

[CommonRayPrefix](IMark/Research/CommonRayPrefix.lean) 证明，对同一个 $q$，开头的精确公式等价于

$$
5W(0,N)-N=5q\lfloor\log_3N\rfloor+O(1),\qquad N\ge1.
$$

这里的误差统一有界。无论两局逐点收敛与否，所有 $3^j\le N$ 都满足[显式不等式](IMark/Research/CommonRayBranch.lean)

$$
N+9816650j\ \le\ 5W(0,N)+333621245973982558.
$$

证明先用下节的单窗口判据。取 $p=1963330$ 和 $K=1731(10p+1)+2$。对每个 $n\ge3^K$，从 $120n-6$ 到 $120\cdot3^{10}n-6$ 的半开区间中，共同获胜数都至少是区间长度的五分之一加 $10p$。原因是窗口要么超过这个数，要么给出一个真实的系数 $q\ge p$。这个论证不需要事先选择收敛分支。

令 $n=3^K$，每次把 $n$ 乘 $3^{10}$ 拼接下一段。只计能完整放进前缀的段，两头剩下的区间各用 $L-4\le5W(A,L)$。若 $j\ge K+5$，至少能拼 $\lfloor(j-K-5)/10\rfloor$ 段。其余情况直接用粗界。加法常数是 $5p(K+14)+8$，很大，未作最优化。`inside_floor` 对任意包含这些完整段的区间也有效。

## 一次有限计数检验所有小系数

给定上限 $P\ge0$，任选整数 $n\ge3^{1731(10P+1)+2}$，令 $L=59048\cdot120n$。记

$$
Y=W(120n-6,L).
$$

对每个 $q\le P$，$Y=L/5+10q$ 当且仅当 $q$ 是精确公式的系数。若 $Y>L/5+10P$，就排除了这整个范围，反之亦然。见 [CommonRayWindow](IMark/Research/CommonRayWindow.lean) 的 `read_iff` 和 `above_iff`。

证明分两种情况。如果任一局在指定阈值之后还有必败中心，[单局的五份亏损定理](IMark/Research/RayChargeFive.lean) 在窗口内给出足够多的亏损。每个五格窗口的共同获胜次数减 1 都不小于任一局在该窗口的必败点亏损。累加后保留四格边界误差，用 $10P+1$ 份样本即足够。如果两局都没有那样的中心，则可以直接应用已证明的精确计数。

这个单窗口方法严格有限，但数字很大，主要给出理论判定范围。检验一个固定上限仍然不能排除更大的系数。

## 本机复核

在仓库根目录用 PowerShell 7，按 [复核说明](VERIFY.md) 配置好 Lean 工具链后执行以下命令。主要命名空间为 `IMark.Long.CommonRay`。

```powershell
lake build IMark.Research.CommonRayBranch IMark.Research.CommonRayPrefix IMark.Research.CommonRayWindow IMark.Research.CommonThinSample
lake env leanchecker IMark.Research.CommonThinCount IMark.Research.CommonThinMinimum IMark.Research.CommonThinShell IMark.Research.CommonThinSquare IMark.Research.CommonThinSample IMark.Research.CommonRayRecover IMark.Research.CommonRayOverlap IMark.Research.CommonRayExact IMark.Research.CommonRayCharges IMark.Research.CommonRayPrefix IMark.Research.CommonRayWindow IMark.Research.CommonRayBranch --verbose
```
