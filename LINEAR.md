# 给定最大标记，怎样一次检查所有候选清单？

[首页](README.md) · [第一局分类](CATALOG14.md) · [第二局分类](CATALOG.md) · [复核](VERIFY.md)

两局都允许整除时除以 2 或 3。第一局减 1 或 4，第二局减 2 或 3。令 $Z(x)$ 表示从真实的零堆初值出发，堆数为 $x$ 时当前玩家必败。称五的倍数为中心。

**给定任意非负整数 $m$，有一个检查范围关于 $m$ 线性增长的有限判据，可以一次排除或确认最大标记不超过 $m$ 的所有候选清单。** 若确认存在，还能读出唯一的那一份。这里只比较游戏的胜负。逐点收敛当且仅当对每个 $m$ 的检查都排除这些候选。这个结论没有给所有 $m$ 一个共同上限，原论文中的统一收敛问题仍未判定。

## 先看可复核的数值结果

在仓库根目录的 PowerShell 7 中，用 Node.js 22 或更新版本运行下面两条命令，无需安装第三方包。

```powershell
node .\scripts\check-label-limit.mjs --self-test
node .\scripts\check-label-limit.mjs 100000
```

| 游戏 | 标记上限 | 足以排除所有这些候选的一个真实必败中心 |
| --- | ---: | ---: |
| 第一局 | 100,000 | 2,250,025 |
| 第二局 | 100,000 | 9,000,005 |

两个位置的真实胜负以及排除结论均由 [RaySampleExamples](IMark/Research/RaySampleExamples.lean) 独立核验。**若其中一局逐点收敛失败，该局的清单必含一个大于 100,000 的标记。** 标记是射线去掉因子 3 后的编号，清单有多少项是另一个量。

[脚本](scripts/check-label-limit.mjs) 的第二个参数可选 `14`、`23` 或 `both`。`matches: false` 表示排除了给定上限内的全部清单。`losingCentre` 是直接造成排除的必败中心。如果中心检查全部通过，程序会继续读出标记，给出超出上限的 `largerLabel` 或整份 `labels`。判据只需两组特定位置的真值，演示脚本为获得这些真值会按需计算此前的整个胜负前缀，使用每堆一位的存储。

## 极值界来自哪里

若某一局逐点收敛失败，该局有最后一个必败中心 $L$ 和唯一非空的有限射线清单。令 $r$ 为其最大标记。Lean 证明了下面两组约束。

| 游戏 | 从最大标记限制最后中心 | 从最后中心限制最大标记 |
| --- | --- | --- |
| 第一局 | $2L<45r$ | $r\le17(L+201)$ |
| 第二局 | $L<90r$ | $r\le210(L+201)$ |

右列应用两份分类定理，取 $B=L+201$。左列使用最后中心附近的真实递推。第一局的新常数还改进了[基于远距离传递的早期界](DRIFT14.md)。

### 第一局的一个永久标记

若最后一个必败中心 $L$ 存在，四份证书保证有一个 $x$ 满足

$$
x\bmod10=3,\qquad Z(x),\qquad 2L<3x+1,\qquad 45\nmid x+2.
$$

这里允许 $x$ 小于 $L$。令 $a=3x+1$。中心 $a$ 和 $a/2$ 都比 $L$ 大，所以都获胜。因为 $x$ 必败，$3x$ 获胜。要让 $a$ 获胜，只剩下 $3x-3$ 可以是必败后继。这样 $3x-2$ 获胜，$3x+2$ 必败，$3x+3$ 获胜，最终 $3x+4$ 必败。继续迭代可知，对所有 $j\ge0$ 都有 $Z(3^j(x+2)-2)$。

因为 $45\nmid x+2$，这条永久射线的标记 $s$ 满足 $x+2=5s$ 或 $x+2=15s$。所以 $2L<45s\le45r$。见 [RayMark14Data](IMark/Research/RayMark14Data.lean) 与 [RayMark14](IMark/Research/RayMark14.lean)。

证书把可能的最后中心写成 $d(k+64)+b$，其中 $k$ 是任意自然数。先核验 $140000$ 确为必败中心，这保证可使用这样的表示。45 个余数类覆盖模 2160 的全部五倍数。每个位置都写成 $ak+c$，每一条初始子句都由游戏规则、最后中心条件或反设给出。[解释器](IMark/Research/RayMark14Check.lean) 和通用检查器验证推导到矛盾的全部步骤。证明覆盖任意大的最后中心。

### 第二局的一对永久标记

[PulseAfterBound](IMark/Research/PulseAfterBound.lean) 证明，若 $L$ 存在，开区间 $(L,3L)$ 中有两个相距至多 160 的必败点 $x<y$，都模 10 余 9。它们的两条三倍射线都会永久传播。由于 $0<y-x\le160$，$x+1,y+1$ 不可能同时被 270 整除。对其中不被 270 整除的那一个，去掉因子 10 和全部因子 3 后得到的标记大于 $L/90$。

## 两组查询

设 $B=N+200$。下表中的减法按自然数截断，即 $N=0$ 时用 0 代替 $N-1$。

| 游戏 | $N$ | 检查所有五倍数 $x$ 的范围 | 读取标记的位置 |
| --- | --- | --- | --- |
| 第一局 | $\lfloor(45m+1)/2\rfloor$ | $N\le x\le\max(669,108(N-1)+525)$ | $5n-2$，其中 $6B\le n<18B$ 且 $n$ 为奇数 |
| 第二局 | $90m$ | $N\le x\le\max(953,24(N-1)+665)$ | $10n-1$，其中 $70B\le n<210B$ |

1. 若指定范围内有必败中心，极值界立即排除标记上限为 $m$ 的全部候选。否则[前驱定理](IMark/Research/PredecessorBounds.lean) 保证所有 $x\ge N$ 的中心都获胜。
2. 对读取位置中的每个必败点，取它对应的编号 $n$，除尽因子 3，所得标记组成清单。若有标记大于 $m$，排除这批候选。否则这就是所求清单。

**为什么一个三倍区间就够？** 对第一局，取 $H=6B$，事件是 $n$ 为奇数且 $Z(5n-2)$。对第二局，取 $H=70B$，事件是 $Z(10n-1)$。从 $H$ 起事件可以按 $n\mapsto3n$ 传播。从 $3H$ 起发生事件的编号一定能被 3 整除，且除以 3 后仍有事件。向上、向下反复运用这两个方向，每条永久射线恰好在 $[H,3H)$ 内留下一个代表。见 [RaySample](IMark/Research/RaySample.lean)。这也说明为什么该判据无需枚举标记的子集。

## Lean 和证书复核

主入口如下。

| 内容 | 定理 |
| --- | --- |
| 第一局极值与短测试 | [RayRead14](IMark/Research/RayRead14.lean) 的 `RayCode14.Read.extrema`、`read_all`、`single_test`、`pointwise_iff` |
| 第二局极值与整段公式核对 | [RayRead23](IMark/Research/RayRead23.lean) 的 `RayCode23.Read.extrema`、`single_test` |
| 第二局短测试 | [RaySample23](IMark/Research/RaySample23.lean) 的 `RayCode23.Short.read_all`、`single_test`、`pointwise_iff` |
| 两个数值例子 | [RaySampleExamples](IMark/Research/RaySampleExamples.lean) 的 `Sample.exclude14` 与 `Sample.exclude23` |

表中省略了公共命名空间 `IMark.Long.SparseWaves`。在仓库根目录使用项目指定的 Lean 工具链运行以下命令即可构建全部相关模块。

```powershell
lake build IMark.Research.RaySampleExamples
```

第一局的四份证明数据可用 CaDiCaL 3.0.1 重新生成和比对。以下命令默认只读，也可在脚本名后传入本地 CaDiCaL 可执行文件路径。Lean 复核已存证书无需安装求解器。

```powershell
node .\scripts\reproduce-ray-mark14.mjs
```
