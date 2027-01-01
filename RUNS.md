# 不同采样列上的输赢变化

[首页](README.md) · [采样判据](PULSES.md) · [定间距差异](IMark/Research/PulseDifference.lean) · [连续段](IMark/Research/PulseRuns.lean)

运行以下命令可分别检查定理和重建命题证书。脚本依赖 Node.js 22 以上和 CaDiCaL 3.0.1，默认逐字比对、只读不写，支持 `--help`、`--stats`、`--stdout`。

```powershell
lake build IMark.Research.PulseDifference IMark.Research.PulseRuns
node .\scripts\reproduce-pulse-difference.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
node .\scripts\reproduce-pulse-runs.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
```

## 任意取样步长上的固定距离输赢差异

`IMark.Research.PulseDifference` 导入 `PulseDifferenceCheck` 和 `PulseDifferenceProof`，命名空间 `IMark.Long.Pulse.Difference`。

记 $Z(t)=[G(t)=0]$。两局的减法分别为 $\{u,5-u\}$，$u=1,2$。第一局定义 $X(x)=Z(6x-13)$，第二局 $X(x)=\neg Z(6x-7)$。用 $R(n)=X(5n)$ 记关键样本，样本从第 1 项开始。

| 游戏 | 候选倍数清单 | 最大倍数 $M$ | 中间结论数 |
|---|---|---:|---:|
| 减 1、4 | 2、3、4、6、8、9、12、18、36 | 36 | 194 |
| 减 2、3 | 9、12、18、24、36、54、72 | 72 | 134 |

* `detect`、`cover`。任取正整数 $x$，清单里至少有一个 $a$ 使 $ax\ge 4$ 且 $X(ax)\ne X(ax-u)$。也就是说，局面 $6ax-19$ 与第一局的 $6ax-13$、第二局的 $6ax-7$ 输赢相反。
* `count_lower`、`samples`。任取正整数 $D$，在 $1\le n\le N$ 中满足 $Dn\ge4$ 且 $X(Dn)\ne X(Dn-u)$ 的项数至少为
$$
\left\lfloor\frac{\lfloor N/M\rfloor+1}{3}\right\rfloor.
$$
将条件换成 $R(Dn)\ne X(5Dn-u)$，同一计数下界仍成立。两局相应的下密度至少分别是 $1/108$ 和 $1/216$，与步长无关。

计数下界的分母来自只使用和 6 互素的正整数作起点。选出的倍数都只含 2 和 3 两种质因数，因此除掉这些因子就能从选中的位置恢复起点。该结果包含 5 的倍数步长，仍未指定发生变化时哪一边是真，所以不能仅凭它推出 $R$ 本身无限次为真。

## 在模 6 余 5 的堆上，连续同输赢能有多长

`IMark.Research.PulseRuns` 导入 `PulseRunsCheck`、`PulseRunsProof` 和 `PulseRunsExamples`，命名空间 `IMark.Long.Pulse.Sixth`。

从 $n=0$ 开始编号，令 $W(n)=Z(6n+5)$。每个取样局面都没有除法走法。下表中的实例由 Lean 稀疏窗口证书重算，列出的样本起点不一定是最早的实现位置。

| 游戏 | 连续样本的输赢 | 最大长度 | 已证实例的起始编号 $n$ |
|---|---|---:|---:|
| 减 1、4 | 必败 | 2 | 15079 |
| 减 1、4 | 必胜 | 9 | 2105085 |
| 减 2、3 | 必胜 | 6 | 81383 |
| 减 2、3 | 必败 | 6 或 7 | 29777，达到长度 6 |

* `attained14`、`attained23_wins`、`attained23_losses`。前三行给出了全部可能的连续长度。最后一行长度不超过 7，且能否达到 7 等价于某个 $432t+340$ 是六个连续必败样本的起点。
* `six23`、`seven23_iff`、`seven23_residue`。第二局若从 $n$ 开始的六个样本都必败，则 $n\bmod3=2$，或者 $n\bmod432=340$ 且第七个样本也必败。反过来，如果连续七个样本必败，后六个样本的起点属于上面两种余数之一，所以第一个起点只能是模 432 余 340 的例外。长度 7 能否实现仍未确定。

22 个分支分别使用局部归结证书，小商的情况用开局的前 2304 位另行验证。对第二局连续六个必败样本，先排除模 3 余 2 以外的若干余数，然后在模 12、36、72、216、432 下依次把剩余起点限制为余 4、16、52、124、340。最后一份证书证明在该余数下六连败会自动延伸。

上述最长连续长度和密度都不需要周期假设，也没有据此判定任一星号游戏是否存在统一收敛上界。
