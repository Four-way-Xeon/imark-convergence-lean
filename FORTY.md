# 第二局单条数列的无条件命中与周期判据

[首页](README.md) · [第二局的目录](CATALOG.md) · [偶标记](CENTRES.md) · [Lean 入口](IMark/Research/PulseFortyPeriod.lean)

总入口 `IMark.Research.PulseFortyPeriod`，传递包含 `PulseForty`、`PulseLeftMissCount` 和 `PulseLeftMiss`。只复核单条数列的必败命中可直接使用 `PulseForty`。命题证书用 Node.js 22 以上和 CaDiCaL 3.0.1 重建，默认只读比对，无需 npm 包。脚本支持 `--help`、`--stats` 或 `--stdout 1` 到 `--stdout 8`。

```powershell
lake build IMark.Research.PulseFortyPeriod
node .\scripts\reproduce-pulse-forty.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
```

以下仅讨论减 2、3 和除 2、3 的星号局。记 $Z(x)=[G(x)=0]$，即局面 $x$ 是先手必败局面。

## 每个六倍区间都有模 40 余 39 的必败局面

命名空间 `IMark.Long.Pulse.Forty`。

* `interval`。对每个正整数 $N$，都存在 $N\le m<6N$ 使 $Z(40m-1)$ 成立。这里不允许用 5 的倍数替代目标，命中必须在指定数列上。
* `later`、`next`。当 $m\ge20737$ 且 $Z(40m-1)$ 时，有 $m<n\le6m$ 使 $Z(40n-1)$。证明先以 $x=40m-1$ 为起点，对 $x\ge829440$ 证明存在同一余数类中的必败局面 $y$，其中 $x<y$ 且 $y+1\le6(x+1)$。所有起点归成 66 个模 1080、2160、4320 或 12960 的余数类。8 个文件共 43797 条中间结论，逐条由 Lean 内核验算。每个分支采用 $x=d(k+64)+r$ 表示无限多的起点，实际除法选项必须同时通过斜率和截距核验。开局的七个编号为 2、12、47、282、1692、10074、60444，均有稀疏窗口证书。
* `frequent`、`label`。因此 $\mathrm{Even.Frequent}(4)$ 成立。若实际游戏的零值尾部有[有限失败目录](CATALOG.md) $S$，则 $S$ 至少含有 4 的一个倍数。这加强了只知道目录必须有偶标签的限制。还没有证明对每个 $j$ 都有 $\mathrm{Even.Frequent}(2^j)$。

## 每个正步长都有正下密度的必胜样本

命名空间 `IMark.Long.Pulse.LeftMiss`。对任意正整数 $D$，记
$$
C_D=120932352D^2.
$$
本节都不要求周期、逐点收敛或统一收敛。

* `interval`、`count_lower`。任给 $x\ge41$，有 $x\le m\le C_Dx$ 满足 $G(Dm-1)\ne0$。在 $1\le m\le N$ 中，这类编号的个数至少为
$$
\max\left(0,\left\lfloor\frac{\lfloor N/C_D\rfloor+1}{6}\right\rfloor-6\right).
$$
特别地，$D=40$ 时必败、必胜两种样本都无限出现。这里的正下密度结论只针对必胜样本。
* `small`、`high`、`force`、`detect`。取 $6D<2^a\le12D$、$6D<3^b\le18D$。只需检查 $m=2^i3^jx$，其中 $0\le i\le a+8$、$0\le j\le b+7$，再加 $m=2y,3y$，其中 $y=6\cdot2^a3^bx-5$。若矩形里的样本都必败，仓库的左邻规则和权重递推给出 $36\cdot2^a3^bDx-5$ 的投影权重至少为 $\min(2^a,3^b)>6D$。若两个附加样本也必败，则 $6Dy$ 的投影权重至多为 1。向右每 5 格最多增加 1，两处相隔 $6D-1$ 个这样的步长，矛盾。
* 计数只用 $x=6r+41$ 作起点。对选出的 $m$ 除尽 2 和 3 的因子，普通候选恢复出 $x\equiv5\pmod6$，额外候选恢复出 $y\equiv1\pmod6$。两种情形都能唯一确定原来的 $r$，所以没有重计。

## 最终周期能推出什么

命名空间 `IMark.Long.Pulse.Forty.Period`。使用仓库的 `SamplePeriod.Tail 2 3 D (D-1) A p`，它表示从 $n=A$ 起，$Z(Dn+D-1)$ 以 $p$ 为周期。也就是从正编号 $m=A+1$ 起，样本 $Z(Dm-1)$ 以 $p$ 为周期。下列周期都要求 $p>0$。

* `multiples`。对于任意 $D>0$，每个 $m>A$ 且 $p\mid m$ 的样本 $Dm-1$ 都必胜。否则周期性会让所有更晚的周期倍数都必败，与上面的任意步长必胜样本定理矛盾。
* `strict`、`dichotomy`。当 $D>1$ 且投影权重有界时，同一个 $p$ 从首项就是周期，所有 $Dp$ 的正倍数前一格都必胜。此时正位置的零值序列具有 Toeplitz 性质，即每个正位置都能找到自己的正平移周期。完整游戏值有统一收敛上界 $2\cdot\mathrm{earlySpan}(Dp)+689$。若权重无界，则 $5\mid Dp$，且周期尾部只能是模 5 余 2、3 时必败的普通模式。
* `bounded`、`periodic`、`size`、`giant`。对于每个 $D>1$ 且 $D\mid40$，权重无界分支都与 $40m-1$ 的无条件命中相矛盾，因此尾周期已足以保证上述统一上界和从首项开始的周期。必有 $Dp\nmid 5\cdot2^{63}3^{93}$。按 $Dp$ 模 3 余 0、1、2，分别还必须严格大于 163587、107002、81797。
* `forty`。若 $Z(40m-1)$ 最终以 $p$ 为周期，则 $p\ge2045$ 且 $p\nmid 2^{60}3^{93}$。当 $3\mid p$ 时，$1920p+689$ 是完整游戏值的统一收敛上界。其他情况下可取 $3840p+689$。

没有断言实际样本最终周期化。没有统一界时，以上各个 $D>1$ 且 $D\mid40$ 的左邻样本都不可能最终周期化。
