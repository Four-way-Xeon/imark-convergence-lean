# 恰好五张五周期阵列

[首页](README.md) · [反向极限阵列](INVERSE.md) · [第 5 格与零相位](QUIET-INVERSE.md) · [复核](VERIFY.md)

两组游戏的减法分别为 $(u,v)=(1,4)$ 和 $(2,3)$，除数都是 2、3。令 $X_{ij}(t)=1$ 表示第 $(i,j)$ 行从中心往左数第 $t$ 格必败。$i,j$ 是整数，$t\ge0$。这里研究满足[反向递推](INVERSE.md)的全部抽象阵列，暂不要求它们能由真实游戏开局逼近。

**若每行都以 5 为周期，两局各恰有五张阵列。** 任选五个余数中的一个 $r$，令

$$
R_{ij}=2^{(i-j)\bmod 4}r\bmod5.
$$

整张阵列由一个公式确定。

$$
X_{ij}(t)=1\quad\Longleftrightarrow\quad
(t-R_{ij})\bmod 5\in\{u,v\}.
$$

这里的余数统一取非负代表。每张阵列都满足递推，五张互不相同。每行固定除法输入后都恰有两条完整预测轨迹。因此其中任意一张若能由原游戏逼近，就可排除统一上界。**尚未证明任意一张能被原游戏逼近。**

## 只检查每行一个偏移

对 $r=1,2,3,4$ 有更强的结论。**无需假设周期，只要求每行的第 $R_{ij}$ 格获胜，整个公式就成立。** 当 $i-j$ 分别模 4 余 0、1、2、3 时，各行应查的偏移如下。

| $r$ | 余 0 | 余 1 | 余 2 | 余 3 |
|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 4 | 3 |
| 2 | 2 | 4 | 3 | 1 |
| 3 | 3 | 1 | 2 | 4 |
| 4 | 4 | 3 | 1 | 2 |

这张表不能直接扩展到 $r=0$。第二局即使所有中心都获胜，在第 1、2、3 格仍容许[不相邻的二次幂层标记](QUIET-INVERSE.md)。只有要求全行五周期，才会消除这些偏差。

### 从一个位置到无限多格

1. **排除同一列的全部必败点。** 若 $t\bmod5=R_{ij}$，则可整除时 $t/2$、$t/3$ 分别落在相应父行的指定余数，因为 $R_{i-1,j}=3R_{ij}\bmod5$、$R_{i,j-1}=2R_{ij}\bmod5$。若当前格获胜且两个商都不提供必败点，就有一个减法后继必败，因而 $t+5$ 获胜。对偏移做同时归纳即可。
2. **确定前十格。** 反设第 0 到第 9 格有一格不符合公式。每个位置若必败，则全部后继获胜。若获胜，则至少一个后继必败。加上上一步排除的列，八组有限归结证书分别推出矛盾。证书只使用有限个偏移，行的原点 $(i,j)$ 任意。
3. **排除首个偏差。** 要证明第 $t\ge10$ 格，只需检查从 $t-v$ 到 $t+9$ 的除法输入。商偏移至多 $\lfloor(t+9)/2\rfloor<t$。给本行偏移加上 $\delta=6(5-R_{ij})$，不改变是否能整除 2 或 3，而两个商的位置模 5 恰好与父行各自的平移相符。于是可直接使用[第 5 格分类中的两个短窗口引理](IMark/Research/InverseQuietClass.lean)。强归纳给出任意偏移的结论。
4. **固定输入后的轨迹。** 对非零相位，把标准阵列的两条轨迹都从偏移 $\delta$ 起读。反过来，任何平移后的轨迹都能按递推补齐此前的 $\delta$ 格，成为标准输入的完整轨迹。因此只有两种选择，而两者在偏移 $R_{ij}$ 上确实不同。

## 为什么没有第六张五周期阵列

任取 $t\ge0$。位置 $6t+25$ 和 $t$ 模 5 相同，并且既不能除以 2，也不能除以 3。因此一条五周期行对每个余数都必须满足纯减法方程

$$
x(t)=\neg\bigl(x(t+u)\lor x(t+v)\bigr).
$$

枚举五个布尔位，恰好只剩上面公式的五种旋转。相邻行的旋转也不能独立挑选。若父行第 $k$ 格必败，则子行第 $2k$ 格或第 $3k$ 格必须获胜，具体倍数取决于该父行对应的除法。只检查 $k=0,\ldots,4$ 就能锁定父行余数。沿两条指数轴传播，得到上面的 $R_{ij}$。

## 对真实游戏的含义

固定一个非零 $r$。设有一张真实可实现的反向阵列，对每一行都能找到各自的阈值，过了它，偏移模 5 余 $R_{ij}$ 的位置全部获胜。则上述相位的**完整五周期阵列也真实可实现**，因此该局无统一上界。证明使用[逐行平移](IMark/Research/InverseQuietShift.lean)提取极限。平移量都是 5 的倍数，所以不改变指定的余数。$r=0$ 的对应结论见 [eventually](IMark/Research/InverseQuietShift.lean)。

换句话说，若某局存在有限统一界，则对它的每一张真实可实现阵列和每一个 $r=0,\ldots,4$，至少有一行在对应余数上出现无穷多个必败点。不同 $r$ 可以对应不同行。

## Lean 文件与复核

命名空间为 `IMark.Long.Inverse.Quiet.Palette`。

| 文件 | 内容 |
|---|---|
| [InversePaletteCheck](IMark/Research/InversePaletteCheck.lean) | `avoid`、`phase_at` 与有限检查器的正确性 |
| [InversePaletteData](IMark/Research/InversePaletteData.lean) | 两局共八份证书，594 步 |
| [InversePaletteClass](IMark/Research/InversePaletteClass.lean) | `inputs`、`classify`、`complete` |
| [InversePaletteRows](IMark/Research/InversePaletteRows.lean) | `determine`、`exact`、`twin` |
| [InversePaletteCycle](IMark/Research/InversePaletteCycle.lean) | `exactly_five`、`identify`、`twin_periodic`、`translated`、`exclude` |

在仓库根目录的 PowerShell 7 中，使用项目指定的 Lean 工具链执行以下命令。

```powershell
lake build IMark.Research.InversePaletteCycle
foreach ($suffix in @('Check','Data','Class','Rows','Cycle')) {
  lake env leanchecker "IMark.Research.InversePalette$suffix" --verbose
  if ($LASTEXITCODE -ne 0) { throw "复核失败 $suffix" }
}
```

另可用 Node.js 和 CaDiCaL 3.0.1 重建证书。默认只比较，不写文件。传 `--stats` 显示每份证书的大小。前述 Lean 检查不需要外部求解器。

```powershell
node .\scripts\reproduce-inverse-palette.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
```
