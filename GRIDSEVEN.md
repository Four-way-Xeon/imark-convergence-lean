# 同一偏移、同一方格与两局共同的错误

[首页](README.md) · [投影权重](RAY-WEIGHT.md) · [共同胜负位](CROSS.md) · [第一局第 7 列](PLUSSEVEN.md) · [复核](VERIFY.md)

两局都允许精确除以 2 或 3。第一局减 1 或 4，第二局减 2 或 3。记 $Z_{14}(n),Z_{23}(n)$ 为各局真实分值是零，即当前玩家必败。预测在起点 $a$ 连续填写几个合法初值，减法读取自己的预测，除法读取真实分值。

**一个实际例子。** 在 $a=28\,587\,750$，第一局猜 $0,0,0,1$，第二局猜 $0,0,0$。在以下 896 个位置，两局同时误报必败，真实结果都是获胜。

$$
y=a+2+5j,\qquad 0\le j\le895.
$$

从 $28\,587\,752$ 开始，最后一个是 $28\,592\,227$。再前进 5 格，第二局能二分到真实必败点 $14\,296\,116$，故从这个起点出发的任何预测在下一格都必须报获胜。见 [SevenGridWitness](IMark/Research/SevenGridWitness.lean) 的 `exact_sample` 与 `correct_at_boundary`。这里的精确长度只对上述起点、起始偏移和每 5 格都误报必败的要求成立。

下文的无限判据不依赖这个例子。**两局是否有统一收敛上界，仍未判定。**

## 只看方格顶点右边第 7 格

以任意正整数 $x$ 为基准，边长 $s$ 的方格由以下位置组成。

$$
y=2^i3^jx,\qquad 0\le i,j<s.
$$

对每局分别考虑下面的要求。

| 游戏 | 每个顶点 $y$ 都检查 |
| --- | --- |
| 第一局 | $y+7$ 获胜 |
| 第二局 | $y+7$ 必败 |

[SevenGridRead](IMark/Research/SevenGridRead.lean) 的 `unbounded_iff` 证明，一局的投影权重无界，当且仅当那一行存在任意大的合格方格。`phase_iff` 允许选定任意模 5 余数，左边只看该余数上的权重，右边只要求基准 $x$ 属于这个余数。任何一局的权重无界都能排除该局的统一上界。这里没有使用这一蕴含的逆命题。

## 让两局使用同一张方格

令 $w_{14},w_{23}$ 表示两局的投影权重。任取一组允许的模 5 余数 $S$，也可以允许全部余数。以下条件相互等价。

1. 对任意 $K$，存在同一个 $n$，使 $n\bmod5\in S$，且 $w_{14}(n)>K$ 与 $w_{23}(n)>K$ 同时成立。
2. 对任意边长，存在同一个基准 $x>0$，使 $x\bmod5\in S$，且上表两行在方格中全部成立。
3. 仍要求任意边长和共同基准 $x\ge4$，但只读一位 $W(m)$，它表示 $m$ 在两局中都获胜。要求每个顶点 $y$ 都满足 $W(y)$。
4. 在第 3 项中，把每个顶点的要求换为 $W(y-1),W(y-2),W(y-3)$ 全假。
5. 在第 4 项中再增加一个要求，$W(y-4)$ 也为假。

[SevenGridJoint](IMark/Research/SevenGridJoint.lean) 证明前两项的等价关系，[SevenGridLeft](IMark/Research/SevenGridLeft.lean) 证明其余关系。第 1 项保留了同一位置这个要求。即使分别证明了两局的权重无界，仍需单独论证这个同步性。

从第 1 项还可以同时恢复任意长的标准五周期片段。给定长度、方格边长和起点下界，能找到同一个满足余数条件的足够大基准。对每个顶点 $y$ 及指定片段内的每个非负偏移 $t$，$Z_{14}(y+t)$ 恰在 $t$ 除以 5 余 1 或 4 时成立，$Z_{23}(y+t)$ 恰在余 2 或 3 时成立。见 `JointWeight.words`。

## 一张有限方格能保证多少个错误

设 $R=2^{k+1}-2$。只要有下表中任意一种方格，便能找到共同终点 $n$，使两局在该点的权重都至少是 $R+1$。对后面三行的共同错误构造取 $x\ge10$，第一行只要求 $x>0$。

| 每个顶点的条件 | 边长 | $n$ |
| --- | ---: | ---: |
| $y+7$ 第一局胜、第二局败 | $k+5$ | $36\cdot6^kx$ |
| $W(y)$ 为真 | $k+1$ | $6^kx$ |
| 前三格 $W$ 全假 | $k+2$ | $6^kx$ |
| 前四格 $W$ 全假 | $k+1$ | $6^kx$ |

从 $a=n-5R-2$ 起分别猜 $0,0,0,1$ 和 $0,0,0$，两局都在 $a+2+5j$ 同时误报必败，其中 $0\le j\le R$。因此任一局若有统一上界 $c$，就必须满足 $c\ge5R+3$。见 [SevenGridErrors](IMark/Research/SevenGridErrors.lean) 的 `shared_of_corridors`、`simultaneous`、`Shared.lower` 和 [SevenGridLeft](IMark/Research/SevenGridLeft.lean) 的 `mistakes`。

证明使用 [Grid.corridor](IMark/Research/Grid.lean)。相应终点沿步长 5 向前的这段位置在真实游戏中全获胜，并且除首个位置以外，均不能通过除法走到真实零值。任何已预测为零的点会挡住两个中间位置。下一处相距 5 的位置只剩除法可能阻止它报零，所以错误一直延续。第一局的第四个初值 1 正好挡住第一次传播中的一步。

## 两种局部机制

**正偏移。** [PlusSeven14Grid](IMark/Research/PlusSeven14Grid.lean) 证明，任何正整数 $t$ 满足

$$
Z_{14}(18t)\quad\Longrightarrow\quad
\bigvee_{d\in\{2,3,4,6,12\}} Z_{14}(6dt+7).
$$

若五项都不成立，先由 $18t$ 必败得 $18t+5$ 必败。再从偏移 7 处反推，$18t+3,36t+3,72t+3$ 依次必败。这三处的三分之一都获胜。利用 $12t+7,24t+7$ 也获胜的假设，能反推 $12t$ 和 $24t$ 同时必败，与二分冲突。第二局中若 6 的倍数 $y$ 必败，$y+5$ 也必败，故 $y+7$ 获胜。把 $36x$ 作为新基准，就能将这两条规则放入同一方格。

[SevenGridPattern](IMark/Research/SevenGridPattern.lean) 的 `exact_pattern` 证明，五项中任意非空子集都能恰好成为全部必败项。按 $d=2,3,4,6,12$ 顺序把必败记为 1，所得五位二进制数为 $j$。从 $j=1$ 到 $31$，可依次取以下 $t$。

```text
2710, 21, 174, 385, 3169, 365, 41, 6, 46, 465, 434, 22, 34, 57, 70,
1725, 64, 38, 26, 330, 1805, 33098, 285, 134, 15, 90, 326, 170, 189, 65, 135
```

**负偏移。** 连续三个 $W$ 为假时，中间位置必在第二局必败。否则中间在第一局必败，两侧只能在第二局必败，但两侧相差 2。连续四个 $W$ 为假时，从左到右只有一种可能，即第一局败、第二局败、第二局败、第一局败，每处另一局都胜。两边相邻的位置只要存在，就都满足 $W$。所以每五个连续位置必有一个共同获胜点。

如果只查前三格，就在两倍顶点 $2y$ 也查前三格。由中间位置的规律，第二局在 $2y-2$ 必败，故在 $y-1$ 获胜。因 $W(y-1)$ 为假，第一局在 $y-1$ 必败，从而在 $y$ 获胜。第二局则因 $y-2$ 必败而在 $y$ 获胜。这解释了三格版多用一层的原因。

## 每条等差数列上的必要频率

[SevenGridCount](IMark/Research/SevenGridCount.lean) 的 `density` 适用于任意正步长 $D$。若对应游戏有统一收敛上界 $c$，令 $v$ 为较大减法步长，$L=\max(15,\lfloor(c-v)/5\rfloor+2)$。在 $1\le m\le N$ 中，第一局 $Dm+7$ 必败的次数至少为 $\lfloor N/(432L^2)\rfloor$。第二局 $Dm+7$ 获胜的次数至少为 $\lfloor N/(36L^2)\rfloor$。两条结论各自使用对应游戏的 $c$，下界均不依赖 $D$。

## 本机复核

在仓库根目录用 PowerShell 7，按 [复核说明](VERIFY.md) 配置好 Lean 工具链后执行以下命令。主要命名空间为 `IMark.Long.SevenGrid`。

```powershell
lake build IMark.Research.SevenGridWitness IMark.Research.SevenGridCount IMark.Research.SevenGridPattern IMark.Research.SevenGridLeft
lake env leanchecker IMark.Research.PlusSeven14Grid IMark.Research.SevenGridRead IMark.Research.SevenGridJoint IMark.Research.SevenGridErrors IMark.Research.SevenGridWitness IMark.Research.SevenGridCount IMark.Research.SevenGridPattern IMark.Research.SevenGridLeft --verbose
```
