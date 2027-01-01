# 只数两局同时获胜的位置

[首页](README.md) · [共同胜负位](CROSS.md) · [方格与同步错判](GRIDSEVEN.md) · [单局平方下界](CASCADE.md) · [复核](VERIFY.md)

第一局可减 1 或 4，第二局可减 2 或 3。两局都允许精确除以 2 或 3。若两局在堆数 $x$ 时都能获胜，记 $W(x)=1$，其他情况都记为 0。用 $W(A,N)$ 表示半开区间 $[A,A+N)$ 中 1 的个数。

**一个简单计数可以区分“两局都逐点失败”和“至少一局逐点收敛”。** 另一个区间计数能直接保证两局出现一串同步错误。下面的无限条件尚未证实，两局的统一收敛性仍未判定。逐点收敛允许纠错期限随起点而变。

## 先看一个精确样本

$$
W(64002,164)=32,\qquad W(A,164)\ge32\quad\text{对所有 }A\ge0.
$$

[CommonThinSample](IMark/Research/CommonThinSample.lean) 从真实开局核验了第一式，第二式由一般下界推出。仅凭这个计数，就能保证在 $[64002,64166)$ 里有同一个起点 $a$，第一局从 $a$ 起猜 $0,0,0,1$，第二局只猜前三个 0。两局在 $a+2+5j$ 都误报必败，其中 $0\le j\le23$，这 24 个位置都在上述区间内。

## 一次区间计数能推出多长的错误串

令 $T=\max(0,N-4)$。每五个连续位置必有一个共同获胜点，所以总有 $T\le5W(A,N)$。对任意整数 $R\ge0$，若

$$
5W(A,N)<T+\left\lfloor\frac{T}{5R+45}\right\rfloor,
$$

则区间内存在同一个起点 $a$，按上述初值猜测后，**两个游戏都在 $a+2+5j$ 同时报错**，其中 $0\le j\le R$，且 $a+2+5R<A+N$。这也意味着任一局的统一上界都至少是 $5R+3$。

反过来说，只要任一局有统一上界 $c$，就有

$$
5W(A,N)\ge T+
\left\lfloor\frac{T}{5\lfloor(c+2)/5\rfloor+45}\right\rfloor
$$

对所有 $A,N$ 成立。见 [CommonThinCount](IMark/Research/CommonThinCount.lean) 中的 `mistakes`、`necessary`。

### 为什么只需总数

把每个完整五格窗口的共同获胜数相加。窗口共有 $T$ 个，每个至少贡献 1，每个共同获胜位置最多被数 5 次。因此超过最低值的窗口数不多于 $5W(A,N)-T$。上面的严格不等式保证有 $5R+45$ 个连续窗口，每个恰好只出现一个共同获胜点。

从第一窗中的共同获胜点出发，随后相距 5 的共同获胜点连续出现 $R+9$ 次。每个间隔中间的四格都没有共同获胜点，因而两局的胜负被[唯一确定](IMark/Research/SevenGridLeft.lean)。[CommonThinBand](IMark/Research/CommonThinBand.lean) 在这段图案的内部应用 [Pattern.no_gate](IMark/Research/Tracks.lean)，排除能通过除法走向零值的干扰，再由 [shared_of_corridors](IMark/Research/SevenGridErrors.lean) 传递错误。最后一个共同获胜点可能恰在右端点 $A+N$，构造给错误串预留的边距保证所有承诺的错误位置都严格在区间内。

## 长区间的最低密度

下列两件事等价。

1. 对每个正整数 $k$，都存在任意长的区间 $[A,A+N)$ 满足 $5W(A,N)\le N+\lfloor N/k\rfloor$。结合无条件下界，这表示共同获胜点的下 Banach 密度为五分之一，即在任意长的区间里，能把共同获胜比例压到任意接近五分之一。
2. 共同获胜点中存在任意长的一串连续间隔，每个间隔恰好都是 5。

满足任一条件，就能在任意晚的同一起点制造任意长的同步错判，因而两局都没有统一上界。若两局投影权重能在同一个位置同时任意大，上述两个条件也都成立。见 [CommonThinMinimum](IMark/Research/CommonThinMinimum.lean) 的 `minimum_iff`、`Minimum.late`、`Minimum.no_bound` 与 `of_joint`。

## 用前缀或比例区间区分逐点收敛

下面是另一组判据，量词和区间位置都很重要。

**两局都逐点失败**，当且仅当存在整数 $C$，对每个 $n\ge0$ 都有

$$
5W(n,2n)\le2n+C.
$$

这里的区间为 $[n,3n)$。此时对所有 $N\le3^j$ 都有 $5W(0,N)\le N+Cj+4$，并且前一节的最低密度条件成立。见 [CommonThinShell](IMark/Research/CommonThinShell.lean) 的 `failure_iff`、`Shells.all_prefixes` 与 `Shells.minimum`。

**至少一局逐点收敛**，当且仅当对每个 $k\ge1$，取 $N=3^{82k}$ 时都有

$$
5W(0,N)\ge N+k^2.
$$

正向对所有 $N\ge3^{82k}$ 成立。若已知是第一局逐点收敛，门槛可降到 $3^{58k}$。不作任何收敛假设时，对每个 $N\ge3^j$ 仍有

$$
5W(0,N)+102914\ge N+100j.
$$

因此前缀超额 $5W(0,N)-N$ 在两局都逐点失败时是对数级，至少一局逐点收敛时至少是对数平方级。见 [CommonThinSquare](IMark/Research/CommonThinSquare.lean) 的 `square`、`either_iff` 和 `usual`。

### 推导思路

每格若没有共同获胜，就至少有一局必败。故任一局在某个前缀内的必败点数偏少，都可能给共同获胜数量提供下界。两局在前 16 格中各恰有 5 个必败点，抵消了 [Density.count_le](IMark/Research/Density.lean) 的端点误差。于是每局在长度 $N\ge16$ 的前缀中，必败点数都不超过 $2N/5$。再套用另一局的[平方下界](IMark/Research/RayScaleSquare.lean)，便得到共同获胜数的平方下界。

相反，若两局都逐点失败，已有的[相位定理](IMark/Research/PhaseDensity.lean) 限制了每段 $[n,3n)$ 中偏离标准五周期的次数，故共同获胜数也至多比五分之一多一个常数。逆向用每格的覆盖关系和单局上界，分别得到两局在这些区间中都接近最大必败点数，便可调用[逐点失败判据](IMark/Research/OutcomeDichotomy.lean)。沿 $1,3,9,\ldots$ 累加各段的上界，即得到前缀对数级上界。

## 本机复核

在仓库根目录用 PowerShell 7，按 [复核说明](VERIFY.md) 配置好 Lean 工具链后执行以下命令。主要命名空间为 `IMark.Long.CommonThin`。

```powershell
lake build IMark.Research.CommonThinSquare IMark.Research.CommonThinSample
lake env leanchecker IMark.Research.CommonThinBand IMark.Research.CommonThinCount IMark.Research.CommonThinMinimum IMark.Research.CommonThinShell IMark.Research.CommonThinSquare IMark.Research.CommonThinSample --verbose
```
