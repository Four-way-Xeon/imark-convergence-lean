# 两个星号游戏里的数值分离与二次界

[两局现状](STARS.md) · [投影权重的定义](RAY-WEIGHT.md) · [主要定理](IMark/Research/RayWeightQuadratic.lean) · [不同片段计数](IMark/Research/RayWeightFactors.lean)

固定 [Table 1](https://arxiv.org/abs/2503.23196) 中任一星号游戏。减数取 $\{1,4\}$ 或 $\{2,3\}$，精确除数取 $\{2,3\}$。记真实博弈值为 $G(x)$，投影权重为 $W(x)$。本页研究从堆数的数字预测 $G(x)$ 需要多少个状态。以下结果仍未判定任一游戏是否有统一收敛上界。

## 仅在部分位置读对，也能限制权重

让一台 [有限状态机](IMark/Research/ComplexityAutomatic.lean) 从高位到低位读入标准 $b$ 进制堆数，$b\ge 2$，内部有 $N$ 个状态，输出 $F(m)$。任选满足 $f(1)\ne f(2)$ 的编码，例如读出完整分值、分值的奇偶性，或只判断是否恰为 1。

对任意 $x$，如果以下三项同时成立的所有 $m$ 都满足 $F(m)=f(G(m))$，

* $m<x$，
* $m\equiv x\pmod 5$，
* $G(m)\in\{1,2\}$，

那么 [column_lt](IMark/Research/RayWeightQuadratic.lean) 给出

$$
W(x)<400\,000\,000\,(14\,560\,bN+1)^2.
$$

特别地，准确计算整个序列的机器对一切 $x$ 都给出这个上界，见 `weight_lt`。它把[先前的四次界](IMark/Research/RayWeightSeparation.lean)改进为二次界。无需假定逐点收敛，也无需事先知道这样的机器存在。仅预测胜负的编码会把 1 和 2 都视为赢，超出了本结论的适用范围。

另一个无条件结果是 [at_length](IMark/Research/RayWeightFactors.lean)。只要**某一个** $x$ 满足 $W(x)\ge 2000L^2$，整个真实分值序列中就有至少 $\lfloor L/2701\rfloor^2$ 种不同的长度 $L$ 连续片段。更精细的 `distinct` 说明怎样选取这些起点。区分任意两段时只需看同一个模 5 余数类，任何区分 1 和 2 的编码都保留差异。

## 逐点收敛失败会强迫频繁出错

[逐点收敛](IMark/Research/Pointwise.lean)指每个固定起点的合法猜测最终一致，允许不同起点的等待时间不同。若它失败，[frequent](IMark/Research/RayWeightQuadratic.lean) 证明，固定游戏、$b$ 和 $N$ 后，有一个共同起点 $A$。对任意上述预测机和编码，以及每个 $x\ge A$，区间

$$
\bigl(x,\ x+(29\,120\,bN+1)^2+5\bigr]
$$

都包含至少 $N+1$ 个不同的 5 的倍数 $m$，满足 $G(m)\in\{1,2\}$ 及 $F(m)\ne f(G(m))$。因此固定进制时，长期错误率至少有 $1/N$ 量级的下界。`errors_after` 还能用[最后一个必败的 5 的倍数](IMark/Research/RayWeightRoot.lean)写出 $A$ 的显式上界。

## 为什么只用一个位置就能区分整段

1. **从单点取得一片区间。** [large](IMark/Research/RayWeightSpacing.lean) 从 $W(x)\ge400\,000\,000n^2$ 和 $n\ge1$ 得到 $a=x-650\,000\,000n^2$。在 $[a,a+500n^2]$ 中，每个与 $a$ 模 5 同余的点，都有一个足够大的高权重邻域。这里按步长 5 计量邻域半径。
2. **让两个位置只差一次精确除法。** 取 $0<H<n^2$ 且 $30\mid H$。若 $H$ 的最大 2 幂因子与最大 3 幂因子都大于 $n$，它们的积就超过 $H$。因此至少有一个 $p\in\{2,3\}$ 的最大幂因子 $P=p^i\le n$。令 $D=pP$，找 $m=Dz$，其中 $z\equiv1\pmod6$。则 $m$ 和 $m+H$ 分别含有恰好 $i+1$ 和 $i$ 个因子 $p$，且均不被另一个素数整除。
3. **避开异常位置。** 取 $320D<Q=3^k\le960D$。对 $a\le y\le a+n^2$ 且 $y\equiv a\pmod5$，先在 $(y,y+30D]$ 中找到所需的 $m$，要求 $m\equiv a\pmod5$。再考察 $m,m+60D,m+120D$ 三个候选。至多一个候选 $s$ 会让 $[2s-70D,2s+10D]$ 包含 $Q$ 的倍数。平移 $H$ 后也至多淘汰一个，因此至少有一对同时安全。见 [safe_pair](IMark/Research/RayWeightChoose.lean)。
4. **分值沿除法链交替。** 每除一次 $p$，安全余量也可除以 $p$。否则将较小位置的异常倍数乘回 $p$ 就与先前的安全性矛盾。在每层，[flanks](IMark/Research/RayWeightProbe.lean) 用高权重邻域保证两个减法选项的分值都是 0。除尽时当前分值为 1，沿链返回时分值在 1 和 2 之间交替。所选两点因而必然一处为 1，另一处为 2，且第一处距离 $y$ 至多 $150D\le450n$。见 [separate](IMark/Research/RayWeightSpacing.lean)。
5. **用状态数限制准确片段数。** 取 $n=14\,560bK+1$，再取 $455n<B=b^j\le455bn$。能在 $(a,a+n^2)$ 中放进 $K+1$ 个长度为 $B$ 的整块，起点均为 $B$ 的倍数，彼此间隔 $30B$。读完块编号后若状态相同，接上相同的 $j$ 位后缀必得到相同预测。前一步保证两块中至少一块有错误，所以完全读对的块至多 $N$ 个。[count](IMark/Research/RayWeightMachine.lean) 从其余块中各选一个错误，得到至少 $K+1-N$ 个不同的错误。令 $K=N$ 就得到权重界。若逐点收敛失败，足够靠后的 5 的倍数上权重[至少线性增长](IMark/Research/RankWeightCost.lean)，再令 $K=2N$ 就得到频繁出错的结论。

片段计数用同一分离论证，把参数 $n$ 换成 $6n$，考察 $a+30i$，$0\le i<n^2$。任意两处距离小于 $(6n)^2$，而区分它们的相对位置至多 $2700n$。取 $n=\lfloor L/2701\rfloor$ 即可。

## 单独复核

定理命名空间为 `IMark.Long.OffsetGrid.WeightPair`。在仓库根目录用 PowerShell 7 运行，所需 [Lean 版本见复核说明](VERIFY.md)。

```powershell
lake build IMark.Research.RayWeightFactors
foreach ($part in 'Probe','Choose','Spacing','Machine','Quadratic','Factors') {
  lake env leanchecker "IMark.Research.RayWeight$part"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
```
