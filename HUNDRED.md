# 100 个零分堆能告诉我们多远的事？

[首页](README.md) · [一般计数公式](COUNTS.md) · [增长二分](CASCADE.md) · [主定理](IMark/Research/RayMinimum.lean) · [显式界](IMark/Research/RayWindow.lean)

两局允许减 $u$ 或 $v$，可以整除时还可除以 2 或 3。第一局 $(u,v)=(1,4)$，第二局 $(u,v)=(2,3)$。把真实分值为 0 的位置称为零点。记

$$
 Z(a,w)=\#\{x\in[a,a+w):G(x)=0\},\quad
 A(N)=Z(0,N),\qquad L(N)=2N+7-5A(N).
$$

由于五格内最多有两个零点，$L$ 给出相对于 $2/5$ 的计数缺口，加上端点修正。

## 不需要任何收敛假设

对 $j=\lfloor\log_3N\rfloor$，有如下两条下界。

| 范围 | 第一局 | 第二局 |
|---|---|---|
| 每个 $N\ge243$ | $5A(N)+10j\le2N$ | $5A(N)+10j\le2N$ |
| 每个 $N\ge1$，允许一个固定加性误差 | $L(N)\ge1000j-C_1$ | $L(N)\ge1500j-C_2$ |

第一行的 [explicit_prefix](IMark/Research/RayWindow.lean) 给出了可直接使用的数字。第二行的 [prefix1000 和 prefix1500](IMark/Research/RayMinimum.lean) 在本证明中只给出 $C_1,C_2$ 的存在性。后续的[显式估计](SLOPES.md)已证明可以取 $C_1=8\,790\,010\,000$ 和 $C_2=38\,812\,515\,000$。所有式子都能用 $3^j\le N$ 表述，Lean 不需要实数对数。

若某个起点的猜测永远不能纠正，此前已知 $L(N)=pj+O(1)$。[新的限制](IMark/Research/RayMinimum.lean) 是第一局 $p=10r,\ r\ge100$，第二局 $p=5r,\ r\ge300$。下面解释有限观测为什么能约束最终的斜率。

## 1. 选取可以辨认的样本

称零点 $x$ 为**例外零点**，如果 $x\bmod5$ 既不等于 $u$，也不等于 $v$。取 $a=5\cdot10^{16}$。在两局中，Lean 分别核验了每个区间

$$
[a+2\cdot10^{13}i,\ a+2\cdot10^{13}i+10^{13}],\qquad 0\le i<100
$$

都含有一个例外零点。所有点落在 $[a,1.04a]$，任意两个至少相隔 $10^{13}$。见[第一局](IMark/Research/RayHundred14.lean)和[第二局](IMark/Research/RayHundred23.lean)。[核验程序](IMark/Research/RayHundred/Check.lean) 从指定下标出发，向下追溯所需的商区间，合并重复请求。它通过[稀疏证明](IMark/Research/Sparse.lean)核对每次递推所需的真值，不能把未知的初始状态当成真值。

这一段是有限计算。接下来的推导可将 100 换成任意正整数 $k$，允许 $a$ 取任意不小于 $5\cdot10^{16}$ 的数。只要求区间宽度、间隔及例外零点条件。

## 2. 两个样本不能落到同一条轨迹

[传递定理](IMark/Research/OutcomeTransport.lean) 保证，对每个样本 $x$ 和任意 $Y\ge x$，有例外零点 $y\in[Y,3457Y)$，满足

$$
 |2^w y-3^j x|\le3^j E,\qquad
 w\le7,\quad E=4\,124\,649\,807\,360.
$$

现在暂时假设逐点收敛失败。由[第一局](IMark/Research/Transfer14Tail.lean)和[第二局](IMark/Research/RankRays.lean)的分类，选定阈值 $b$ 后，所有足够晚的例外都由 $[b,3b)$ 中的有限多个下标 $q$ 生成。下标所代表的事件在第一局是 $G(5q-2)=0$，在第二局是 $G(10q-1)=0$。令 $U$ 分别取 5 和 10，则

$$
 \left| y-2^d3^tUq\right|\le11,\qquad d\in\{0,1\}.
$$

第一局只需要 $d=0$，第二局的右邻可能需要再乘 2。[合并两步](IMark/Research/RayRepresentatives.lean)后，每个样本 $x$ 都有一个代表 $q$，满足

$$
 \left| (2^\ell3^j)x-(2^w3^t)Uq\right|
 \le 2^\ell3^j M,\qquad
 M=4\,500\,000\,000\,000,\quad \ell\le2,\ w\le8.
$$

原始代表取 $\ell=0$。预留的 $\ell=2$ 供下一节使用。

如果 $x,x'$ 共用同一代表，交叉相乘消去 $Uq$，得到

$$
 |Ax-Bx'|\le(A+B)M,
 \qquad A=2^i3^j,\quad B=2^{i'}3^{j'},\quad i,i'\le10.
$$

若 $A\ne B$，较大者至少是较小者的 $21/20$ 倍。约掉共同的 3 的幂后，指数差至少 7 时用 $3^7>2\cdot2^{10}$，其余只需核验 $11\cdot11\cdot7$ 种可能。但 $20(1.04a+M)<21(a-M)$，所以这样的倍率差无法成立。若 $A=B$，则两点距离至多 $2M=9\cdot10^{12}$，又小于要求的间隔。

这就证明了[分离定理](IMark/Research/RayDirections.lean)。它没有限制 3 的指数，也没有给 $b$ 设上限。

## 3. 每个样本产生多少缺口

第一局设 $r$ 是 $[b,3b)$ 中的事件数。由上节 $r\ge k$。每个事件使普通零点减少，还会通过两倍位置再减少一次。对所有充分大的 $n$，[精确公式](IMark/Research/Transfer14Deficit.lean)给出

$$
 Z(5n-1,10n)=4n-2r.
$$

第二局有一项相互抵消，须多看一步。令 $e$ 为事件数，$t$ 为其中没有后继事件 $4q$ 的个数。另令 $h$ 为 $[8b,24b)$ 中满足 $8\mid m$ 且 $m,m/8$ 同时是事件的下标数。[精确公式](IMark/Research/RayCounts.lean)给出

$$
 Z(120n-6,240n)=96n-r,\qquad r=2e+t+4h.
$$

一个代表 $q$ 若无后继，在 $2e+t$ 中就贡献 3。若有后继，将 $4q$ 写成 $q'3^s$，其中 $q'$ 也是 $[b,3b)$ 内的事件。由于 4 不是 3 的幂，$q'\ne q$。把原始代表的不等式两边同乘 4，就得到同一样本以 $q'$ 为代表、$\ell=2$ 的不等式。分离定理仍适用，别的样本不可能占用 $q$ 或 $q'$。这一对至少贡献 4。于是 $r\ge3k$。见 [RayCharges](IMark/Research/RayCharges.lean)。

每次让 $n$ 变成 $3n$，相邻区间恰好首尾相接。两局的 $L$ 分别增加 $10r$、$5r$。利用 $L(x)\le L(y)+7$ 对所有 $x\le y$ 成立，就能把端点的估计推广到所有前缀。取 $k=100$ 得到 1000、1500。若逐点收敛成立，已有[对数平方下界](CASCADE.md)，超过任意固定的对数系数。两种情形合起来就得到开头的第二行。见 [RayRates](IMark/Research/RayRates.lean)。

## 4. 获得不含未知误差的界

回到真实的 100 个样本，不再假定逐点收敛失败。把它们一同传到 $[Y,3457Y)$。若 $Y\ge5.2\cdot10^{16}$ 且 $140000H\le Y$，[这 100 个像点至少相距 $H$](IMark/Research/RayPacking.lean)。理由是把终点移动 $H$ 带来的误差折回原尺度后至多为 $M-E$。若两个像太近，就可以用其中一个作共同代表，违反分离定理。

令 $D(x)=2-Z(x,5)$，它是非负整数。对任意 $1\le k\le100$，只要

$$
Y\ge\max(3^{36},3^{2k+13}),\qquad w\ge41484Y,
$$

[区间定理](IMark/Research/RayWindow.lean)给出 $\sum_{Y\le x<Y+w}D(x)\ge k$，从而 $k+5Z(Y,w)\le2w+7$。传递到例外零点后仍需证明有缺口。为此在一段没有缺口的区域记录零点图案的模 5 相位。在 $[3^k,6\cdot3^k)$ 内反复将倍率翻倍或除以 3，得到 $k$ 个不同的整数倍率。在避开缺口的取样点上，相位必须跟随倍率改变。如果相位在相邻取样点间改变，就要在每个倍率处各留下一个缺口。如果相位始终不变，非零相位又与翻倍的要求冲突。见[倍率序列](IMark/Research/CascadeBand.lean)、[避开缺口](IMark/Research/CascadeBandCount.lean)和[相位证明](IMark/Research/CascadeBandWalk.lean)。

取 $Y_i=3^{36+10i}$。每个 $[Y_i,Y_{i+1})$ 至少贡献 $\min(100,11+5i)$。前 $t$ 段合计至少 $100t-837$，因为从第 18 项起已达到 100。初始缺口由 Lean [直接核验](IMark/Research/RayCheckpoints.lean)，前 243、729、5000 个窗口分别至少有 70、77、1300 单位缺口。对 $j\ge36$ 取 $t=\lfloor(j-36)/10\rfloor$，用 $j\le45+10t$ 和

$$
\sum_{0\le x<N}D(x)\le 2N+7-5A(N)
$$

即得 $10j+5A(N)\le2N$。较小的 $j$ 直接用三个初始检查点即可。

## 5. 还缺哪一步

[RayCluster](IMark/Research/RayCluster.lean) 证明，逐点收敛等价于对每个 $k$ 都存在第 1 节的 $k$ 个分离样本。一个方向由上面的有限斜率限制立刻得出。反向先用[增长定理](CASCADE.md)在充分晚的 $[Y,3457Y)$ 内取得 $208k+1$ 个分离样本。将它们排序后看第 $0,k,2k,\ldots,208k$ 个。因为 $(26/25)^{208}>3457$，其中有相邻两项的比值至多 $1.04$，这就找到了所需的短区间。

若逐点收敛，则每个 $w\ge41484Y$ 的区间也有相应的[增长下界](IMark/Research/CascadeWindow.lean)。对任意 $k\ge1$，只要 $Y\ge3^{879k}$ 或 $Y\ge3^{1725k}$，分别有 $k+5Z(Y,w)\le2w+7$。反过来，如果能在端点比值有界的任意晚区间上得到任意大的 $2w-5Z(Y,w)$，就有逐点收敛。

**固定的 100 个样本不能替代任意大的 $k$。** 即使证明逐点收敛，还需要判定所有起点的等待时间能否共用一个上界。

## 6. 复核

在仓库根目录用 PowerShell 7 和 Lean 4.37.1 运行

```powershell
lake build IMark.Research.RayMinimum IMark.Research.RayWindow IMark.Research.RayTight
lake env leanchecker IMark.Research.RayMinimum --verbose
lake env leanchecker IMark.Research.RayWindow --verbose
```

完整公理审计和其他核验器的使用见 [VERIFY.md](VERIFY.md)。另有一份[按余数细分的传递定理](IMark/Research/RayTight.lean)。将 $x$ 的起点门槛和误差 $E$ 分开计算，第一局可以取 $47\,331\,650\,459$ 和 $4\,870\,507\,268$，第二局可以取 $573\,872\,096$ 和 $56\,900\,099$。本文第 2 节使用两局原有的共同常数，结论不依赖这项加强。
