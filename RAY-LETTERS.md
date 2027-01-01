# 两个星号游戏的无条件权衡与一个已收敛游戏的精确状态阶

[两局现状](STARS.md) · [前缀状态数](RAY-STATES.md) · [星号不等式](IMark/Research/RayLetterStars.lean) · [完整数值序列定理](IMark/Research/RayLetterPair.lean)

本页所有主要定理都**不假设两个星号游戏是否收敛**。对星号两局给出状态数和真实序列中异常位置数的权衡。对另一个游戏 $\{1,2\}$ 和一类数论序列，则确定了前缀状态数的精确增长阶。

## 星号两局，缺失必败落点和状态数之间的权衡

减数取 $(u,v)=(1,4)$ 或 $(2,3)$，精确除数为 2 和 3，记真实分值为 $G$。固定输入进制 $b\ge2$，选取 $c\mid b$ 且 $\gcd(c,6)=1$，并令

$$
X=(b^2c)^k,\qquad T=(bc)^k.
$$

以下计数取遍 $1\le m<X$。

* $H$ 统计两个减法落点 $5m-u,5m-v$ 中至少有一个分值非零的序号数。每对只计一次。
* $R$ 统计 $G(5m)$ 偏离基准预测的次数。预测先把 $m$ 中的所有因子 2 和 3 除尽。若总共除了偶数次就猜 1，奇数次就猜 2。

假设从高位到低位读取标准 $b$ 进制序号 $m$ 的预测机有 $N$ 个状态。只在同时满足以下条件时测试这台机器。

1. $X/2<m<X$。
2. $6\nmid m$。
3. $G(5m)$ 为 1 或 2。

任选能区分 1 和 2 的编码 $f$，要求机器输出 $f(G(5m))$。允许在测试点上错 $E$ 次。则 [numeric_tradeoff、flank_tradeoff](IMark/Research/RayLetterStars.lean) 分别给出

$$
T\le1944\,(N+E+R),\qquad
T\le1944\,(N+E+2H).
$$

特别地，[centres](IMark/Research/RayLetterStars.lean) 对算准全部 $G(5m)$ 的机器给出 $T\le1944(N+2H)$。常数没有优化。如果改为读堆数 $5m$，只需把测试区间改成 $X/2<5m<X$，计数范围改成 $1\le5m<X$，并把 1944 换为 $1944\cdot25$。

这些不等式允许 $H$ 很大，所以**不能单独推出两局缺乏统一上界**。若附加逐点收敛失败的假设，则另有[精确的状态数增长阶](RAY-STATES.md)。

### 一个例外为什么只抵消一个状态

考虑 $A=1$ 或 5，记 $B=b^k$。从 $X$ 的后半段取整块，起点为 $AB(q+6i)$，其中 $q=\lfloor T/(2A)\rfloor+1$，每块长度为 $B$。每块的正前缀为 $A(q+6i)$。两个块在相同状态时，接上相同 $k$ 位后缀，机器的预测必定相同。

[算术分离引理](IMark/Research/RayLetterSplit.lean) 考察相距 $6Bt$ 的序号，$t=j-i>0$。只要 $6(18A)^2t<T$，去掉距离中的因子 $c^k$ 后，至少有一个 $p\in\{2,3\}$ 的最大幂因子 $P$ 满足 $18AP<B$。选择第一块中的序号 $m=pPz$，其中 $z\equiv1\pmod6$。下一个符合条件的序号距离块首对应的序号至多 $6pP$。这样 $m$ 与 $m+6Bt$ 都不被另一个素数整除，而它们含有的 $p$ 的个数恰好差 1。对应的预测必须不同。

[计数引理](IMark/Research/RayLetterTrade.lean) 为遇到例外的整块各取一个例外位置作为编号，块互不相交，故编号不会重复。其余块使用机器的前缀状态编号，分离引理保证它们也不重复。若有 $s$ 个例外而 $6(18A)^2(N+s)<T$，就在上述区间放得下 $N+s+1$ 个块，产生矛盾。对 $A=1$，系数正好是 $6\cdot18^2=1944$。

### 为什么一个有问题的减法落点最多影响两处测试

当 $5m-u,5m-v$ 都必败且所有合法商的分值都符合预测时，[真实的最小排除数规则](IMark/Research/GrowthComplexity.lean) 保证当前位置也符合预测。因此若当前位置预测错误，要么其中一个减法落点不符合要求，要么可沿除法追溯到较小的错误位置。这里 $6\nmid m$，所以整条追溯链上只能连续除同一个素数。

于是每个测试错误都来自某个计入 $H$ 的 $y$，并有 $m=2^i y$ 或 $m=3^j y$。固定 $y$ 后，两组数列在开区间 $(X/2,X)$ 中各自至多出现一次。这给出 $2H$，见 [ancestor、image_eq、outside](IMark/Research/RayLetterHoles.lean)。不需要把 $H$ 再乘以对数因子。

## 任意稀疏修改下的精确增长阶

设 $\eta(n)=(v_2(n)+v_3(n))\bmod2$，其中 $v_p(n)$ 是 $n$ 中因子 $p$ 的个数。给定正整数 $A$ 和固定函数 $h$，要求 $h(0,0)\ne h(0,1)$。从序列

$$
h(n\bmod A,\eta(n))
$$

出发，允许任意改动部分位置，要求存在常数 $C,p$，使所有 $j\ge0$ 都满足 $1\le n<2^j$ 中被改动的位置数至多为 $C(j+1)^p$。修改后的序列记为 $W$。

现在把 $b$ 写为 $2^r3^s c$，$\gcd(c,6)=1$。[Sparse.sharp](IMark/Research/RayLetterSharp.lean) 证明，对所有 $1\le n<X$ 精确输出 $W(n)$ 的最小状态数满足

$$
M_b(X)=\Theta\left(X^{\log(bc)/\log(b^2c)}\right).
$$

上下界只差固定倍数。下界甚至只要求对 $h(0,0)$ 和 $h(0,1)$ 两个真实字母给出彼此不同的输出。Lean 的 `PrefixOrder` 对所有 $(b^2c)^k\le X\le(b^2c)^{k+1}$ 直接使用 $(bc)^k$，完全用自然数不等式表达。

上界复用[基准预测机](IMark/Research/RayStateForecast.lean)，额外记住 $n\bmod A$，再修补所有例外位置的数字前缀，见 [finite_patch](IMark/Research/RayLetterSparse.lean)。下界只使用余数 0，在计数引理中把改动过的位置都视作例外。改动的总成本只有多对数量级，可以被主项吸收。

### 两个无条件实例

* **双素数奇偶序列本身。** [valuation](IMark/Research/RayLetterSharp.lean) 取 $A=1$ 且不做修改。[Hu 2016](https://arxiv.org/abs/1605.09403) 已给出二次片段复杂度和非自动性。这里研究的是有限截止值下的最小状态数，度量方式见 [Shallit 1996](https://numdam.org/item/JTNB_1996__8_2_347_0/)。
* **另一局游戏 $S=\{1,2\},D=\{2,3\}$ 的全部堆数。** 根据仓库已有的[真实分值公式](IMark/PairFormula.lean)，当 $3\nmid n$ 时用 $n\bmod3-1$，当 $3\mid n$ 时用偶数给 3、奇数给 2。只需考虑 $n<13$ 和 $n=3\cdot2^i3^j z$，$z\in\{5,11\}$ 的例外。[pair_sparse、pair_values、unconditional](IMark/Research/RayLetterPair.lean) 证明这个覆盖集足够，并将精确增长阶应用到整条真实分值序列。二进制和三进制的指数是 $1/2$，与 6 互素的进制是 $2/3$。这个对照游戏和两颗星号的减数不同。

以上均为本仓库中的形式化证明，不主张文献首创。上界使用经典选择来证明有限状态机存在。

## 复核

所有公开定理位于 `IMark.Long.OffsetGrid.StateCost`。在仓库根目录使用 PowerShell 7，工具版本见 [VERIFY.md](VERIFY.md)。

```powershell
lake build IMark.Research.RayLetterPair
foreach ($part in 'Split','Trade','Holes','Stars','Sparse','Sharp','Pair') {
  lake env leanchecker "IMark.Research.RayLetter$part"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
```
