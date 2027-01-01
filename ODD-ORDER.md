# 两种减法含有同样多个因子 3 时，何时存在统一延迟？

[参数总览](PARAMETERS.md) · [主定理](IMark/Research/OddOrder.lean) · [两种奇数阶行为](IMark/Research/OddOrderClassification.lean) · [逐点判据](IMark/Research/OddOrderPoint.lean) · [乘 9 后的错误位置](IMark/Research/OddOrderNineExact.lean) · [参数比例](IMark/Research/OddOrderDensityRatio.lean) · [游戏定义](IMark/LongGame.lean)

考虑两个减法步长 $0<u<v$ 和两个精确除数 $2,3$。从堆大小 $a$ 开始，先独立填写连续 $v$ 个合法初值。每个初值从零到该堆合法走法数，包含两端。以后减法读取预测值，除法读取真实值，再取最小缺失非负整数 mex。这是 [Nivasch 和 Rubinstein 的预测模型](https://arxiv.org/abs/2503.23196)。

**统一收敛**要求存在与起点、初值都无关的整数 $c$，使所有合法预测从第 $a+c$ 堆起完整分值永远一致。**逐点收敛**允许期限依赖起点。项目中的逐点命题还允许把初值填成任意自然数。后面另有只比较胜负的版本，即只问分值是否为零。

## 1. 统一收敛的完整分类

假设两个步长都恰好含有 $k>0$ 个因子 3。写成

$$
u=3^k x,\qquad v=3^k y,\qquad 3\nmid x,\quad 3\nmid y.
$$

不要求 $x,y$ 互素，也不限制 $y/x$。

| $k$ 的奇偶 | 存在统一完整分值上界的充要条件 |
|---|---|
| 奇数 | $x$ 是奇数，且 $x\equiv y\pmod{12}$ |
| 偶数 | $x$ 是奇数，且 $x\equiv y\pmod4$，并且 $9\nmid x+y$ |

[OddOrder.classification 和 equal_order](IMark/Research/OddOrder.lean) 也给出了合并判据。直接用原步长表述，要求 $u$ 为奇数、$u\equiv v\pmod4$，并且

$$
3^{k+1}\nmid u+v
\quad\text{或}\quad
\big(2\mid k\ \text{且}\ 3^{k+2}\nmid u+v\big).
$$

偶数阶已由 [Opposite.even_classification](IMark/Research/OppositeEvenOrder.lean) 覆盖。这里补齐奇数阶最难区分的分支，即 $x,y$ 都是奇数，模 4 相同，模 3 非零且相反，并且 $9\nmid x+y$。在这个分支，**甚至只比较胜负也没有统一上界**。其余分支用 [ThirdMixed](IMark/Research/ThirdMixed.lean)、[ThirdAligned](IMark/Research/ThirdAligned.lean) 和 [SumLayers](IMark/Research/SumLayers.lean) 合并。

该分类要求 $k>0$。原论文表 1 的两组星号步长不满足这一假设。

## 2. 逐点与统一会怎样分开？

同一个奇数指数可以出现两种行为。令 $A=3^k$。

| 步长 | $k$ 为偶数，包括零 | $k$ 为奇数 |
|---|---|---|
| $A,5A$ | 有统一上界 | 每个起点都收敛，没有统一上界 |
| $A,65A$ | 有统一上界 | 有合法预测沿整条无限等差数列永久出错 |
| $5A,25A$ | 有统一上界 | 每个起点都收敛，两条相关数列从无真实零点 |

第一行见 [SixWavesClassification](IMark/Research/SixWavesClassification.lean)。第二行见 [SixtyFive.classification](IMark/Research/OddOrderClassification.lean)。第三行见第 9 节。对第二行，若 $k>0$，还可以把两个步长共同乘以任意与 6 互素的正整数，结论不变。

第 6 节给出一般的重置判据。在奇数阶、约化步长奇且模 4 相同、模 3 非零且相反、$9\nmid x+y$ 的分支，胜负逐点收敛和完整分值逐点收敛等价。该判据仍涉及无限数列，尚未化成类似第 1 节的有限算术测试。

## 3. 胜负的精确重置判据

以下取奇数 $k>0$，设 $A=3^k$，$x,y$ 奇且模 4 相同，模 3 非零且相反。把堆 $An$ 称为第 $n$ 格，记 $m=x+y$，于是 $6\mid m$。设

$$
Z(n)=[G(An)=0],\quad P(n)=[f(An)=0],\quad
J(n)=Z((n-x)/2)\land Z((n-y)/2).
$$

对 $n\equiv3\pmod6$，在位置足够晚且所需输入都已更新时，

$$
P(n)\Longleftrightarrow
\neg Z(n/3)\ \land\ \big(P(n-m)\lor J(n)\big).
$$

真实零位 $Z$ 也满足同一递推。原因是第 $n-x,n-y$ 两格共同读取 $n-m$，另外的减法后继都是不被 3 整除的奇数格，更新后必非零。较低层的奇偶规律及精确适用阈值见 [OddOrderRows](IMark/Research/OddOrderRows.lean)。

把 $Z(n/3)\lor J(n)$ 成立称为一次重置。它会消除上一步的分歧。若两项都成立，三分之一处的零点优先，本格必非零。

* 对每个起点，所有合法预测的胜负最终一致，当且仅当每条 $r,r+m,r+2m,\ldots$，其中 $r\equiv3\pmod6$，都有任意晚的重置。
* 存在统一胜负延迟，当且仅当存在 $K$，每个这样的 $r$ 都有某个 $0\le i\le K$ 使第 $r+im$ 格重置。

充分性只需考虑有限个余数类。每类各找到一次重置，之后奇数格都同步，再走一个减法窗口就能确定偶数格。不在 $A$ 的倍数上的位置由 [ThirdOff](IMark/Research/ThirdOff.lean) 处理。

必要性要小心初值末端。取足够大的 $r$，让第 $Ar$ 堆恰好是初值末格，即 $a=Ar+1-Ay$。全零、全一两种初值都合法。若此后连续 $K$ 次前进均无重置，则两种预测在 $A(r+Km)$ 仍然给出相反胜负。第一步尚未更新的奇数输入在全一猜法下本来就非零，故这一步也成立。见 [OddOrderSilent](IMark/Research/OddOrderSilent.lean)、[OddOrderWindow](IMark/Research/OddOrderWindow.lean) 和 [OddOrderCriterion](IMark/Research/OddOrderCriterion.lean)。

当 $x=1$，所有正奇数指数的第 $n$ 格真实零位从 $n=0$ 起完全相同。这给出 [Pair.same_outcomes](IMark/Research/OddOrderCriterion.lean)，此时胜负的两项收敛性只需检查 $k=1$。这里没有假定完整分值相同。

## 4. 为什么重置不可能有共同间隔上界？

现再假设 $9\nmid m$。写 $m=6h$，则 $h$ 是奇数且不被 3 整除。先取 $\gcd(x,y)=1$。以下把 $Z$ 成立称为高，$Z$ 不成立称为低。除非特别说明，只看 $n\equiv3\pmod6$ 这一行。

### 4.1 任意长的同色段

在同一条公差为 $m$ 的等差数列里，若已有连续 $s+1$ 个高点或低点，便能在更晚的位置得到连续 $s+2$ 个同色点，颜色可以改变。

* 若第 $r+im$ 格在 $0\le i\le s$ 时都高，则第 $2r+3x+im$ 格在 $0\le i\le2s+1$ 时都不能发生 $J$。偶数 $i$ 时，第一半商减去 $x$ 就能走到原来的高点。奇数 $i$ 时，第一半商是不被 3 整除的奇数格，必非零。
* 若原来都低，则第 $3r+im$ 格在 $0\le i\le2s+1$ 时都不会被三分之一处阻断。当 $3\mid i$ 时，三分之一处是原数列的低点。当 $3\nmid i$ 时，因为 $9\nmid m$，三分之一处为不被 3 整除的奇数格。

算上新数列的前一格，每次都有 $2s+3$ 个单调的零位。以中点为界，至少一侧连同中点共 $s+2$ 位全同。从任意晚的单格开始即可归纳。这里完全不需要假设重置有界。见 [Pair.runs](IMark/Research/OddOrderRuns.lean)。

### 4.2 假设间隔有界，推导两种放大

反设存在上述 $K$。若某格往前 $K$ 个步长内连同本格都不可能被三分之一处阻断，则其中必有一次重置，而且只能是 $J$。于是本格为高。反之，若这些位置都不可能发生 $J$，本格必低。见 [Bound.force](IMark/Research/OddOrderForce.lean)。

因为 $\gcd(6,h)=1$，在这一行上指定模 $h$ 的余数，就定出一条公差为 $m$ 的数列。对足够晚的整数区间 $I=[l,u]$，可以保持以下规则。

| 原区间 | 新区间 | 新余数类，模 $h$ |
|---|---|---|
| $I$ 内余数 $r$ 全低 | $3I$ 内全高 | $3r$ |
| $I$ 内余数 $r$ 全高 | $2I$ 内全低 | $2r+3x$ 与 $2r+3y$ |
| $I$ 内余数 $r$ 全高 | $6I$ 内全高 | $6r+9x$ 与 $6r+9y$ |

第一条排除了三分之一处的阻断。第二条排除了 $J$，因为相应半商要么是奇数格，要么减去对应步长后走到原来的高点。第三条是前两条的复合。

端点余量可以精确控制。取 $D=Km+12y$，要求 $l\ge3B+10D+10y+1$ 且 $l<u$，其中 $B$ 是较低层规律开始成立的下标。表中每个区间都额外包含两侧各 $D$ 格。例如 $2I$ 的实际检查范围是 $2l-D\le n\le2u+D$。每次放大后仍留同样的余量，故可不断迭代。由 4.1 的同色段得到一个这样的区间和其中一个全高类，必要时先放大三倍。见 [OddOrderDilation](IMark/Research/OddOrderDilation.lean)。

### 4.3 余数类扩散

在所有适用的区间中，选择全高余数类数目最多的一个，它至少有一个全高类。记这些余数组成的集合为 $S$。映射 $r\mapsto6r+9x$ 和 $r\mapsto6r+9y$ 都是模 $h$ 的置换，且两者把 $S$ 的像都送进 $6I$ 的全高类。最大性说明两个像必须相同。由

$$
6t+9y\equiv6r+9x\pmod h
\quad\Longrightarrow\quad t\equiv r+3x\pmod h
$$

可知 $S$ 在加 $3x$ 下封闭。因为 $\gcd(3x,h)=1$，所有余数类都在 $S$ 中。于是整个 $I$ 中的奇数倍三格全高。见 [OddOrderResidues](IMark/Research/OddOrderResidues.lean)。

### 4.4 从六倍到二十四倍

全高区间 $I$ 已能在 $6I$ 重现。第二个放大因子需要额外证明。

1. $2I$ 上奇数倍三格全低。它内部不被 3 整除的偶数格都是真实零点。它们的减法后继都非零，半商若为奇数则非零，若为偶数则可减到 $I$ 中的高点。
2. 在 $4I$ 上，若 $r\equiv3\pmod6$ 且 $r\equiv x\pmod4$，对应两个半商都是上一条的偶数零点。于是 $J(r)$ 成立。若本格非零，就必须有 $Z(r/3)$，从而 $9\mid r$。
3. 在 $8I$ 上，假设 $J(n)$ 成立。对 $p=x,y$ 中任一个，半商 $w=(n-p)/2$ 是真实零点。它不被 3 整除，所以不能是奇数。若 $4\mid w$，它能除以 2 走到第 1 步的零点，也不行。故 $w\equiv2\pmod4$。它的减法后继 $w-p$ 必非零，且满足第 2 步的两个余数条件。因此 $9\mid (n-3p)/2$。同时代入 $x$ 和 $y$ 得 $x\equiv y\pmod3$，矛盾。
4. 因此 $8I$ 上不能有 $J$，有界重置迫使奇数倍三格全低。再放大三倍，$24I$ 上这些格全高。

第 3 步同时覆盖了 $x\equiv y\pmod8$，这种情况下两个半商可能同时模 4 余 2。各步的确切端点见 [OddOrderFour](IMark/Research/OddOrderFour.lean) 和 [OddOrderEight](IMark/Research/OddOrderEight.lean)。

### 4.5 覆盖与矛盾

所有 $6^i24^j I$ 都是全高区间。6 与 24 的正整数幂从不相等。由[乘法独立幂的整数覆盖定理](IMark/Research/IndependentPowers.lean)，每个充分大的整数 $n$ 都落在某个 $[ld,(l+1)d)$ 里，其中 $d=6^i24^j$。由于 $u\ge l+1$，这些区间都被放大后的 $I$ 包含。

于是所有足够大的奇数倍三格全高。取其中一个下标 $n$，第 $n$ 格和第 $3n$ 格便都是真实零点。后者可以除以 3 走到前者，违反 mex 规则。见 [Bound.impossible](IMark/Research/OddOrderCover.lean)。

若 $d=\gcd(x,y)>1$，它与 6 互素。将两个步长同除以 $d$，在原游戏 $d$ 的倍数上得到约化游戏的真实分值。重置条件所需的两个半商和三分之一处都能精确缩放。因此原游戏若有统一重置间隔，约化游戏也有，仍然矛盾。见 [OddOrderReduction](IMark/Research/OddOrderReduction.lean)。

## 5. 为什么 65 这一族甚至不逐点收敛？

令 $x=1,y=65$，则 $m=66$。对每个奇数 $k>0$，真实零点满足

$$
\begin{aligned}
n\equiv51\pmod{66},\quad n\ge117 &\Longrightarrow Z(n),\\
n\equiv33,39\pmod{66} &\Longrightarrow \neg Z(n).
\end{aligned}
$$

对 $n<429$，先投影到 $A=3$，检查第 0 至 1286 堆。此后用三个余数类互相归纳。

* 对 51 类，若 $n/3$ 被 3 整除，它就属于 39 类，否则它是奇数且不被 3 整除。两种情况都不能阻断上一格的高位。
* 对 39 类，若两个半商都是偶数，则 $(n-1)/2-1$ 属于 51 类。对 33 类，对应的是 $(n-65)/2-65$。这两个下标在需要时都至少为 117，因此至少一个半商有零分减法后继，$J$ 不能成立。若半商为奇数，同样不能成立。

第 $33+66i$ 格的三分之一处若被 3 整除，仍落在 33 类。因此这些格自身非零，并且没有零分除法后继。任选充分晚的一格作为初值末格，合法全零猜法就会沿该数列永久报零，始终与真实胜负相反。见 [OddOrderClosed](IMark/Research/OddOrderClosed.lean)、[OddOrderSixtyFive](IMark/Research/OddOrderSixtyFive.lean) 和 [OddOrderTail](IMark/Research/OddOrderTail.lean)。

当 $k=0$ 时，未缩放的 $(1,65)$ 最后一个偶数零点是第 1972 堆。第 1973 至 2102 堆之间没有偶数零点。这个有限窗口配合 [OddPulse 的收敛判据](IMark/Research/OddNine.lean) 即可证明存在统一界。

## 6. 反复重置为什么足以保证完整分值逐点收敛？

仍取 $k$ 为正奇数、$x,y$ 奇且模 4 相同、模 3 非零且相反、$9\nmid m$，写 $m=x+y=6h$。在第 3 节的记号下，下列三件事等价。

1. 对每个起点，所有自然数初值的完整预测最终都与真实分值一致。
2. 对每个起点，所有合法初值的预测最终都给出相同的胜负。
3. 每条 $r+im$，其中 $r\equiv3\pmod6$，上面都有任意晚的重置。

若失败，对任意大的起点要求 $a\ge N$，总能找到这样的 $a$，使全零、全一初值都是合法的，且两者从初值最后一堆开始，在 $a+v-1+i(u+v)$ 上永远给出相反胜负。这个结论来自选取一条最终无重置的数列，再反复使用第 3 节的必要性构造。

若另有 $\gcd(x,y)=1$，第 3 项也可换成更简单的条件，即每条这样的数列都有任意晚的真实零点。若 $3x\le y$，则完整逐点收敛与否对所有正奇数 $k$ 都相同，只需研究 $k=1$。见 [pointwise_criterion、Pair.primitive_iff 和 Pair.projected_pointwise](IMark/Research/OddOrderPoint.lean) 及第 8 节的推广。

### 6.1 从胜负到完整分值

先固定起点，假定第 3 项。即使初值任取自然数，经过一次完整更新窗口后也都变成合法值，因为 mex 不超过输入列表长度。因此第 3 节保证在充分晚的位置，所有真实零点都已经被正确预测。

还需排除一种数值错误，即偶数格的预测值 1。这里的奇偶始终指格子下标 $n$，真实堆大小为 $An$。

* 当 $n$ 为奇数且 $3\nmid n$，除以 3 的真实后继分值为零。因此只要两个减法输入都不是 1，第 $n$ 格就一定预测成 1。
* 当 $n\equiv2\pmod4$ 且 $3\nmid n$，除以 3 的真实后继分值为 1，因此更新后第 $n$ 格绝不可能预测成 1。

上面两条都在充分晚的位置成立。见 [OddOrderPointOne](IMark/Research/OddOrderPointOne.lean)。

假如某个偶数格预测成 1，可以向后走两次减法，找到另一个预测成 1 的偶数格。第一次走到不被 3 整除的奇数格，这总能做到，因为 $x,y$ 模 3 不同。该奇数格不能为 1，于是按第一条，它的两个减法输入中至少有一个为 1。

两次减法使余数模 4 改变 2。所以只需排除 $n\equiv6\pmod{12}$ 时的 1。从这样的格子退四次，末格模 4 仍为 2。既然它预测成 1，第二条迫使末格能被 3 整除。四次减法的总和就能被 3 整除。因为 $x,y$ 模 3 相反，四次中必须恰好各用两次。这样就得到

$$
n\equiv6\pmod{12},\quad f(An)=1
\quad\Longrightarrow\quad f\big(A(n-2m)\big)=1.
$$

只要公差 $2m$ 的每条相关数列上都能任意晚地找到 $q$，使 $Z(q)$ 为真，或 $Z(q-2x),Z(q-m),Z(q-2y)$ 三者都为真，那么倒退链必定中断。前者直接排除 1，后者排除两次减法后可能到达的所有 1。见 [OddOrderPointDescent](IMark/Research/OddOrderPointDescent.lean)。

一旦偶数格都不再预测成 1，每个不被 3 整除的奇数格就被确定为 1。对 $n\equiv3\pmod6$，它的两个减法输入只共同依赖一个尚可能出错的格子 $n-m$。因此每条公差 $m$ 的相关数列只需任意晚地找到一个 $q$，使 $Z(q)$ 为真，或 $Z(q-x),Z(q-y)$ 同时为真，就可以把完整分值的一致性沿数列传下去。所有奇数格确定后，偶数格也随之确定。见 [OddOrderPointFull](IMark/Research/OddOrderPointFull.lean)。

### 6.2 如何找到这些位置？

若每条奇数倍三数列上都有任意晚的真实零点，奇数格所需的条件直接满足。又因为每个充分晚的真实零点 $t$ 都令 $2t,3t$ 非零，$6t$ 的两个除法输入都非零，两个减法输入也是不被 3 整除的奇数格，所以 $Z(6t)$ 成立。利用 $9\nmid m$，在 $n/2+i m$ 的前三项中选出一项被 9 整除，再在除以 3 后的数列中找真实零点，就能在 $n+2im$ 上找到任意晚的六倍零点。相同的对齐方法还给出反复重置。见 [OddOrderPointWalk](IMark/Research/OddOrderPointWalk.lean)。

反过来，只假设反复重置。仍在奇数倍三行上，把某个模 $h$ 余数类最终全零称为高类，最终全非零称为低类。第 4 节的两条放大规则在这里适用于整条尾部。一旦一类重置只剩一种形式，等待它出现一次即可确定整条尾部，无需统一的等待上界。于是低类 $r$ 给出高类 $3r$，高类 $r$ 给出低类 $2r+3p$，其中 $p=x,y$。若 $x,y$ 互素，任何一个高类都会按 4.3 扩散到所有类，与除以 3 的规则冲突，因此也不可能有低类。这正好证明每条奇数倍三数列都有任意晚的零点。见 [OddOrderPointSpread](IMark/Research/OddOrderPointSpread.lean)。

对不互素的情形，低类集合在两个置换 $r\mapsto6r+3p$ 下都保持不变。由 $x+y=6h$ 可推出低类集合在加减 $x,y$ 及乘 6 下也保持不变。在这些低类对应的模 $h$ 余数中，每个充分晚、不被 3 整除的偶数格都是零点。事实上两个减法输入一定非零。若半商是奇数，这个输入也非零。若半商是偶数，选 $p$ 使半商减 $p$ 后被 3 整除。所得格子的两倍在低类中，该格子本身在高类中，所以半商能减到一个零点，仍然非零。见 [OddOrderPointOrbit](IMark/Research/OddOrderPointOrbit.lean)。

* 若某条奇数倍三数列没有更晚的零点，它就在低类中，两个减法输入都是真实零点。
* 若某条 $n\equiv6\pmod{12}$、公差 $2m$ 的数列没有更晚的零点，前面的六倍构造说明它也对应低类。取足够晚的 $q=n+2im$，使 $q-m=6t$，其中 $t$ 为不被 3 整除的偶数。相邻两次选择的 $t$ 相差 $2h$，故总能避开 3 的倍数。此时 $q-2x,q-2y,t$ 都是不被 3 整除、落在低类余数中的偶数，所以三者均为零点，$q-m=6t$ 也为零点。

这就补齐了 6.1 所需的两类位置。见 [OddOrderPointStops](IMark/Research/OddOrderPointStops.lean)。

## 7. 所有参数中占多大比例？

取所有 $0<u<v<N$ 的整数对，每对权重相同，令 $N$ 趋于无穷。每组参数的上界可以不同。

| 类别 | 占全部参数对的极限比例 | 占等正阶参数对的极限比例 |
|---|---:|---:|
| 两步长中因子 3 的个数相同且为正 | $1/18$ | $1$ |
| 其中存在统一上界 | $1/270$ | $1/15$ |
| 其中不存在统一上界 | $7/135$ | $14/15$ |

例如 $1/270$ 只计算已经落在本节范围内、且统一有界的参数。它和一份不同阶正例清单互不相交。两份合并后，[全部参数中的有界比例下界](PARAMETERS.md)是 $163/29160$。

先看 $k=1,2$ 两层。在一个完整余数方块中列出有序数对。下表的最后一列还包括两步长都能被 $3^k$ 整除、但恰好只有一个能被 $3^{k+1}$ 整除的情形。

| $k$ | 约化后的模数 | 原步长方块边长 | 同阶有界 | 同阶无界 | 不同阶 |
|---|---:|---:|---:|---:|---:|
| 1 | 12 | 36 | 4 | 60 | 64 |
| 2 | 36 | 324 | 60 | 516 | 576 |

表中只筛选 $x,y$ 不同时被 3 整除的数对。两步长同阶时，第 1 节的条件只依赖所列模数。边长 324 的方块含 $9^2$ 个边长 36 的方块，故两层合起来的三个计数为

$$
S=384,\qquad 5376,\qquad 5760.
$$

将两步长同乘 9 恰好将两阶都加 2，同时保留三种分类。于是对每个计数 $S$，用边长 $36\cdot9^j$ 的方块计入前 $2j$ 层，权重递推为

$$
w_0=0,\qquad w_{j+1}=S\cdot81^j+w_j,\qquad 80w_j+S=S\cdot81^j.
$$

形式化中只取完全落在三角形内的方块。两个步长所在方块序号不同且前者较小时，自动满足 $u<v$。省去边界与对角线上的部分仍可逼近 $S/(80\cdot36^2)$。前三个比例下界分别为 $1/270,14/270,15/270$。再加上至少一个步长不被 3 整除的 $8/9$，总和恰为 1，且四类两两不交。这同时给出了每类补集的下界，因而得到精确极限。

[OddOrderDensityTiles](IMark/Research/OddOrderDensityTiles.lean) 用 Lean 内核计算表中六个整数。[OddOrderDensitySupply](IMark/Research/OddOrderDensitySupply.lean) 证明跨层递推。[OddOrderDensityLower](IMark/Research/OddOrderDensityLower.lean) 和 [Density.proportions](IMark/Research/OddOrderDensity.lean) 给出全集中的精确比例。[OddOrderDensityCount](IMark/Research/OddOrderDensityCount.lean) 定义普通计数并证明与逐个列出见证的方式等价。[Density.conditional](IMark/Research/OddOrderDensityRatio.lean) 证明条件比例。这里的极限指分母最终为正，对任意小于目标值的有理数最终都超过它，对任意大于目标值的有理数最终都低于它。

## 8. 乘以 9 后，最后一次可能出错的堆在哪里？

这一节的假设可以改为

$$
0<u,\qquad 3u\le v,\qquad u\equiv v\pmod4,\qquad
u\ \text{为奇数},\qquad 3\mid u,\quad 3\mid v.
$$

**两个步长所含因子 3 的个数可以不同。** 记 $G_{u,v}$ 为真实分值函数。对任意 $j,n\ge0$，

$$
G_{9^ju,9^jv}(9^jn)=0\quad\Longleftrightarrow\quad G_{u,v}(n)=0.
$$

而且只看胜负时，逐点收敛性、统一收敛性都保持不变。见 [Nine.powers](IMark/Research/OddOrderNine.lean)。这个结论没有把分值为 1、2 等情况分别对应起来。

### 8.1 真实胜负和预测胜负

只需证明乘 9 一次。在两个减法都还不合法的小堆里，每次精确除法都把胜负翻转。当 2 和 3 都能整除堆大小时，两个除法后继又都能走到六分之一处，由归纳得它们的胜负相同。因此小堆乘 9 保留胜负。见 [OddOrderConeSmall](IMark/Research/OddOrderConeSmall.lean)。

接下来先处理 $3\nmid n$。在 $n\ge u$ 的范围，若 $n$ 偶，则原来的 $n$ 和放大后的 $9n$ 都非零。若 $n$ 奇，放大后多出的三分之一后继为非零，两次减法又都保留不被 3 整除这一性质，可以用归纳。这里用到较低各层的奇偶规律，详见 [OddOrderConeLower](IMark/Research/OddOrderConeLower.lean)。

当 $3\mid n$ 时，除以 2 或 3 的真实后继都精确对应，递推即可完成真实胜负的证明。在这些位置，两个减法后继也都是 3 的倍数。因此只要两个预测在相应初值处胜负相同，后续预测也同步。见 [Nine.outcome 和 Nine.trace](IMark/Research/OddOrderNineTrue.lean)。其余位置在 [ThirdLayers.outside](IMark/Research/ThirdOff.lean) 给出的统一延迟后完整同步。

这还推广了第 3 节的投影。若 $3x\le y$，取 $(u,v)=(3x,3y)$ 和 $j=(k-1)/2$，对所有正奇数 $k$，第 $n$ 格的真实胜负与重置状态都和 $k=1$ 时相同。在第 6 节的假设下，完整分值逐点收敛与否也和 $k=1$ 时相同。见 [cone_projection](IMark/Research/OddOrderCone.lean)。

### 8.2 精确的最后错误位置

对游戏 $(u,v)$，记 $E_{u,v}(a,n)$ 表示从 $a$ 开始，存在一组合法初值使第 $n$ 堆的预测胜负出错。给定放大后的起点 $b\ge9v$，令 $a=\lceil b/9\rceil$。在这两个起点，零和一都是合法初值，可互相复制初值中的零分状态。若 $3\mid m$，便有

$$
E_{9u,9v}(b,9m)\quad\Longleftrightarrow\quad E_{u,v}(a,m).
$$

令 $B(u,v,k)$ 表示 [ThirdLayers.start](IMark/Research/ThirdLayers.lean) 中的显式阈值。取

$$
D=\max\{B(9u,9v,3)+36v,\ 9(B(u,v,1)+4v+1)\}.
$$

再用较低层同步这一点，对所有 $n\ge b+D$，

$$
E_{9u,9v}(b,n)
\quad\Longleftrightarrow\quad
9\mid n\ \land\ E_{u,v}(a,n/9).
$$

因此当 $9t\ge D$ 时，原游戏从 $a$ 开始的最后一次可能错误恰在 $a+t$，当且仅当放大后游戏从 $b$ 开始的最后一次可能错误恰在 $9(a+t)$。换算成相对起点的步数，$t$ 对应 $9t+(9a-b)$，最后括号中的整数介于 0 与 8 之间。见 [Nine.central、Nine.late_error 和 Nine.last](IMark/Research/OddOrderNineExact.lean)。

## 9. 互素条件为什么不能直接删去？

考虑 $(u,v)=(5\cdot3^k,25\cdot3^k)$。这个家族对每个 $k\ge0$ 都逐点收敛，存在统一上界当且仅当 $k$ 为偶数。

奇数阶时，令 $x=5,y=25,m=30$。第 8 节的投影允许先取 $k=1$。在 $n\equiv3\pmod6$ 这一行上，

* $n\equiv1,4\pmod5$ 时永远非零，特别是 $9+30i$ 与 $21+30i$ 上从无真实零点。
* $n\equiv2,3\pmod5$ 且 $n\ge30$ 时永远为零。

前 345 格在真实游戏的第 0 至 1034 堆中验算，此后用第 3 节的递推相互归纳。不被 3 整除的偶数格在充分晚时刚好反过来，模 5 余 1 或 4 时为零，余 2 或 3 时非零。见 [OddOrderFiveRows](IMark/Research/OddOrderFiveRows.lean)。

逐点收敛只需要验证重置会反复出现。

* 低类可以沿公差 30 的数列走到 9 的倍数，此时三分之一处来自高类，给出一次重置。
* 高类可以走到模 4 余 1 的位置，两个半商都是低类余数中的偶数零点，也会重置。
* 模 5 余 0 时，除以公因数 5 正好落在已经证明逐点收敛的 $(3,15)$ 游戏里，重置状态也精确对应。

由此可见，非互素时即使每条数列都有任意晚的重置，也仍然可能缺少整条数列的真实零点。对正偶数阶用第 1 节的分类。在 $k=0$ 时，第 90 堆为零，第 91 至 140 堆之间没有偶数零点，由已证的奇步长判据得到统一上界。见 [Five.counterexample 与 Five.classification](IMark/Research/OddOrderFive.lean)。

## 10. 复核

在仓库根目录用 PowerShell 7 运行下列命令。项目使用 Lean 4.37.1 与标准库。

~~~powershell
lake build IMark.Research.OddOrderFive IMark.Research.OddOrderDensityRatio IMark.Research.OddOrderNineExact
lake env leanchecker IMark.Research.OddOrderNineExact
lake env leanchecker IMark.Research.OddOrderFive
lake env leanchecker IMark.Research.OddOrderPoint
lake env leanchecker IMark.Research.OddOrderDensityRatio
lake env leanchecker IMark.Research.OddOrder
lake env leanchecker IMark.Research.OddOrderCover
lake env leanchecker IMark.Research.OddOrderEight
lake env leanchecker IMark.Research.OddOrderSixtyFive
~~~

统一分类、逐点判据和参数比例的入口分别是 [OddOrder](IMark/Research/OddOrder.lean)、[OddOrderPoint](IMark/Research/OddOrderPoint.lean) 和 [OddOrderDensityRatio](IMark/Research/OddOrderDensityRatio.lean)。有限前缀由 Lean 内核从真实游戏规则复核。统一上界的不可能性由任意长同色段、余数扩散、两种放大和覆盖论证推出，不依赖数值外推。本说明由人工智能辅助整理，未就文献优先权作出声明。
