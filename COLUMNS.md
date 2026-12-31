# 每 30 个石堆只看一个

[首页](README.md) · [五倍数和三连](MARKS.md) · [第一局](IMark/Research/Column14.lean) · [第二局](IMark/Research/Sample30.lean)

记 $G(m)$ 为真实分值，零分表示先手必败，非零分表示先手必胜。两局都允许整除 2 和 3。逐点收敛允许每个起点有自己的期限，统一收敛要求一个期限适用于所有起点。

**固定表中任意一列，即可检验对应游戏的逐点收敛。**

| 减法 | 可选余数 $h$ | 只需证明 |
|---|---|---|
| 1、4 | 1、4、6、11、16、19、21、24、29 | 有无穷多个 $n$ 满足 $G(30n+h)\ne0$ |
| 2、3 | 17、23 | 有无穷多个 $n$ 满足 $G(30n+h)\ne0$ |

例如第二局只查 $17,47,77,\ldots$ 即可。第一局还可以单独查 $10n+1$。**任意一列出现无穷多次必胜，与同一局的每一列都如此，严格等价。** 这些等价没有判定哪个分支实际发生。

## 1. 为什么从必败换成必胜

已知对两局，[逐点收敛等价于零分的 5 倍数无穷多](IMark/Research/FiveTest.lean)。若逐点失败，真实序列最终遵守两套精确的例外规律，见 [第一局](IMark/Research/Transfer14Tail.lean) 和 [第二局](IMark/Research/RankRays.lean)。它们使表中各列最终全是零分。这是一个方向。

另一个方向从一个足够大的零分 5 倍数 $5m$ 出发。把下标 $m$ 分成每组 $Q$ 个，设 $k=\lfloor m/Q\rfloor\ge8$。对每个固定的 $h$，可以找到表中的某个 $a\in A$ 和

$$
ak-1\le n\le ak+a,\qquad G(30n+h)\ne0 .
$$

固定的有限组候选位置来自把减法和除法的商数同时写成 $k$ 的一次式。把所有候选都设为零分会导致矛盾。Lean 验证[这些式子确实代表合法走法](IMark/Research/AffineSample.lean)，再逐步核查对应局面的有限证书。$m$ 越大，所有候选下标的下限也越大。

| 减法 | $h$ | $Q$ | $A$ |
|---|---|---:|---|
| 1、4 | 1 | 72 | 4、6、12、18、36 |
| 1、4 | 4、6、11、21 | 36 | 6、12 |
| 1、4 | 16 | 36 | 2、6、12 |
| 1、4 | 19 | 216 | 1、4、6、9、12、18、36 |
| 1、4 | 24、29 | 36 | 1、2、3、6 |
| 2、3 | 17 | 36 | 2、3、4、6、12 |
| 2、3 | 23 | 36 | 2、3、6、18、27、54 |

第一局见 `Column14.at_center`、`Column14.pointwise_iff`、`Column14.pointwise_iff_ten_one`。第二局见 [`at_group`](IMark/Research/Sample30Bridge.lean)、`Sample30.both`、`Sample30.pointwise_iff_17`、`Sample30.pointwise_iff_23`。例如第二局的一组有零分 5 倍数时，第 17 列至多查 37 个编号，第 23 列至多查 122 个编号。两列找到的编号可以不同。

## 2. 从任意编号开始，最迟要查到哪里

对选定的一行令 $l=\min A,\ H=\max A$。对应游戏逐点收敛，当且仅当对每个 $N\ge0$，在 $[N,U(N)]$ 中有一个编号 $n$ 满足 $G(30n+h)\ne0$。区间两端都包括在内。

| 减法 | $U(N)$ |
|---|---|
| 1、4 | $H(108\max(8,\lfloor N/l\rfloor+1)+3)$ |
| 2、3 | $H(24\max(8,\lfloor(N+2)/2\rfloor)+4)$ |

发现一个这样长的全零分区间就能排除逐点收敛，进而排除统一界。对某个 $N$ 在区间内找到了必胜局面，仍需处理其余的 $N$。证明分别是 [`Column14.pointwise_iff_bounded`](IMark/Research/Column14.lean) 与 [`Sample30.pointwise_iff_bounded`](IMark/Research/Sample30.lean)。

## 3. 统一界要求每一列都有正下密度

令 $W_h(N)$ 表示 $0\le n\le N$ 中使 $G(30n+h)\ne0$ 的编号个数。设统一界为 $c$，记 $x_+=\max(x,0)$。

**第一局。** 用表内 $Q,l,H$，取 $R=\lfloor(c-4)/5\rfloor+1$、$D=Q/H$、$P=6Q-3+3Q/l$。令 $B$ 为 $3Qd/a$ 在 $a\in A,\ d=1,2,3$ 时所有不同取值的个数。按第一局表中五行顺序，$B$ 依次为 9、5、7、13、8。则

$$
\left\lfloor\frac{(DN+1-25Q)_+}{R+P}\right\rfloor\le B W_h(N).
$$

**第二局。** 取 $R=\lfloor(c-3)/5\rfloor+268$。对 $h=17,23$，分别令 $B=9,11$。则

$$
\left\lfloor\frac{(36\lfloor N/H\rfloor-899)_+}{R}\right\rfloor\le B W_h(N).
$$

关键在于不能重复数同一个编号。把找到的编号按比例折回原窗口所在的尺度。重复比例只算一次，相邻窗口之间再留出能容纳取整误差的距离。因此一个编号最多付给 $B$ 个窗口。见 [`Column14.density`](IMark/Research/Column14Density.lean) 与 [`Sample30.density17`、`density23`](IMark/Research/Sample30Density.lean)。

上面各列中，只要一列的必胜局面下密度为 0，就能否定对应游戏的统一界。若同时能证明该列有无穷多个必胜局面，则还能判定该局逐点收敛。正下密度本身允许有任意长的空档。
