# 第二局阶梯的精确等待时间与最优直线界

设 $d\ge6$ 且 $d\equiv1\pmod5$，假定 $F$ 满足 [Formula23](IMark/Research/FifthStairModel.lean)。$a$ 是起点，$F(a)$ 是按论文约定计算的等待步数。[精确游戏定理](IMark/Research/FifthStairGame.lean)已验证真实游戏满足公式。见[完整推导](STAIRS.md)。这一单除数模型与原论文同时允许除以 2、3 的星号游戏有不同的前提。

## 如何查找任意起点

记 $R_h=d^{h+2}$，定义四个标记

$$
A_0=d(d+3),\qquad A_{h+1}=d(A_h+3)=A_h+(d+2)R_h,
$$

$$
B_h=A_h+2R_h,\qquad C_h=A_h+4R_h,\qquad D_h=A_h+6R_h.
$$

把每个标记移到相应的最后一个起点，令

$$
X_h=A_h-8d-3,\quad Y_h=B_h-11d-3,\quad
Z_h=C_h-8d-3,\quad W_h=D_h-11d-3.
$$

这四个数严格递增且 $W_h<X_{h+1}$。每段保持不变的是绝对位置 $a+F(a)$。

| 起点范围 | $a+F(a)$ |
| --- | --- |
| $0\le a\le X_0$ | $B_0+1$ |
| $X_h<a\le Y_h$ | $C_h+1$ |
| $Y_h<a\le Z_h$ | $D_h+1$ |
| $Z_h<a\le W_h$ | $A_{h+1}+1$ |
| $W_h<a\le X_{h+1}$ | $B_{h+1}+1$ |

[lookup](IMark/Research/FifthStairRates23Blocks.lean) 先处理初段，再寻找唯一满足 $X_h<a\le X_{h+1}$ 的层，查表后减去 $a$。由 $A_h\ge8d+2+2^h$，至多检查 $\lfloor\log_2(a+1)\rfloor+1$ 层。定理 `formula_iff` 证明满足模型的函数恰为这个可执行函数。

## 两端最优斜率和全部取等起点

对上斜率 $p_+/q_+$，记 $E_+(a)=q_+F(a)-p_+a$。对下斜率 $p_-/q_-$，记 $E_-(a)=p_-a-q_-F(a)$。表里的常数均为这些**带符号整数**的最大值。长期最大值是从某处起始终成立的最小上界。下表使用分数栏直接写出的分子、分母。

| 参数 | 方向 | 斜率 | 全局最大值 | 长期最大值 | 全局取等 | 长期常数的全部取等点 |
| --- | --- | --- | --- | --- | --- | --- |
| $d=6$ | 下 | $5/19$ | $-1621$ | $-1693$ | $147$ | $144$ 与所有 $W_h$ |
| $d=6$ | 上 | $5/2$ | $370$ | $370$ | 所有 $X_h+1$ | 所有 $X_h+1$ |
| $d\ge11$ | 下 | $2(d-1)/(5d-2)$ | $14-56d^2$ | $14-56d^2$ | 所有 $Z_h$ | 所有 $Z_h$ |
| $d\ge11$ | 上 | $(d-1)(3d-4)/(7d-4)$ | $U$ | $U$ | 所有 $W_h+1$ | 所有 $W_h+1$ |

其中 $U=33d^3+15d^2-5d-4$，表中 $h$ 取所有非负整数。除第一行外，长期界从起点 0 生效。第一行**恰好**在 $145,146,147$ 三处失效，最早从 148 起永久成立。此时 $58\le a\le147$ 的整段满足 $F(a)=271-a$，因此

$$
E_-(144)=-1693,\quad E_-(145)=-1669,\quad
E_-(146)=-1645,\quad E_-(147)=-1621.
$$

这也解释了为什么取等集合中要包括门槛以前的 144。见[参数 6 的特例](IMark/Research/FifthStairRates23Six.lean)和[精确常数定理](IMark/Research/FifthStairRates23Sharp.lean)。

## 证明要点

1. 若某段 $a+F(a)=H$，上侧偏差为 $q_+H-(p_++q_+)a$，下侧偏差为 $(p_-+q_-)a-q_-H$。所以只需对上侧比较各段首项，对下侧比较各段末项。
2. 代入四个标记，利用 $(d-1)A_h=(d+2)R_h-3d$ 消去 $A_h$。当 $d\ge11$ 时写 $d=11+k$。例如上侧在 $X_h+1$ 处距最优值还差 $(3k^2+40k+85)R_h+3d(p_++q_+)>0$。其余严格差值同样可以写成正项之和。见[多项式恒等式](IMark/Research/FifthStairRates23Polynomials.lean)与[取等位置的双向证明](IMark/Research/FifthStairRates23Large.lean)。
3. 每行的长期常数都在无界的起点集合上取到。若把上斜率调小或把下斜率调大，这些点的偏差会无界增长。即使允许忽略任意长的有限前缀，也没有固定加法常数能补偿。[判别定理](IMark/Research/FifthStairRates23Test.lean) 对任意候选有理斜率同时证明了必要性与充分性。

### 约分

当 $d\ge11$ 时，[约分因子](IMark/Research/FifthStairRates23Factors.lean) 分别为

$$
g_+=\gcd(48,7d-4),\qquad g_-=\gcd(6,5d-2).
$$

这是因为 $49p_+=(21d-37)q_++48$，而 $5p_-+6=2q_-$。取等点保证各端的全局与长期常数都能被相应因子整除。分子、分母与带符号常数同时除以该因子，取等集合和最早门槛保持不变。例如 $d=16$ 时，既约上斜率为 $55/9$，常数为 $11577$。既约下斜率为 $5/13$，常数为 $-2387$。

## Lean 入口与复核

[总入口](IMark/Research/FifthStairRates23.lean) 位于 `IMark.Driven.Fifth.Stair.Second`。`rates` 合并可执行公式、上下斜率及[全部取等条件](IMark/Research/FifthStairRates23Marks.lean)。`Sharp.least` 判定任意整数常数是否足够。`reduced_upper`、`reduced_lower` 给出既约分数下的同一结论。

从仓库根目录运行下列命令。九个模块均已独立重放，52 个公开定理只使用 Lean 标准公理的子集。

~~~powershell
lake build IMark.Research.FifthStairRates23
foreach ($m in @('FifthStairRates23', 'FifthStairRates23Blocks', 'FifthStairRates23Factors', 'FifthStairRates23Large', 'FifthStairRates23Marks', 'FifthStairRates23Polynomials', 'FifthStairRates23Sharp', 'FifthStairRates23Six', 'FifthStairRates23Test')) {
  lake env leanchecker "IMark.Research.$m" --verbose
  if ($LASTEXITCODE -ne 0) { throw $m }
}
~~~

在 Lean 中可以直接查值。

~~~lean
import IMark.Research.FifthStairRates23
open IMark.Driven.Fifth.Stair.Second

#eval lookup 6 147                         -- 124
#eval lookup 6 148                         -- 195
#eval upScore 11 (lookup 11) 757           -- 45679
#eval downScore 11 (lookup 11) 547         -- -6762
#eval reducedTop 16 (lookup 16) 1662       -- 11577
#eval reducedBottom 16 (lookup 16) 1197    -- -2387
~~~
