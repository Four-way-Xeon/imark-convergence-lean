# 第一类阶梯的精确等待与最优斜率

入口为 `IMark.Research.FifthStairRates14`，命名空间为 `IMark.Driven.Fifth.Stair.First`。假设 $d\ge6$ 且 $F$ 满足 `Formula14 d F`。临界线附近的空隙定理另用 $d\equiv1\pmod5$。[精确游戏定理](IMark/Research/FifthStairGame.lean)已经证明真实游戏在该同余条件下满足这个公式。见[完整推导](STAIRS.md)。这里研究的是单个除数的参数族，不能直接判定除数为 $\{2,3\}$ 的两颗星。

## 查询任意起点

取 $A=6d+6$、$B=5d+4$，两列标记为

$$
X_h=\frac{(2d-1)d^{h+2}-d}{d-1},\qquad
Y_h=\frac{(5d-4)d^{h+2}-d}{d-1}.
$$

它们按 $X_h<Y_h<X_{h+1}$ 交错排列。若 $a+A\le X_0$，则 $F(a)=X_0+1-a$。否则找到相邻标记 $l<a+A\le r$。当 $a+B\le l$ 时取 $F(a)=r-2-a$，其余取 $r+1-a$。`lookup d a` 每次将两个标记同时更新为原值加一再乘以 $d$，直到定位起点。`lookup_eq` 证明它给出正确答案。

## 任意尾段上的最佳直线

令 $p=(d-1)(2d-4)$，$q=5d-4$，$C=12d^3+6d^2-19d+8$。任意指定 $T\ge0$ 后，在所有 $a\ge T$ 中都有下表，取 $T=0$ 就得到全局结论。

| 最优斜率 | 精确界 | 全部取等起点，另须 $a\ge T$ |
| --- | --- | --- |
| 上端 $p/q$ | $qF(a)-pa\le C$ | $a=Y_h-6d-5$ |
| 下端 $0$ | $F(a)\ge6d+7$ | $a=X_h-6d-6$ 或 $a=Y_h-6d-6$ |

两项最优值在任意远处的相邻起点连续取到。分数和上端常数可同时除以 $g=\gcd(12,d+4)$，约分后的三项分别是 `num`、`den`、`constant`。下端若写成 $0\le F(a)+L$，最小有符号常数为 $-(6d+7)$。`Joint.Lower` 还要求反方向无穷多次接近，所以分母取 1 时最小非负双向误差是 $6d+7$。

`optimal_constants`、`top_iff`、`bottom_iff` 给出上述结论。`eventual_upper_iff` 和 `eventual_lower_iff` 判定任意有理斜率和任意整数常数能否在充分晚的起点成立。

## 斜率区间与临界线空隙

`near_iff` 证明，对 $v>0$，能在任意远处使 $|vF(a)-ua|$ 保持有界，当且仅当 $0\le u/v\le p/q$。对其中的正斜率，每个足够高的层都可取

$$
a=\left\lfloor\frac{v(X_{h+1}+1)}{u+v}\right\rfloor.
$$

此时 $vF(a)-ua$ 正好等于分子除以 $u+v$ 的余数，下一格的误差严格为负。见 `sample_errors`。

额外假设 $d\equiv1\pmod5$。写 $e=2d-4$、$r=p+q$。误差 $qF(a)-pa$ 永不等于零，且落在开区间 $(e-r,e)$ 内的情况只有 $d=6$ 时的起点 74 和 443，误差分别是 $-22$、$-40$。误差恰为 $e$ 的起点是 $5d+1$ 和全部 $Y_h+1$，下一格恰为 $e-r$，反之也成立。见 `gap_iff`、`critical_never`、`gap_above_iff`、`gap_below_iff`。

因此 $d=6$ 时有 $13F(a)\le20a+1351$，最低等待为 43。使用约分前的误差 $26F(a)-40a$，从下方靠近零的最近距离在 $T\le74$、$75\le T\le443$、$T\ge444$ 三种尾段分别为 22、40、58。见 `negative_gap` 和 `nearest_below_iff`。

## 复核

在项目根目录的 PowerShell 7 运行以下命令。独立脚本对 $d=6,11,\ldots,51$ 各检查起点 0 至 20,000，直接从真实分值和全部合法记忆反向计算合并时间。有限比较用于交叉检查，无限范围结论由 Lean 证明。

```powershell
lake build IMark.Research.FifthStairRates14
lake env leanchecker IMark.Research.FifthStairRates14
lake env lean Audit.lean
node .\scripts\replay-fifth-stairs.mjs
```
