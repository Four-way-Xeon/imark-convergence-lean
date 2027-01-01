# 星号两局的投影权重，一个比特能说明什么？

[首页](README.md) · [两局现状](STARS.md) · [单比特定理](IMark/Research/RayWeightBit.lean) · [候选自动机判定器](IMark/Research/RayWeightVerdict.lean)

固定 [Table 1](https://arxiv.org/abs/2503.23196) 的任一星号游戏，减数为 $(u,v)=(1,4)$ 或 $(2,3)$，精确除数为 2 和 3。写 $G(n)$ 为真实博弈值，$Z(n)=[G(n)=0]$。下文的自动序列指一台固定大小的有限状态机从高到低读入堆数的标准 $b$ 进制数字，最后输出所需的值。进制 $b\ge2$ 固定。

**主要结论是一个等价定理。** 能自动判断投影权重是奇数还是偶数，当且仅当能自动读出全部权重，也当且仅当胜负自动且逐点收敛。它目前没有判定两个星号游戏是否有统一收敛上界。

## 权重是什么

从 $n$ 沿步长 5 向前找最近的偶数、最近的 3 的倍数，再各自除以对应的除数。没有足够大的非负项时，差按 0 截断。记

$$
r_2=n\bmod 2,\qquad r_3=2n\bmod 3,\qquad
q_j=\frac{\max(0,n-5r_j)}{j}.
$$

[投影权重](IMark/Research/OffsetGrid.lean) 在必败位置为 0，其余位置满足

$$
W(n)=1+\min\{2W(q_2)+r_2,\ 3W(q_3)+r_3\}.
$$

非零权重衡量沿步长 5 传播时，从两个较小位置投影来的障碍有多远。若某个合法除法直接到达真零点，必有 $W(n)=1$。统一收敛上界蕴含权重有界。反向是否成立仍待证明。

## 任意固定模数

任选一个整数 $m\ge2$，无需让它和进制互素。下列五条等价，见 [single_bit_iff、residue_iff、divisibility_iff](IMark/Research/RayWeightBit.lean) 与 [automatic_iff](IMark/Research/RayWeightClass.lean)。主要命名空间为 `IMark.Long.OffsetGrid.WeightPrefix`。

1. 自动判断 $m\mid W(n)$。
2. 自动判断 $W(n)\bmod m=1$。
3. 自动读出 $W(n)\bmod m$。
4. 自动读出 $W(n)$。
5. 自动判断真实胜负 $Z(n)$，且每个固定起点的合法猜测都会最终一致。

更一般地，若 $f(0)\ne f(1)$ 且 $f$ 从某处起周期重复，[colour_iff](IMark/Research/RayWeightBit.lean) 给出完整判据。$f(W(n))$ 自动恰好需要胜负自动，同时满足以下两者之一，即逐点收敛，或 $f$ 最终为常数。例如判断 $W=1$ 只要求胜负自动，而判断 $W\bmod 3=1$ 还要求逐点收敛。

### 证明要点

* **恢复胜负。** 若 $n\ge v$，那么 $Z(n)$ 当且仅当 $f(W(n))=f(0)$ 且 $Z(n-u),Z(n-v)$ 都假。这个颜色排除了除法到零的可能，剩下的只需记住最近 $v$ 个胜负位。[顺序有限记忆处理](IMark/Research/RaySequential.lean) 和 [recover](IMark/Research/RayWeightRecover.lean) 把这个递推变成自动机。
* **从一个比特得到全局有界性。** [bounded_of_divisibility](IMark/Research/RayWeightObservation.lean) 排除整除位自动且权重无界的组合。若逐点收敛成立，有限状态识别出的某类非零标记会在某个固定前缀下保持有界间隔。任意高的权重经有限个 $2^i3^j$ 投影，却能在每个前缀下制造任意长的无标记区间。若逐点收敛失败，[WeightColour.single_residue](IMark/Research/RayWeightColour.lean) 直接排除任意一个余数的指示位自动性。
* **充分性。** [bounded_of_outcomes](IMark/Research/RayWeightObservation.lean) 证明胜负自动且逐点收敛保证一个全局权重上界。[truncated](IMark/Research/RayWeightTruncate.lean) 将胜负机转成每个固定截断 $\min(W,K)$ 的自动机。取 $K$ 为这个上界就恢复了全部权重。

## 一台候选胜负机的两个答案

[Candidate.convergence](IMark/Research/RayWeightVerdict.lean) 的输入是候选数字机和有限验证上限 $L$。候选机需正确处理前导零，并以输出为零表示必败。拒绝时得到 `none`，可能要换机器，也可能只需更大的 $L$。接受时得到 `some (point,uniform)`。首位判定逐点收敛，次位判定是否有统一上界。

首位的额外计算让 $M$ 状态的机器同时跟踪模 5 余数，得到 $5M$ 个状态。[infiniteTest](IMark/Research/RayInfinite.lean) 检查能否从某个可达状态再走 $5M$ 位后接受。重复状态产生可延长的循环，故这等价于有任意大的必败 5 倍数。若首位为假，所有这样的堆数都小于 $b^{5M}$。图算法无需依次读到这个位置。此处只计算逐点测试的额外开销。

[certificate_iff 及其推论](IMark/Research/RayWeightCertificate.lean) 还刻画了固定进制下什么时候**存在**能通过验证的证书。

| 输出 | 存在这样的证书的充要条件 |
|---|---|
| `(false,false)` | 逐点收敛失败，且 $b$ 是 3 的正整数幂 |
| `(true,false)` | 权重自动且没有统一上界 |
| `(true,true)` | 胜负自动且有统一上界 |
| `(false,true)` | 不可能 |

这里没有给出两个星号游戏的实际候选机器。对一般有限减数和除数的判定器，见[另一份说明](RAY-POINTWISE.md)。

## 预测完整分值时的约束

若 $N$ 状态的自动机能准确读出 $f(G(n))$ 且 $f(1)\ne f(2)$，取 $q=275bN+1$、$S=2q^2+54q$，则每个 $n$ 都有

$$
W(n)<20\,000\,000\,S^2.
$$

这适用于完整分值、分值奇偶性、是否恰为 1 等输出，见 [weight_lt](IMark/Research/RayWeightSeparation.lean)。如果逐点失败，固定进制与状态数后，存在两个共同常数 $A,C$。每台这样的预测机和每个 $y\ge A$，都在 $(y,y+C]$ 中某个 5 的倍数上预测错误，见 [frequent](IMark/Research/RayWeightFrequent.lean)。

## 单独复核

从仓库根目录的 PowerShell 7 运行，依赖仅为 [Lean 指定版本及标准库](VERIFY.md)。

```powershell
lake build IMark.Research.RayWeightCertificate IMark.Research.RayWeightFrequent
lake env leanchecker IMark.Research.RayWeightBit
lake env leanchecker IMark.Research.RayWeightCertificate
lake env leanchecker IMark.Research.RayWeightFrequent
```
