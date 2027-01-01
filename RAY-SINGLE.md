# 只减 1 或 2，除数只有一个时会收敛吗？

[首页](README.md) · [Lean 分类定理](IMark/Research/RayOneClass.lean) · [精确时间](IMark/Research/RayOneExact.lean) · [独立复算](scripts/replay-ray-single.mjs)

游戏允许减 1、减 2，或在能整除且堆数为正时除以 $d$。取任意整数 $d\ge 2$。从位置 $a$ 开始猜前两项，猜测值介于 0 与该位置的合法选项数之间。此后用自己的两个减法前项和真实的除法前项，取其中缺失的最小非负整数。这是 [Nivasch 与 Rubinstein 的收敛定义](https://arxiv.org/abs/2503.23196)。

**任何单除数都没有统一收敛上界。** 每个起点能否最终追上真实数值，恰由 $d$ 模 3 的余数决定。[all_divisors 与 persistent_iff](IMark/Research/RayOneClass.lean) 给出完整分类。

| 除数 | 每个起点最终一致 | 有统一上界 | 更具体的结论 |
|---|---|---|---|
| $4,7,10,\ldots$ | 是 | 否 | 在无穷多个起点有精确的线性等待公式 |
| $2,3,5,6,8,9,\ldots$ | 否 | 否 | 每个足够晚的起点都有两条合法轨迹，在往后每一对连续位置中至少一处不同 |

## 收敛但越来越慢的情形

设 $d\equiv 1\pmod 3$，取 $h\ge3$ 和 $P=d^h$，从 $a=P-2$ 开始。所有合法猜测从 $a+T$ 起一致，且这个时间不能提前，具体为

$$
T=2P+\frac{P-d}{d-1}+3.
$$

在 $a+T-1$ 处，有两组只用 0 与 1 的初猜，分别给出 2 和 3。这说明仅仅观察最后一个位置是否必败，会看漏这一次分歧。真实序列本身也是合法轨迹，所以共同的后缀就是正确答案。

| $d$ | $h$ | 起点 $a$ | 等待 $T$ | 最后分歧 | 从这里起一致 |
|---:|---:|---:|---:|---:|---:|
| 4 | 3 | 62 | 151 | 212 | 213 |
| 4 | 4 | 254 | 599 | 852 | 853 |
| 7 | 3 | 341 | 745 | 1085 | 1086 |
| 10 | 3 | 998 | 2113 | 3110 | 3111 |

对任意起点 $a$，凡 $3m\ge10\max(d^3,d(a+2))$，所有合法猜测在位置 $m$ 一致。这是绝对位置的上界。Lean 中取 $d=4+3k$、$h=i+1$，命名空间是 `IMark.Driven.OneModThree`。精确结论见 `exact_time` 和 `time_eq`，任意起点见 `linear`，三条性质合在 `separation` 中。

### 推理过程

1. [Friman 与 Nivasch 的定理 1](https://arxiv.org/pdf/2007.00721#page=3) 已给出这类真值的分段公式。这里用 [12 个状态](IMark/Research/RayOneLetters.lean) 从高位到低位读取 $d$ 进制堆数。[correct](IMark/Research/RayOneValues.lean) 直接验证输出满足游戏递推，得到完整博弈值的自动机。
2. 两个最近猜测都在 0 到 3 之间，故有 16 个可能的输入状态。对正整数 $n$，区块 $[dn,d(n+1))$ 只有第一步允许除法。把区块看成作用于这 16 个输入的函数。子区块依次接起来，得到高一层的函数。
3. [六张表](IMark/Research/RayOneFrames.lean) 覆盖所有 $d$ 和所有高度。每行子状态先有四项，再重复一个三项片段。分别检查长度 4、7、10，后两次的函数相同，因此再重复任意次也一样。到宽度 $d^3$ 时，各除数的表已经一致，此后每三层重复。[aligned_effect](IMark/Research/RayOneBlocks.lean) 把表和游戏逐步更新联系起来。
4. 读完 $[P,2P)$ 和 $[2P,3P)$ 后只剩两个状态。进入下一个区块时，跳过第一个子区块，继续考察第二个。两条轨迹依然不同。递归下降共跳过 $d^{h-1}+\cdots+d$ 个位置。最后三次更新给出一处不同和两处相同，见 [last 与 complete](IMark/Research/RayOneFront.lean)。[exact_time](IMark/Research/RayOneExact.lean) 还检查了实现下界的两组初猜合法。

## 其余除数与多除数推广

令减数为 $1,\ldots,t-1$，$t\ge2$，除数集合 $D$ 非空且每个除数都不等于模 $t$ 的 1。写 $d=\min D$。[Sopena 的定理 4](https://arxiv.org/pdf/1509.04199#page=6) 给出单除数的必败位置。[zeros](IMark/Research/RayOneInterval.lean) 证明同一公式适用于整个 $D$。

$$
G(n)=0\quad\Longleftrightarrow\quad
(n<dt\ \land\ n\equiv0\pmod t)\ \lor\
(n\ge dt\ \land\ n\equiv1\pmod t).
$$

若 $D$ 还缺一个余数 $r\ne1$，在足够晚的初始窗口中把模 $t$ 余 $r$ 的位置填 0，其余填 1。之后除法到达真零点只可能发生在除数出现过的余数上。减法又恰好覆盖其他各个余数，故余 $r$ 的猜测一直是 0，真值却一直非零。见 [permanent 与 no_pointwise](IMark/Research/RayOneMissing.lean)。当 $t=3$ 且只有一个除数时，这就覆盖了 $d\not\equiv1\pmod3$ 的全部情形。

## 单独复核

在仓库根目录的 PowerShell 7 中运行以下命令。只需 [Lean 指定版本及标准库](VERIFY.md)。

```powershell
lake build IMark.Research.RayOneClass
lake env leanchecker IMark.Research.RayOneClass
```

有 Node.js 22 或更高版本时，还可运行 `node .\scripts\replay-ray-single.mjs`。它从游戏规则直接复算 16 组小例子，每组检查全部九个合法初猜。任意高度的证明由 Lean 归纳完成。
