# 两颗星的反向序列，如何从边缘判断内部

[反向阵列](INVERSE.md) · [第一局](IMark/Research/InverseTail14Frame.lean) · [第二局](IMark/Research/InverseTailFrame.lean) · [证书检查器](IMark/Research/InverseTailCheck.lean) · [复核](VERIFY.md)

两局的减法步长分别是 $(u,v)=(1,4),(2,3)$，都允许整除时除以 2 或 3。令 $G(h)$ 为堆数 $h$ 的真实分值。$G(h)=0$ 表示先手必败。

**已证明一个无限传播定理和一个等价的方框判据。** 判据一旦满足，就能排除统一收敛界。是否存在任意大的合格方框仍未确定，因此原论文的两道星号问题仍然开放。

## 先在真实游戏中读出定理

下文的定理对两局分别成立。每次固定一局，用表中对应的起始偏移 $H$、放大上限 $A$ 和余数集 $D$。

| 减法 | $H$ | $A$ | $D$，允许的模 30 余数 | 简写 |
|---|---:|---:|---|---|
| 1、4 | 7 | 9 | 7、12、17、22、27 | 除以 5 余 2，除以 30 不余 2 |
| 2、3 | 11 | 6 | 1、6、11、16、21 | 除以 5 余 1，除以 30 不余 26 |

记 $C_{ij}=5q\,2^{n+i}3^{n+j}$，其中 $q>0$，指数在本节涉及的范围内为正。写 $\ell=\lfloor\log_2N\rfloor$。

[第一局](IMark/Research/InverseTail14.lean)和[第二局](IMark/Research/InverseTail23.lean)的 `actual_band` 定理对所有 $N\ge145$、$n\ge7\ell+14$ 给出下述蕴含。若 $G(5\cdot6^nq-5)=0$，则有整数 $i,j,t$ 同时满足

$$
\begin{gathered}
|i|,|j|\le6\ell+9,\qquad N<t\le AN,\\
t\bmod30\in D,\\
t<C_{ij},\qquad G(C_{ij}-t)=0.
\end{gathered}
$$

也就是说，中心左边第 5 格必败时，可以在某个中心左边找到偏移更大的必败位置。定理没有要求这个中心与起点不同。当 $N$ 翻倍时，需要检查的指数半径只增加 6。这里 $n$ 的前提也随 $N$ 增长，不能固定一个有限堆数后令 $N$ 任意大。

## 为什么会向远处传播

在反向阵列中，$X_{ij}(t)=1$ 表示中心左侧第 $t$ 格必败。对每个 $i,j\in\mathbb Z$ 和 $t\ge0$，要求

$$
X_{ij}(t)=\neg\big(
X_{ij}(t+u)\lor X_{ij}(t+v)
\lor[2\mid t]X_{i-1,j}(t/2)
\lor[3\mid t]X_{i,j-1}(t/3)
\big).
$$

只要 $t\ge H$、$t\bmod30\in D$ 且 $X_{ij}(t)=1$，就称 $(i,j,t)$ 为标记。前两步由[第一局 20 组](IMark/Research/InverseTail14Book.lean)和[第二局 13 组](IMark/Research/InverseTail23Book.lean)证书证明。

1. `begin_chain`。若 $X_{ij}(5)=1$，两指数各移动至多 3 格就能在 $H\le t\le145$ 找到一个标记。
2. `advance`。每个标记都能走到另一个标记 $(i',j',t')$，满足
   $$
   |i'-i|,|j'-j|\le2,\quad
   2i'+3j'>2i+3j,\quad
   \tfrac43t\le t'\le At.
   $$
3. `directed_band`。连续三步至少放大两倍，因为 $4^3>2\cdot3^3$。从第一个标记到首次越过 $N$，至多需要 $3(\ell+1)$ 步。首次越过时偏移至多 $AN$，两指数各移动至多 $3+6(\ell+1)$ 格。与此同时，加权指标 $2i+3j$ 每步至少增加 1。
4. `directed_band_local` 和 `actual_patch`。只用两指数各距起点至多 $6\ell+12$、偏移至多 $AN+45$ 的位置上的递推，已经足够完成上述推理。真实样本满足这些局部规则，得到第一节的无条件蕴含。

证书检查时用 $t=mk+r$，$k$ 是任意自然数。两局各有一份起始证书。其余证书的参数如下。

| 减法 | $m$ | $r$ |
|---|---:|---|
| 1、4 | 90 | 22、27、37、42、47、52、57、67、72、82、87 |
| 1、4 | 180 | 7、12、17、77、97、102、107、167 |
| 2、3 | 30 | 21、36 |
| 2、3 | 60 | 16、31、41、46 |
| 2、3 | 180 | 11、61、71、121、131、181 |

每条前提涉及一个仿射位置 $ak+b$。检查器验证能用哪些减法、除法以及所用更新是否在允许范围内。外部求解器提供推理提示，Lean 内核独立检查原始前提、每条推理、全部余数覆盖和最后的归纳。

## 普通尾何时可能出现

记普通排列为 $P(t)=[t\bmod5\in\{u,v\}]$。对任意满足递推的反向阵列，下列条件等价。

- 每行 $X_{ij}(5)=0$。
- 存在 $T$，所有行和 $t\ge T$ 都有 $X_{ij}(t)=P(t)$。
- 固定任意 $N\ge145$，所有行在 $N<t\le AN$ 中都没有标记。
- 存在整数 $L$ 和自然数 $T$，所有满足 $2i+3j\ge L$ 的行在 $t>T$ 处都没有标记。

两局各自的 `gap_iff`、`tail_iff`、`upper_iff` 证明上述等价关系。由[第五偏移分类](IMark/Research/InverseQuietClass.lean)，只要符合上述条件，第一局所有行从 $t=0$ 起就完全普通。第二局所有行从 $t=4$ 起完全普通，偏移 0 到 3 还须遵守分类中的相容性条件。

## 只检查方框外沿

令 $R$ 为非负整数，$T_R=145\cdot A^{10R+1}$。检查的行恰为

$$
R<\max(|i|,|j|)\le R+2.
$$

共有 $16R+24$ 行。若这些行在 $H\le t\le T_R$ 全无标记，则所有满足 $\max(|i|,|j|)+3\le R$ 的行都有 $X_{ij}(5)=0$。证明中若有一处相反，第一步可在方框内找到标记。框内 $2i+3j$ 介于 $-5R$ 和 $5R$，严格增长的路径在 $10R+1$ 步内必出框。每次最多跨两行，出框时一定经过检查范围，且偏移不会超过 $T_R$。这是 `edge_local` 的反证法。

[第一局](IMark/Research/InverseTail14Frame.lean)和[第二局](IMark/Research/InverseTailFrame.lean)的 `frames_iff` 和 `late_iff` 进一步证明下列三件事等价。

1. 存在任意大的 $R$，可选择 $n\ge7\lfloor\log_2T_R\rfloor+14$ 和 $q>0$，使真实游戏在上述外沿和偏移范围内全无标记。
2. 每行都等于 $P$ 的标准阵列真实可实现。具体含义由[同时匹配有限盒子的定义](IMark/Research/InverseGrid.lean)给出。
3. 有某份真实可实现的阵列，存在任意大的 $R$，使上述外沿每行从某处起再无标记。每一行可以自行选择起始偏移。

其中第 3 条先用[共同平移](IMark/Research/InverseQuietShift.lean)把各行的起点移走。平移量在固定行上最终都被 30 整除，故保留标记的余数限制。再用外沿反证和标准阵列的可实现性定理。任一条件都推出原游戏没有统一上界。没有断言缺少统一上界必须由这种机制产生。外沿行数虽随 $R$ 线性增长，每行的检查长度仍随 $R$ 指数增长。

## 复核

在仓库根目录、已配置项目指定 Lean 版本的 PowerShell 7 中运行以下命令。最后两条重建证书的命令使用 Node.js 22 以上和 CaDiCaL 3.0.1。第一局脚本只读比对 20 组共 3,161 条记录和 16,882 条提示，第二局脚本只读比对 13 组共 1,068 条记录和 4,020 条提示。

```powershell
lake build IMark.Research.InverseTail14Frame IMark.Research.InverseTailFrame
lake env leanchecker IMark.Research.InverseTailCheck IMark.Research.InverseTail14Book IMark.Research.InverseTail14 IMark.Research.InverseTail14Frame --verbose
lake env leanchecker IMark.Research.InverseTail23Book IMark.Research.InverseTail23 IMark.Research.InverseTailFrame --verbose
lake env node .\scripts\reproduce-inverse-tail14.mjs --stats
lake env node .\scripts\reproduce-inverse-tail.mjs --stats
```
