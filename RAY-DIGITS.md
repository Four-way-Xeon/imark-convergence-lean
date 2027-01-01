# 28 个状态能读出胜负，却读不出完整分值

[首页](README.md) · [分类定理](IMark/Research/RaySixClass.lean) · [收敛性质](SEPARATION.md) · [复算状态表](scripts/replay-ray-digits.mjs)

在精确除法为 2 或 3 的 i-Mark 中，令减数为 $A,5A$，其中 $A=3^k$，$k\ge1$。写 $G_A(n)$ 为真实博弈值。若 $G_A(n)=0$，当前位置必败。

称一个序列是 **$b$ 进制自动序列**，若一台固定大小的有限状态机能从最高位开始读入正整数 $n$ 的标准 $b$ 进制表示，并在末尾给出该项。以下结论适用于每个整数 $b\ge2$。Lean 的命名空间是 `IMark.Long.SixWaves.Digits`。

| 要求输出的内容 | $A=3$ | $A=9,27,81,\ldots$ |
|---|---|---|
| 胜负 | 恰好允许 $b=6,36,216,\ldots$ | 无可用进制 |
| 完整的 $G_A(n)$ | 无可用进制 | 无可用进制 |

见 [classification、bits 与 full](IMark/Research/RaySixClass.lean)。甚至分别判断 $G_A(n)=0$ 和 $G_A(n)=1$ 的两台机器，也找不到共同的进制。

## 有限表如何证明无限序列

对 $A=3$，六进制正整数输入恰需 **28 个状态**。实现中额外使用编号 0 处理空前缀。对正整数，首位从 1 到 5 中选，读完首位即进入 28 个正状态，此后不再回到编号 0。[machine、automatic 和 minimal](IMark/Research/RaySixDigits.lean) 证明了上界和下界。

[状态表](IMark/Research/RaySixMachine.lean) 本身只记录按数字更新的方法。为了核对减法和除法，还要记住 $n,n-1,n-2,n-3$ 的状态、向下取整的一半与三分之一的状态、末位和小数值保护项。负下标按 0 处理，保护项使越界减法不能成为选项。

[证书](IMark/Research/RaySixBook.lean) 有 349 条这样的记录。Lean 内核检查每条记录追加六种数字后，所得记录仍在表中，且输出满足实际胜负递推。由零记录开始归纳覆盖所有输入，再用游戏递推的唯一性得到真实胜负。另一方面，28 个正前缀中任意两个，都有下列九个六进制后缀之一能区分它们。

$$
\varepsilon,\quad 0,\quad 30,\quad 3,\quad 10,\quad 20,\quad 13,\quad 43,\quad 030.
$$

这里 $\varepsilon$ 为空串，最后一个后缀包含开头的零。不同前缀若已进入同一状态，那么追加同一后缀后的输出必须相同，由此得到 28 的下界。

## 两个位置认出 6 的幂

当 $k$ 为奇数时，对每个 $n>0$ 都有

$$
\bigl(G_A(A(12n+2))\ne0\ \land\ G_A(A(12n+4))=0\bigr)
\quad\Longleftrightarrow\quad
n+1=6^j\text{，其中 }j\ge1.
$$

例如 $A=3,n=5$ 时，186 必胜，192 必败。对 $A=3$，两个测试正好是在 $n$ 后面追加六进制的 10 和 20。状态表中只有编号 5 同时满足这两个测试，而编号 5 恰在正输入的每一位都是 5 时到达。[scaled_sample](IMark/Research/RaySixBases.lean) 通过[奇数次幂的投影](IMark/Research/SixWavesPower.lean) 将结论传到整个奇数次幂族。

如果胜负可以用 $b$ 进制自动识别，固定倍数和固定平移的取样也可以。因此 6 的幂能被同一进制识别。[base](IMark/Research/RaySixPowers.lean) 的证明从一个足够大的 6 的幂 $n$ 中删掉一段使状态重复的数字。缩短后的 $z$ 仍是 6 的幂，所以 $z\mid n$。乘回删去位数所对应的 $b^r$ 后，两数的差严格小于 $z$，而且被 $z$ 整除，故 $b^rz=n$。于是 $b$ 只能是 6 的幂。反向只需把六进制数字固定长度分组。

## 为什么其他层会排除这些进制

[Alternates.base](IMark/Research/RayPrimeDigits.lean) 是一个独立的有限状态障碍。令 $p,q$ 按任一顺序取 2 和 3。若一个判断在所有充分大、与 6 互素的数上相同，并在所有充分大、不能被 $q$ 整除的数乘以 $p$ 时翻转，则任何可用进制都必须是 $p$ 的幂。证明找两个进入相同状态的前缀，追加相同后缀，让两数中 $p$ 因子的重数恰差 1。

* 对完整分值，在足够大的 $3\nmid n$ 上，$G_A(2n)$ 在 $G_A(n)=1$ 时为 2，在其他情况下为 1。任何能区分 1 与 2 的自动输出都迫使 $b$ 是 2 的幂。
* 当 $9\mid A$ 时，充分大的 $3\nmid n$ 上，$G_A(3n)=0$ 这个判断在 $n$ 加倍时翻转。单读胜负也迫使 $b$ 是 2 的幂。
* 当 $k$ 为偶数，充分大的奇数 $n$ 上，$G_A(An)=0$ 在 $n$ 乘 3 时翻转，故 $b$ 必须是 3 的幂。奇数 $k$ 则由前面的两点判据迫使 $b$ 是 6 的幂。两种情况都与只允许 2 的幂矛盾。

前两条见 [RayPrimeLayers](IMark/Research/RayPrimeLayers.lean)，还适用于一切奇数减数 $0<u<v$，其中 $3\mid u,v$、$u\equiv v\pmod4$、$v\ge3u$。第二条另要求 $9\mid u,v$。

## 单独复核

在仓库根目录的 PowerShell 7 中使用 [Lean 指定版本和标准库](VERIFY.md)。

```powershell
lake build IMark.Research.RaySixClass
lake env leanchecker IMark.Research.RaySixClass
```

可选的 `node .\scripts\replay-ray-digits.mjs` 使用 Node.js 22 或更高版本，从游戏规则和九个后缀重新生成表，逐项核对压缩数据并显示转移。脚本的有限计算用于复算，Lean 归纳证明适用于所有输入。
