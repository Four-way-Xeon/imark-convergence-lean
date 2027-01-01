# 第二局的 392606 条互不合并的路径

[首页](README.md) · [尾部目录](CATALOG.md) · [大窗口](RAYS.md) · [证明入口](IMark/Research/Branch23LowResult.lean)

只讨论减法和除法均取 2、3 的原游戏。记 $Z(x)$ 表示局面 $x$ 的分值为零，也就是先手必败。若 $Z(180q-1)$ 或 $Z(180q+1)$，就称编号 $q$ **命中**。令

$$K=2^{62}3^{92},\qquad A=K-76699.$$

**无条件结论。** 每个达到下表门槛的整数 $N$ 在 $[N,36N)$ 内都有至少相应数量的命中编号。同一行的所有窗口可以共用一份两两不同的编码清单。

| $N$ 的下限 | 不同命中编号数的下限 | 取样位置 |
|---|---:|---|
| $K+54170$ | 130870 | $30q-1$ |
| $72(3A+392609)$ | 392606 | $10m-1$ |

**如果逐点收敛失败**，描述充分晚胜负的[有限标签目录](CATALOG.md)至少含 392606 个不同的标签，其中至少 392605 个严格大于 $4\cdot10^{57}$。这两个下界都是有限数，不能据此判定逐点收敛或统一收敛。

## 从一个命中走向下一个

记 $L(x)=Z(x-1)$，$R(x)=Z(x+1)$，$U(x)=L(x)\lor R(x)$。对正整数 $q$，我们证明了两条传递规律。

1. $L(30q)$ 推出 $U(180q)$。直接在中心 $180q$ 处必败也能推出 $U(180q)$。
2. 若 $U(180q)$，则下面六个编号中至少一个命中。

$$2q,\quad 3q,\quad 6q,\quad 18q-1,\quad 36q-1,\quad 18q+1.$$

第一条来自更一般的事实。若 $x$ 是 6 的正倍数且 $L(x)$ 成立，则 $U(6x)$ 成立。假如 $6x$ 两侧都获胜，从减法规则可以推出 $6x-2$ 和 $6x-3$ 都必败。这排除了 $L(3x)$。另一方面，$x-1$ 必败使 $3x-3$ 和 $2x-2$ 都获胜，因而 $3x-4$ 必败，$6x-8$ 获胜。又因 $6x-3$ 必败，$6x-6$ 获胜。检查 $6x-6$ 的所有后继，剩下的必败后继只能是 $6x-9$。这使 $6x-7$ 获胜，再检查 $6x-4$ 就发现它必败，和 $6x-2$ 必败矛盾。

第二条令 $x=180q$。左邻命中时直接用上面的事实。右邻命中时，[局部证书](IMark/Research/Branch23Proof.lean)证明下列七项至少有一项成立。

$$R(2x),\quad R(3x),\quad L(6x),\quad R(6x),\quad L(3x-30),\quad L(6x-30),\quad L(6x+60).$$

其中 $3x-30=30(18q-1)$ 和 $6x-30=30(36q-1)$ 适用第一条。最后一项给出 $U(3(6x+60))$，因为两侧都获胜会迫使 $3(6x+60)-3$ 必败，而这个位置能除以 3 到达已知的必败点。七项合并得到六个编号。证书的自变量是任意自然数 $k$，取 $q=k+1$ 覆盖所有正编号。

## 怎样保证路径不会合并

选择一个固定的下限 $A$。对正整数 $n$，编码 $c_A(n)$ 的计算过程如下。

1. 去掉所有 2 和 3 的因子。
2. 若剩下的整数 $m\ge18A-1$ 且模 18 余 17，用 $(m+1)/18$ 回到第一步。若 $m\ge18A-1$ 且模 18 余 1，用 $(m-1)/18$ 回到第一步。
3. 其余情形返回 $m$。对零定义 $c_A(0)=0$。

输入每次都减小。若 $q\ge A$ 且 $q>0$，六个后继的编码都等于 $c_A(q)$。特别地，$36q-1$ 先还原成 $2q$，再去掉 2 的因子。每一步编号至少翻倍、至多乘 36。从任意 $A\le q\le N$ 的正命中编号出发，在第一次达到 $N$ 时就得到 $[N,36N)$ 内的同编码命中。这说明任何两个初始编码不同的样本都不可能合并。

若存在失败目录，则在充分晚的窗口中，按目录公式，每个命中的 $t$ 都有一个标签 $r$ 使 $2t=3^j r$ 或 $t=3^j r$。这两种情形均给出 $c_A(t)=c_A(r)$。所以不同的初始编码需要不同的目录标签。

## 为什么能一次取 130870 个样本

已核验的大窗口起点为 $3T-2300981$，其中 $T=5\cdot2^{63}3^{92}$，所以 $3T=30K$。从起点处的偏移 10 开始，每 30 个位置检查一次，末次偏移为 3926080。[窗口证明](IMark/Research/Branch23Samples.lean)用同一份位掩码核验整组位置，并重放这段候选序列的游戏递推。得到

$$Z(30q-1)\quad (K-76699\le q\le K+54170).$$

整个区间都低于 $18A-1$，因此 $c_A(q)$ 只去掉了 2 和 3 的因子。写 $q=2^i3^j c_A(q)$。当 $q\ne K$ 时，$i\le62$ 且 $j\le92$，因为更高的指数会迫使 $0<|q-K|\le76699$ 被 $2^{62}$ 或 $3^{92}$ 整除。于是 $2^i3^j$ 同时整除 $q$ 和 $K$，至多为 76699。因此

$$c_A(q)\ge \frac{A}{76699}>4\cdot10^{57}.$$

任意两个不同样本中至少有一个不等于 $K$。若编码相同，这个巨大的共同因子必须整除两个样本之差，而差的绝对值至多 130869。故所有样本的编码不同。最后，$c_A(r)\le r$ 把编码下界传给标签本身。

## 将取样间隔缩小到 10

在同一大窗口中，从偏移 10 到 3926100，每隔 10 格检查一次。记 $m=3A+i$，其中 $0\le i<392610$。[完整位掩码](IMark/Research/Branch23LowSamples.lean)给出精确结果

$$Z(10m-1)\quad\Longleftrightarrow\quad i\notin\{41140,41141,100189,159238\}.$$

所以共有 392606 个样本。若 $3\mid m$，直接得到编号 $m/3$ 命中。否则，[两张局部证书](IMark/Research/Branch23LowProof.lean)分别覆盖 $10m=30k+10$ 和 $10m=30k+20$。由[传递定理](IMark/Research/Branch23Low.lean)可知，下面六个编号至少有一个命中。

$$m,\quad 3m,\quad 36m,\quad 72m,\quad 12m-1,\quad 72m-7.$$

为每个样本选出一个这样的命中编号 $t$。它一定满足 $A\le t\le72(3A+392609)$。在后续任意窗口中都能找到编码等于 $c_A(t)$ 的命中。即使不知道选了哪个 $t$，仍能从编码还原 $c_A(m)$。

* 若 $t=m/3$ 或来自前四个倍数，则 $c_A(t)=c_A(m)<18A-1$。
* 后两个候选数都与 6 互素。由 $3\nmid m$ 可知它们模 18 均不为 $1$ 或 $17$。所以 $c_A(t)=t\ge18A-1$。这时若编码模 12 余 11，则 $m=(t+1)/12$。另一种情形编码模 12 余 5，$m=(t+7)/72$。

以 $3K=2^{62}3^{93}$ 为中心重复前面的整除论证，除中心外，$m$ 去掉的因子乘积至多为 $230097=3\cdot76699$，所以 $c_A(m)\ge3A/230097>4\cdot10^{57}$。这大于任意两个样本的间距，故各样本的编码不同。还原过程不会增大编码，因此命中和目录标签的下界继续成立。详见 [Branch23LowBlock](IMark/Research/Branch23LowBlock.lean)。

## 对前缀必败局面数的限制

用 $B(N)$ 表示 $0\le x<N$ 中必败局面的个数。**无条件地**，每个满足 $3^j\le N$ 的自然数 $j,N$ 都有

$$5889090j+5B(N)\le2N+58438137361812367.$$

若逐点收敛，已有的[增长定理](CASCADE.md)适用于任意固定系数。若逐点收敛失败，则存在一个固定整数 $r\ge1177818$，对充分大的每个 $n$ 都有

$$B(360n-6)-B(120n-6)+r=96n.$$

具体地说，在充分晚的区间 $[b,3b)$ 里，把 $Z(10i-1)$ 成立的编号 $i$ 称为事件。每个选出的命中编码都能在这里找到对应的事件。如果 $4i$ 仍是事件，可以去掉若干个 3 的因子回到 $[b,3b)$，编码不变。若这一步无限重复，$4^k i$ 会始终是事件，因而能写成 $s3^a$，其中 $b\le s<3b$。这迫使 $4^k$ 整除 $s$，对大的 $k$ 不可能。因此每个编码都至少对应一个事件和一个没有四倍后继的末端事件。按[精确计数公式](COUNTS.md)，两项分别按 2 和 1 计入 $r$，剩余项非负。所以 $r\ge3\cdot392606$。将区间端点依次乘 3，就得到上面的前缀结论。

[Branch23Loss](IMark/Research/Branch23Loss.lean) 的 `Hit.terminal` 给出末端事件。[Branch23LowResult](IMark/Research/Branch23LowResult.lean) 的 `Low.terminal_count`、`Low.interval` 和 `Low.slope` 分别给出数量、区间和斜率结论。

将[通用误差公式](SLOPES.md)应用于上述斜率。对每个整数 $0\le p\le5889090$，`Low.family` 和 `Low.quadratic` 分别给出

$$3^j\le N\quad\Longrightarrow\quad pj+5B(N)\le2N+7+p(1685p+1754),$$

$$3^{3370p+1754}\le N\quad\Longrightarrow\quad 1685p^2+5B(N)\le2N+7.$$

第二个式子的参数 $p$ 有上限。取最大系数的 `Low.numeric` 即本节第一式。`Low.moving_window` 还证明当 $M\ge3^{19787342455}$ 且 $3^{j+10}M\le M+w$ 时，$5889090j+5(B(M+w)-B(M))\le2w$。

## Lean 入口与复现

命名空间为 `IMark.Long.Branch23`。局部传递见 [Branch23Local](IMark/Research/Branch23Local.lean) 中的 `six`、`seed` 和 `Hit.later`，编码见 [Branch23Code](IMark/Research/Branch23Code.lean)。[Branch23Packing](IMark/Research/Branch23Packing.lean) 的 `windows` 和 `labels` 适用于任意有限样本清单。`pointwise_of_packing` 证明若能找到任意多编码不同的命中，则第二局逐点收敛。尚未证明这样的清单大小没有上限。

[Branch23Giant](IMark/Research/Branch23Giant.lean) 的 `all_windows` 和 `many_hits` 对应 130870 个样本。[Branch23LowResult](IMark/Research/Branch23LowResult.lean) 的 `Low.uniform_list`、`Low.many_hits`、`Low.many_labels`、`Low.many_giants` 对应 392606 个样本。在仓库根目录用 PowerShell 7 执行下列命令。脚本使用 Node.js 22 以上和项目 Lean 工具链中的 CaDiCaL 3.0.1，默认只核对已保存的证书。加 `--stats` 可查看证明规模，加 `--stdout` 可打印 Lean 源码。

```powershell
lake build IMark.Research.Branch23LowResult
node .\scripts\reproduce-branch23.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
node .\scripts\reproduce-branch-low.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
lake env leanchecker IMark.Research.Branch23Check IMark.Research.Branch23Proof IMark.Research.Branch23Local IMark.Research.Branch23Code IMark.Research.Branch23Samples IMark.Research.Branch23Packing IMark.Research.Branch23Giant IMark.Research.Branch23Loss IMark.Research.Branch23Explicit --verbose
lake env leanchecker IMark.Research.Branch23LowCheck IMark.Research.Branch23LowProof IMark.Research.Branch23Low IMark.Research.Branch23LowSamples IMark.Research.Branch23LowBlock IMark.Research.Branch23LowResult --verbose
```
