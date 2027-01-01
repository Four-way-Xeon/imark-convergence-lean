# 第二局的偶编号例外和最后中心后的近邻

[首页](README.md) · [第二局的目录](CATALOG.md) · [线性检验](LINEAR.md) · [Lean 入口](IMark/Research/PulseAfterGiant.lean)

**如果第二局有最后一个必败中心，紧接着就会出现两条永久射线。** 初始距离至多 160，随后距离随共同的放大倍数增长。下文的区间定理不依赖这个假设。

在仓库根目录的 PowerShell 7 下，运行下列命令。只用无条件区间和目录整除性时，导入 `IMark.Research.PulseEvenCatalog` 即可。两个脚本均使用 Node.js 22 以上和 CaDiCaL 3.0.1，默认逐字核对、不改写文件，支持 `--help` 和 `--stats`。输出完整 Lean 证书时使用 `--stdout`，第二个脚本还需指定 1 至 4 的分组编号。

```powershell
lake build IMark.Research.PulseAfterGiant
node .\scripts\reproduce-pulse-even.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
node .\scripts\reproduce-pulse-after.mjs (Join-Path (lean --print-prefix) 'bin\cadical.exe')
```

以下只讨论减 2、3，除 2、3。用 $Z(x)$ 表示 $G(x)=0$，即局面 $x$ 是先手必败局面。中心指 5 的倍数。[尾部分类](CATALOG.md)表明，若实际游戏不逐点收敛，就存在唯一的有限标签集合 $S$ 描述充分晚的输赢。每个标签 $r$ 都是正整数且不能被 3 整除，描述一条中心为 $90r$ 的三次幂倍数的射线。不同标签之间不允许相差因子 2。关于 $S$ 的定理都使用这一分类的正式接口 `SparseWaves.RayCode23.Represents S (value 2 3)`。

## 无条件区间定理

命名空间 `IMark.Long.Pulse.Even`。一处命中指
$$
Z(x)\land \bigl(5\mid x\ \lor\ 20\mid x+1\bigr).
$$
与只要求 $10\mid x+1$ 的测试相比，后一类局面只保留编号 $(x+1)/10$ 为偶数的情况。

* `later`。从任何命中的 $x\ge23040$ 出发，在 $x<y\le3x+3$ 中必有另一次命中。41 个分支覆盖模 720 的全部候选余数，证书共 3065 条中间结论。每条输入只用起点命中、游戏合法走法，或相应区间内没有其他命中的反设。
* `interval`、`threshold`。对所有 $N\ge9$，闭区间 $[N,3N]$ 至少有一次命中。9 是使结论对所有更大 $N$ 都成立的最小阈值。开局的正面证据是 25、65、185、539、1620、4855、14560、43635 组成的命中链。反面证据是 $[8,24]$ 中仅有 10、15、19、20 四处可能，而它们全部必胜。以上均由 Lean 从实际游戏开局核验。
* `Frequent D` 指任意大的位置仍能找到 $Z(x)\land(5\mid x\lor10D\mid x+1)$。`once`、`twice` 无条件证明了 $D=1,2$。`catalogue` 证明在有限标签集合 $S$ 的假设下，任意与 3 互素的 $D$ 都满足
$$
\mathrm{Frequent}(D)\quad\Longleftrightarrow\quad \exists r\in S,\ D\mid r.
$$
这是因为 $3^j\cdot90r$ 被 $10D$ 整除时，能把所有因子 3 从整除关系中消去。反过来，只要 $D\mid r$，沿该标签的射线就有任意晚的命中。
* `even_label`、`failure_iff`、`powers_iff`。实际游戏若不逐点收敛，其有限标签集合至少有一个偶标签。实际游戏逐点收敛当且仅当对所有 $j\ge0$ 都有 $\mathrm{Frequent}(2^j)$。若有失败目录，取大于所有标签的 2 的幂即可反证右侧。此处只无条件证明了头两层，尚未判定所有层。

## 最后中心后立即有一对永久例外

命名空间 `IMark.Long.Pulse.After`。假定存在最后一个必败中心 $L$，即 $5\mid L$、$Z(L)$，且所有大于 $L$ 的中心都必胜。本节结论均以这一假定，或者以等价的失败目录存在为前提。

* `next`、`ray`。对任意 $x>L$ 且 $10\mid x+1$、$Z(x)$，必有 $Z(3x+2)$。因为中心 $3x+3$ 和其合法的除法后继都必胜，$3x$ 也可除以 3 走到 $x$，故唯一可能的必败后继是 $3x+1$。于是 $3x-1$ 必胜，而 $3x+2$ 不能除以 2 或 3，两种减法都走到必胜局面。因此对全部 $j\ge0$ 都有 $Z(3^j(x+1)-1)$。
* `close`、`permanent`。存在 $L<x<y<3L$，满足 $y-x\le160$，$10\mid x+1$、$10\mid y+1$，两处都启动上一条的永久射线。68 个分支覆盖模 2160 的全部候选余数，四组证书分别有 2240、2430、2262、2066 条中间结论。每个候选对在同一仿射行上，故间距对所有商都一样。单独的开局证书证明了 200010 已是必败中心，因此 $L$ 至少这么大。间距 160 指两条射线的起点，沿射线同步乘 3 后它也随之乘 3。
* `Pair.spectrum`、`distinct_labels`、`large_label`。写 $x+1=10\cdot3^i r$、$y+1=10\cdot3^j s$，其中 $r,s$ 都不可被 3 整除。两条射线永久延续，所以 $r,s\in S$。又因 $y+1<3(x+1)$，标签不同。两个编号只差 1 至 16，故不能都被 27 整除。至少一个指数不超过 2，因此至少一个标签满足 $90r>L$。特别地，任一标签上限 $m$ 都给出 $L<90m$。
* `giant`、`necessary`、`failure_iff`。复用仓库已有的 `Sparse.triple_center_zero23`，得到 $L\ge5\cdot2^{63}3^{93}$。因此实际游戏若有失败目录，必有至少两个不同标签，至少一个偶标签，且至少一个标签严格大于 $2^{62}3^{91}$。大标签和偶标签未必是同一个。

这些约束没有证明这样的目录实际存在，也没有证明它不可能存在。区间定理的两类命中可能只由第二类贡献，目前仍未由此判定逐点或统一收敛。
