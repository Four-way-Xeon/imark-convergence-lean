# 从一侧的权重读出除法结构

[首页](README.md) · [权重的定义](RAY-WEIGHT.md) · [第二局的邻居](NEIGHBOURS.md) · [周期 30 的矩形](SHIFT30.md)

**两局有共同的检验。** 固定一个正整数 $T$，只要 $5\nmid T$，可以任取一个模 $T$ 的余数 $r$。若对任意大的矩形，都能找到 $x\equiv r\pmod T$ 使矩形中的 $x2^i3^j$ 全非零，那么当前游戏没有统一收敛界。更强的等价关系和量化见文末。真实序列是否有任意大的这种矩形仍待证明。

下文 $w(n)$ 是投影权重，在零分处为零。$W(n)=w(n-5)$，$Q(n)=w(n)+1$。自然数相减若为负就取零。$Z(n)$ 表示真实分值为零。

入口为 `IMark.Research.Edge14Joint`，自动引入 `Edge14Band`、`Edge14Source`、`Edge14Drop`、`Edge14Tower` 和边界证书。命名空间为 `IMark.Long.Edge14` 及 `IMark.Long.EdgeJoint`。以下 w 为对应游戏的投影权重，W(n) = w(n−5)，Q(n) = w(n)+1，Z(n) 表示该游戏真实 Grundy 值为零。

## 第一局 S = {1,4}

- 定义信号 P(n)。若 n 偶，则要求 Z(n−2) 与 Z((n−4)/2)。若 n 奇，则要求 Z(n−3) 与 Z((n−1)/2)。
- `Edge14.centre`、`Signal.off`、`Signal.third`、`Signal.separate`。当 W(n) ≥ 124 时，Z(n) 等价于 P(n) 且 ¬Z(n/3)。P(n) 强制 3∣n、8∤n、P(n/3)，并在 n 偶时排除 P(n/2)。这使用 15 个局部障碍和 251 行由 Lean 内核复核的证书。
- `Edge14.tower`、`alternating`、`binary`。若 Z(n) 且 W(n)+2 > 125·3^k，则 8∤n、3^(k+1)∣n，且 Z(n/3^j) 等价于 j 为偶数（0 ≤ j ≤ k+1）。在 0 ≤ j ≤ k 上，w(n/3^j) 精确等于 j mod 2。
- `Edge14.reversible`。若 W(n) ≥ 124 且 n mod 4 ∈ {2,3}，则 P(n) 等价于 3∣n 且 P(n/3)。
- `Edge14.source`、`Source.unique`、`Source.range`、`origin`。n ≡ 2 mod 4 在精确除三和乘三下保持。每个满足 W(n) ≥ 124 的这类信号都有唯一来源 n = 3^k·m，k > 0，P(m)，41 ≤ W(m) ≤ 123，所有 j = 1,…,k 满足 W(3^j·m) ≥ 124。反之这样的起点和路径足以产生 P(n)，且 Z(n) 等价于（Z(m) 等价于 k 为偶数）。区间 41 到 123 限制的是权重，不能推出 m 有界。
- `Edge14.Steep.entry`、`Entry.unique`。若 W(n)+2 > 250·Q(n)，则存在唯一三元组 (a,b,m) 满足 n = 2^a·3^b·m，Z(m) 和 2Q(n) = 2^a·(1+3^b)。算术上并列最优的不同三元组只能对应 3x 与 2x 两个零值商。前者的信号下传至 x，与后者的相邻信号排斥矛盾。
- `Entry.location`、`Entry.dyadic`、`Entry.binary`。若 W(n)+2 > 250·3^k·Q(n)，则对该最优商有 2^a·3^(b+k+1)∣n、2^(a+3)∤n、2^a∣Q(n)、2^(a+2)∤Q(n)，且 w(m/3^j) = j mod 2（0 ≤ j ≤ k）。
- `Entry.shallow`、`Entry.power`、`Entry.band`。若该最优商满足 m ≡ 2 mod 4，则门槛 250·Q(n) 已推出 b ≤ 1 及 Q(n) = 2^(a+b)。当 W(n)+2 > 500·3^k·Q(n) 时，Q(n/3^j) 从 j = 0 到 k 在 2^a 和 2^(a+1) 之间严格交替。这里的剩余类限制针对 m，不能直接改成 n。

## 两局在同一位置的关系

- `EdgeJoint.divides`。若 W₁₄(n)+2 > 250·Q₁₄(n) 且 W₂₃(n)+2 > 74·Q₂₃(n)，则 Q₂₃(n) ∣ 2Q₁₄(n)。
- `EdgeJoint.together`。若两局在 n 都为真实零，且 W₁₄(n)+2 > 125·3^k、2W₂₃(n)+1 ≥ 147·3^k，则 n ≡ 12 mod 24，3^(k+1)∣n，并且 w₁₄(n/3^j) = w₂₃(n/3^j) = j mod 2（0 ≤ j ≤ k）。
- `EdgeJoint.alignment`、`EdgeJoint.opposite`。若 W₁₄(n)+2 > 250·3^k·Q₁₄(n)，W₂₃(n)+2 > 74·3^k·Q₂₃(n) 且 Q₁₄(n) < Q₂₃(n)，则 Q₂₃(n) = 2Q₁₄(n)。此时 m = n/Q₁₄(n) 是整数，m ≡ 12 mod 24，3^(k+1)∣m，并且 w₁₄(m/3^j) = j mod 2、w₂₃(m/3^j) = (j+1) mod 2（0 ≤ j ≤ k）。

这些是对任意位置成立的条件定理。尚未证明任意长的相应路径必然出现，亦未证明它们有统一长度上限，两个星号问题仍开放。

## 第二局 S = {2,3}

唯一入口为 `IMark.Research.Edge23Line`。所有下述定理位于 `IMark.Long.Edge23`。设 `w(n)=OffsetGrid.weight 2 3 n`，`W(n)=w(n−5)`，`Q(n)=w(n)+1`。高权重足以给出长分歧。现有结果没有证明任何一个星号游戏的权重无界，也没有证明统一收敛。

- `Edge23.multiple`、`Edge23.centre`。仅假设 `W(n)≥36`，若 n 处真实 Grundy 值为零，则 `12∣n`，并且 `n−1` 与 `n/2−1` 都为真实零。边界两侧都满足高权重的假设在这里不需要。
- `Edge23.forward`。若 `2^(a+1)∤n`、`3^(b+1)∤n`，且 `W(n)+2>37·2^a·3^b`，则 n 及其所有形如 `n/(2^i3^j)` 的精确商都非零，且 `w(n)=W(n)+1`。
- `Edge23.shape`。若 `W(n)+2 > 74·3^k·Q(n)`，则某个 i 满足 `Q(n)=2^i` 和 `2^(i+1)·3^(k+1)∣n`。`Entry.shallow` 还证明任何达到最小代价的精确零祖先只需至多一次除以 3。证明用单侧边界恢复一对左邻零值，再向上沿三倍关系把这对信号送到二分支商，比较该处三个候选祖先的代价。
- `Edge23.band`。若 `W(n)+2 > 148·3^k·Q(n)`，则某个固定 r 使所有 `Q(n/3^j)`（`0≤j≤k`）只取 `2^r`、`2^(r+1)` 两值。较小值不能连续出现两次，较大值不能连续出现三次。
- `Edge23.alternative`。若 `W(n)+2 > 224·6^s·3^k·Q(n)`，则上面的序列严格交替，或者存在深度 s 的左邻零值三角形 `Neighbours23.Patch false y s`。`Miss.square` 实际能从相邻两个较大值推出整个商数方阵。
- `Edge23.dichotomy`。若有任意深的左邻三角形，则投影权重无界、相对下降幅度无界，继而第二局无统一上界。否则存在固定 s，使上条定理对任意 k 都必须走严格交替分支。
- `Edge23.strip_iff`。任意深的左邻三角形等价于对每个 k 都存在 n 使 `114·3^k≤W(n)+2` 且 `w(⌊n/2^i⌋)≤1` 对所有 `0≤i≤k` 成立。n 无需事先满足整除假设。`cheap` 将每个小权重测试精确化为三个真实零值候选中至少有一个成立。

## 如何从大权重得到一长段精确增长

入口 `IMark.Research.EdgeRampCover` 引入 `EdgeRamp`、`EdgeRampCount` 和 `Edge14Joint`。所有下述定理在 `IMark.Long.EdgeRamp`。两局各自成立。设 w 为投影权重，W(n) = w(n−5)，K 第一局为 124、第二局为 36。若 n = 2^a·3^b·m 且 m 真实分值为零，就称 n 有零值商，即 `Multiples.Marked u v n`，允许 a=b=0。权重无界能排除统一界，反向推理仍缺少证明。

### 单点附近可以连续增加多久

- `both`。设 n 同时能被 2^a 和 3^b 整除。若 0<t<min(2^a,3^b) 且 Kt≤w(n)，则
  w(n−5t)+t = W(n)+1，w(n+5t) = w(n)+t，两端都没有零值商。中心 n 自己可以打断单位增长。
- `contraction`。若所有权重都不超过 M，且 M<K·2^k，则 6^k 的每个倍数 n 都满足 (K+1)w(n)<K(M+1)。
- 关键算术是 n±5t 的最大二三光滑因子 d 整除 t。若这个位置有零值商，新权重加一至多 d，前一个权重加二至多 (K+1)d。后一条正是前面的单侧边界定理在这里的用处。

### 不需要整除前提的计数定理

- `count_log`、`at_height`。若 H≥3、H≤3^k、w(n)≥2H，则最后 H 个位置 n−5(H−1),…,n 中有零值商的位置至多 k+1 个。没有零值商时，权重较前一个位置恰好加一。因此在这个范围可找到至少 floor(H/(k+2)) 次连续精确加一，且起始权重已经 ≥H。
- `count`、`segment`。对 x+5,…,x+5H 这 H 个位置，若 H+H·3^e≤w(x+5H)、H≤3^((e+1)k)，则至多 k+1 个位置有零值商。任意 t 满足 t(k+2)≤H，就有一段连续 t 个位置全部没有零值商，给出连续 t 次精确加一。
- 证明中每个命中都有一个分母 2^a·3^b≥H·3^e。按 min(⌊b/(e+1)⌋,k) 分组。若同组有两个命中，则两分母有一个至少 H 的公因子，且与 5 互素，必须整除两个步数下标之差，矛盾。

## 固定余数类与权重有界性的等价

- `bounded_iff_on`。任选 T>0 且与 30 互素、r 任意。权重有界等价于存在 G，使每个 x≡r mod T 的窗口 x,x+5T,…,x+5T(G−1) 至少含一个有零值商的位置。若 r=0，可将互素条件放宽为 5∤T。若 w≤M，G 可取 2(M+1)^2。反向见 `On.bound`，若 k>0 且 TG(k+2)≤3^k，则每个权重严格小于 2TG(k+2)。
- `bounded_iff_class`。若检查的是固定乘数表中存在真实零值，条件还可放宽。T>0、5∤T、r 任意，权重有界等价于存在固定 a,b，使每个 x≡r mod T 都能找到 0≤i≤a、0≤j≤b 满足 G(x·2^i3^j)=0。例如可以只看 x≡1 mod 6^q。若 w≤M，`class_of_bound` 取 D=2^a3^b≤2(M+1)^2。反向 `ClassCover.bound` 给 w(n)+2≤DT+max(3,D)。
- `slab`。同样固定 T>0、5∤T、r 任意。设 D=2^a3^b。若 w(n)+2 > DT(L+1)+max(3,DR)，则存在 x≡r mod T 和 s<DT，满足 D(x+5TL)+5s=n，并且对每个 0≤l≤L、0≤i≤a、0≤j≤b，
  w((x+5Tl)·2^i3^j) ≥ R·2^i3^j。
- `blank_iff`。权重无界等价于对任意 a,b,L 和下限 B，在指定的这个余数类内总能找到 x>B，使所有 (x+5Tl)·2^i3^j 的真实分值均非零，l,i,j 的范围同上。这里只说真实值非零。

## 复核

在仓库根目录的 PowerShell 7 下执行。可选的后两行使用 Node.js 22 以上和 CaDiCaL 3.0.1 重建证书。

```powershell
lake build IMark.Research.EdgeRampCover
$solver = Join-Path (lean --print-prefix) 'bin\cadical.exe'
node .\scripts\reproduce-edge14.mjs $solver
node .\scripts\reproduce-edge23.mjs $solver
```
