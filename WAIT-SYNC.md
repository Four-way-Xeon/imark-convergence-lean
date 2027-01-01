# 自动除法输入下的精确局部等待

固定任意合法有限规则 `R : Rules`，记最大减数为 $w$，记忆数为 $M=(|S|+|D|+1)^w$。假定给出了在进制 $b\ge2$ 下读正堆号的有限输出机 `A : Source b N`，以及正确性证明 `A.Reads hb R.inputs`。输出必须是按除数列表顺序排列的真实除法后继分值列表。这里只处理已知输入机的情形。两颗星尚无此证书，因而下列定理没有判定这两局。

## 有限等待图

在命名空间 `IMark.Driven.Joint` 中，`waits_regular` 与 `leastWait_regular` 分别验证“第 $c$ 步足够”和“最早恰好在第 $c$ 步合并”两种数对关系的有限状态可识别性。没有逐点收敛的前提。不存在有限等待的起点对应空的截面。两台机器的定义是 `waitsReader`、`leastReader`，带有可计算的全状态枚举和判等函数。它们从高位向低位同步读取 $(a,c)$，允许任意共同前导零和空串。

1. 先在有限记忆空间内确定合法初猜。第 $i$ 个值不能超过 $a+i$ 处的可行走法数。全零初猜总合法，只要所有合法初猜都和它合并即可。每次读入数字，起点只保留 $\min(a,w)$ 和 $a\bmod\prod_{d\in D}d$，期限只保留 $\min(c,w+1)$。空除数列表的乘积为 1。
2. 第 $c$ 步窗口对应更新区间 $[a+w,a+c+w)$。对数字块的可能前缀，各保存整块、前段、后段、中段四个变换。若低位端点次序颠倒，中段取恒等变换，后面的高位仍可恢复正确次序。四表拼接的通用定理 `Blocks.interval_product` 适用于任何自动的有限变换流。
3. 内部的区间乘积机从低位先读，两端进位都小于 $w+2$。最后直接用剩余进位拼接边界块，无须额外填充。外层高位先读时保存整段对内层机器诱导的反序作用。初始右进位取 $w$ 或 $w-1$，分别检验 $c$ 和 $c-1$。等待条件有单调性，故只需比较相邻期限。
4. 全部状态的枚举非常大。单次求值使用 `checkWait`、`checkLeast`，无须构造这个枚举。每读一位就把当前四张表重新存成定长向量，防止运行时递归展开整个区间。每张表有 $(N+1)M$ 个输出值，额外的输入机状态处理尚未读到非零数字的情形。

## 每个有限起点都有线性的可计算上界

在 $M$ 个状态的空间上反复应用同一个函数 $G$。若一对状态曾经相遇，则在第 $M-1$ 次时已经相遇。证明时把两个初态各自的轨道追踪至第一次重复，于是第 $M-1$ 次时两者都已在圈上。此后选取两个圈长的公倍数，可以把任何足够晚的相等拉回第 $M-1$ 次。形式证明为 `Limit.pair_by_size`。

设原自动更新机在尺度 $i$ 和 $i+p$ 的整块作用表相同且 $p>0$。对 $n=a+w$，取最小的 $j\ge0$，使 $s=b^{i+jp}\ge n$。有 $s\le b^{\max(i,p)}n$。先处理 $[n,s)$，再从 $s$ 开始每跨 $p$ 个尺度都发生同一变换 $G$。如果一对初猜最终能合并，那么在 $M-1$ 个周期后肯定已合并。这样得到条件等价式

$$
\exists c\;\mathrm{Waits}(a,c)
\quad\Longleftrightarrow\quad
\mathrm{Waits}\bigl(a,(b^{\max(i,p)+(M-1)p}-1)(a+w)\bigr).
$$

这是 `loop_waits_iff`，不要求所有起点的期限都有限。使用仓库的自动重复表搜索，取 $k=\mathrm{meeting}$，有 $i=p=k$，所以 `ceiling_iff` 把上界简化成 $(b^{Mk}-1)(a+w)$。对每一对具体初态分别成立的版本见 `pair_ceiling`。自动上界比较宽，优点在于无需猜测搜索深度。

## 可直接求值的接口

这些函数均按 `A R hb` 再接下面的参数调用，均有独立的正确性证明。

| 函数 | 输出 |
|---|---|
| `checkWait ... a c` | 第 $c$ 步是否合并且 $c\ge w$ |
| `checkLeast ... a c` | 第 $c$ 步是否为最早合法期限 |
| `finiteAt ... a` | 给定起点是否有有限期限 |
| `waitAt ... a` | 最早合法期限，永不合并则返回 `none` |
| `firstFailure ...` | 第一个无有限期限的起点，全都有限则返回 `none` |
| `badSeed ... a` | 与全零初猜永不合并的一颗合法初猜，能合并则返回 `none` |

起点与等待时间两项搜索都先找一个可证明的终点，按倍数扩大区间再二分。第一个失败起点若为 $n$，则所有 $a<n$ 有有限等待，所有 $a\ge n$ 都有一对初猜在每个完整窗口内至少一处不同。见 `firstFailure_spec` 和 `firstFailure_persistent_iff`。失败初猜的数码按 `R.atDigit` 从旧到新读取，初猜严格合法的结论见 `badSeed_witness`。

## 核验示例

对 $S=\{1\},D=\{2\}$，`Demo.unit_exact` 证明最小统一界为 **7**。起点 4 恰好需要 7 步，给出下界。每个长度为 4 的正对齐区块都能合并，正起点的长度 7 区间必含其中一个完整区块，给出上界。对 $S=\{1\},D=\varnothing$，`Demo.only_zero` 和 `Demo.alt_forever` 证明只有起点 0 会合并，等待 1 步，从起点 1 开始始终有永久分歧。

可在项目根目录通过 PowerShell 7 执行以下命令。

```powershell
lake build IMark.Research.WaitSyncExamples
lake env leanchecker IMark.Research.WaitSyncExamples
```

在导入该模块的 Lean 文件中可以直接求值。

```lean
import IMark.Research.WaitSyncExamples
open IMark.Driven.Joint IMark.Driven.Joint.Demo IMark.Driven.Examples

#eval waitAt unitSource unitGame binary (10^100+1)
#eval firstFailure altSource alternating binary
#eval badSeed altSource alternating binary 1
```

输出依次为 `some 2`、`some 1` 和 `some 1`。数值运行用于展示，通用结论由 Lean 证明。
