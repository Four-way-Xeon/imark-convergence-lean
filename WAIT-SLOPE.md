# 同步函数的两条最优斜率

在研究 i-Mark 的等待时间时，如果已经证明某个进制的有限状态机能识别全部数对 $(a,F(a))$，就能用下文的算法计算两条最优斜率。这里的 $F$ 可以是任意全定义的同步函数。**算法需要一台已经证明正确的机器，不能由此认定两款星号游戏具有这样的机器。**

## 结果与约定

固定进制 $b\ge2$，每次从高位向低位同步读入两个数字。两个数可以在左边一起补零，空串表示 $(0,0)$。设机器的状态表长度为 $n$，允许表中有重复状态。$F$ 是自然数到自然数的函数，机器对每个数对恰在第二坐标等于 $F$ 作用于第一坐标时接受。

[有理斜率定理](IMark/Research/WaitSlope.lean) 给出非负有理数 $p_-/q_-$ 和 $p_+/q_+$。每个分子与分母都小于 $b^n$，分母均为正。写 $B_\pm=(p_\pm+q_\pm)b^{n-1}$，则

$$
p_-a-q_-F(a)\le B_-,\qquad q_+F(a)-p_+a\le B_+\qquad(a\ge0).
$$

每一边还各有无穷多个 $a$ 使相应的偏差绝对值不超过该边的 $B_\pm$。因此两侧斜率分别是 $F(a)/a$ 在 $a\to\infty$ 时的下极限和上极限。任何更大的下斜率或更小的上斜率都不可能用一个固定常数补偿。Lean 用 [Lower 与 Upper](IMark/Research/WaitReader.lean) 表达这些不等式，无需求实数极限。

给出机器后，可直接运行 [fast 与 fastConstants](IMark/Research/WaitFast.lean)。方向参数为 `false` 时计算下侧，为 `true` 时计算上侧。`fast` 返回既约分数。`fastConstants` 返回该既约分数对应的全局最优加法常数、长期最优加法常数，以及可安全使用长期常数的输入起点。起点是一个上界，特定函数可能更早达到长期行为。

## 1. 为什么只需比较短圈

把数字串 $w$ 代表的两个数记为 $x(w),y(w)$。由[拼接公式](IMark/Research/WaitGraphDigits.lean)，接上后缀 $t$ 后有

$$
x(wt)=b^{|t|}x(w)+x(t),\qquad
y(wt)=b^{|t|}y(w)+y(t).
$$

长度至少为 $n$ 的串，前 $n$ 个字母连同初态一共经过 $n+1$ 个状态，必有重复。于是它能写成 $uvt$，其中 $v$ 非空，$|uv|\le n$，读完 $u$ 和 $uv$ 后处于同一状态。删去 $v$ 或重复任意次都不改变最终状态，详见 [WaitGraphLoops](IMark/Research/WaitGraphLoops.lean)。

只考虑能够继续走到接受态的这种圈。令

$$
q=x(uv)-x(u),\qquad p=y(uv)-y(u).
$$

两者都非负。若 $q=0$，则 $ut$ 和 $uvt$ 的第一坐标相同。取能被接受的后缀 $t$，函数的单值性迫使第二坐标也相同，所以 $p=0$。这样的圈可直接删除。

其余圈的斜率 $p/q$ 构成一个非空有限表。如果表为空，重复删除前述零增量圈就能把所有接受串缩短到 $n$ 位以内，同时保持第一坐标不变。这会使所有可接受的输入小于 $b^n$，与函数在每个自然数上都有定义矛盾。每个 $p,q$ 都小于 $b^n$，因为它们是至多 $n$ 位的非负整数之差。见[候选生成](IMark/Research/WaitSlopeSearch.lean)与[交叉相乘比较](IMark/Research/WaitSlopeOrder.lean)。

取表中最大斜率 $P/Q$，令 $E(w)=Qy(w)-Px(w)$。对任意分解 $uvt$，有

$$
E(uvt)-E(ut)=b^{|t|}(Qp-Pq)\le0.
$$

所以删除这种圈不会降低得分。反复删除直至剩余长度小于 $n$，得到 $E(w)\le(P+Q)b^{n-1}$。最小斜率对反向得分使用相同论证。见[全局界](IMark/Research/WaitSlopeBound.lean)。

## 2. 为每个候选构造无穷多个精确见证

给定一条候选圈，令 $d=|v|$。选一个长 $e<n$ 的接受后缀 $t$，存在性来自相同的删圈论证。令 $a=x(ut),c=y(ut)$。重复插入这个圈 $k$ 次，得到

$$
F(a+qS_k)=c+pS_k,\qquad
S_k=b^e\sum_{j=0}^{k-1} b^{dj}
    =b^e\frac{b^{dk}-1}{b^d-1}.
$$

这里 $1\le d\le n$，$a,c<b^{2(n-1)}$。由于 $q>0$，这些输入无界。所有点的 $qF(x)-px$ 都恒等于 $qc-pa$。

还要确认同一份预算在这些点上够用。记 $m=b^d-1$。由 $p=my(u)+y(v),q=mx(u)+x(v)$ 以及 $0\le x(v),y(v)\le m$，可得

$$
-q\le qy(u)-px(u)=x(v)y(u)-y(v)x(u)\le p.
$$

拼上长度为 $e$ 的后缀后，偏差绝对值至多 $(p+q)b^e$。这说明每个候选都对应一组无穷多次出现的有限误差见证。两个极值候选尤其如此。见 [Slope.ray](IMark/Research/WaitSlopeRays.lean)。

## 3. 给定斜率的多项式判定

直接生成所有短串的算法适合作为数学定义与小规模交叉检查。计算大机器时，用 [fastTest](IMark/Research/WaitSlopeTest.lean) 判定给定的斜率能否配上某个固定加法常数。其核心判据适用于任意有限状态机所接受的数对语言，无需函数图假设。

固定任意整数线性得分 $E(x,y)=rx+sy$。追加一对数字 $(i,j)$ 后，得分变成

$$
E'=bE+ri+sj.
$$

这对旧得分单调。因此在第 $k$ 层，只需对每个状态 $z$ 记录从初态出发、读入至多 $k$ 对数字并到达 $z$ 的最高得分 $M_k(z)$。不存在的路径用空项表示。初层只有初态，得分为零。每轮保留所有旧分，再尝试每条出边，把同一状态的结果合并取最大值。另用反向搜索标出能够走到接受态的状态。

对这些标出的状态，**所有接受串的得分有统一上界，当且仅当 $M_n(z)=M_{n-1}(z)$ 处处成立。**

* 如果第 $n$ 层没有改善，就能把任意更长路径的前缀压缩到 $n-1$ 位以内，同时不降低得分。归纳时先压缩最后一位前的部分，再加回最后一位，使用一次稳定性。所有能出现在接受路径上的状态都在标记范围内。
* 如果所有接受串的得分有上界，那么任何可以走到接受态的前缀圈都不能使分数严格上升，否则反复插入它便会突破上界。每条长 $n$ 的相关路径都可以删除这样的圈，得到至多 $n-1$ 位的更短路径，且得分不减。

[表格正确性](IMark/Research/WaitSlopeTestTable.lean) 证明了每层至多 $n$ 条记录、每轮至多 $n(1+b^2)$ 个候选。[稳定性证明](IMark/Research/WaitSlopeTestStable.lean) 给出上述双向等价。当前实现按每个状态扫描一遍候选，按状态比较、转移和整数运算各算一步的模型，一次判定需 $O(n^3(1+b^2))$ 次基本操作。得分的位数也有多项式上界，由坐标小于 $b^n$ 直接得到。这里的运行量分析针对显式给出的读数机。构造这台机器的代价应另计。

## 4. 从窄区间恢复既约分数

取 $B=b^n-1,T=b^{2n}$，则 $B^2<T$。在分母固定为 $T$ 的网格上，用上述判定测试中点。[二分定位](IMark/Research/WaitBisect.lean) 至多用 $\lfloor\log_2(b^{3n})\rfloor+1$ 次探针，就能找出一个闭区间

$$
[k/T,(k+1)/T]
$$

包含目标斜率。区间中分母不超过 $B$ 的有理数值至多一个。因为两个不同分数之间的距离至少为分母乘积的倒数，大于 $1/T$。区间端点恰好等于目标时同样有效。

[连分数递归](IMark/Research/WaitSlopeFraction.lean) 在区间中选一个分数。如果区间中有整数，就选其中最小的整数。否则两端有相同的整数部分 $m$，分别减去 $m$ 后取倒数并交换两端。若递归返回 $u/v$，本层返回 $(mu+v)/u$。对任意见证 $x/y$，下一层见证是 $y/r$，其中 $r=x\bmod y$。由此归纳可证，算法给出的分子、分母分别不超过原见证的分子、分母。

轮数也有直接证明。若 $0<r<y$，则 $y\bmod r<r$ 且 $y\bmod r\le y-r$，所以 $2(y\bmod r)<y$。连分数递归每走一步，正整数 $y(x\bmod y)$ 就降到原来的一半以下。至多 $\lfloor\log_2(B^2)\rfloor+2$ 轮即可完成，包含最后一次取整数。[recover_correct 和 recover_coprime](IMark/Research/WaitSlopeRecover.lean) 证明所得分数与目标严格相等，且分子、分母互质。若有非平凡公因子，同时约分就会违反已经证明的分母最小性。

## 5. 一个可以手算的检验

[WaitSlopeExample](IMark/Research/WaitSlopeExample.lean) 使用五状态二进制机识别函数

$$
F(0)=3,\qquad F(a)=2^k\quad(2^k\le a<2^{k+1}).
$$

这是独立的同步函数样例。$a=0$ 的孤立尖峰特意让全局常数与长期常数不同。该函数在 $a=0$ 处不满足游戏等待时间的合法重启不等式，斜率定理本身无需此条件。

| 方向 | 既约斜率 | 观察的偏差 | 全局最大值 | 长期最大值 |
| --- | --- | --- | --- | --- |
| 下侧 | $1/2$ | $a-2F(a)$ | $-1$ | $-1$ |
| 上侧 | $1$ | $F(a)-a$ | $3$ | $0$ |

对 $a=2^k$，上侧偏差恰为 0。对 $a=2^{k+1}-1$，下侧偏差恰为 $-1$。机器给出的安全起点是 $65536=2^{3\cdot5+1}$，样例的直接公式还证明上侧长期界从 $a=1$ 就成立，而在 $a=0$ 失败。样例同时检查了负加法常数、零输入、前导零、区间端点恰好命中和一处早期例外。

## 6. 复核

在仓库根目录使用指定版本的 Lean。下面第一条命令也会构建依赖的二分搜索与常数算法。第二条命令独立回放本文讨论的 13 个模块。

~~~powershell
lake build IMark.Research.WaitSlopeExample
foreach ($m in @('WaitGraphDigits', 'WaitGraphLoops', 'WaitSlope', 'WaitSlopeBound', 'WaitSlopeExample', 'WaitSlopeFraction', 'WaitSlopeOrder', 'WaitSlopeRays', 'WaitSlopeRecover', 'WaitSlopeSearch', 'WaitSlopeTest', 'WaitSlopeTestStable', 'WaitSlopeTestTable')) {
  lake env leanchecker "IMark.Research.$m" --verbose
  if ($LASTEXITCODE -ne 0) { throw $m }
}
~~~

样例的 `reads` 证明了五状态机对所有输入正确。`fast_rates` 与 `fast_heights` 由 Lean 内核直接计算并证明两套精确输出。`certified` 把这些输出接到通用正确性定理上。`block`、`exact_hits` 和 `exact_start` 从函数递推另行验证样例结论。此组 13 个模块的 89 个公开定理已逐项检查公理依赖，均只使用 Lean 标准公理的子集。

## 文献背景

同步序列商的极限与可计算性已有相关研究。可对照 Schaeffer 和 Shallit 的[定理 14 与推论 16](https://arxiv.org/pdf/1104.2303#page=10)，以及 Allouche、Shallit 和 Yassawi 的[定理 14](https://arxiv.org/pdf/2104.13072#page=7)。这里给出基于有限圈、整数运算与有限表格的 Lean 实现和证明，不对通用结论宣称首创。
