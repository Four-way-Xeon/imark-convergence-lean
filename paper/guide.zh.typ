// Typst 0.15.1, Noto Sans SC. No external packages.
#let repo = "https://github.com/Four-way-Xeon/imark-convergence-lean"
#let src(file) = repo + "/blob/main/" + file
#let paper = "https://arxiv.org/pdf/2503.23196"
#let ink = rgb("#152d40")
#let dim = rgb("#526577")
#let mark = rgb("#007367")
#let hot = rgb("#b43c18")
#let paperblue = rgb("#eff4f8")
#let cool = rgb("#e3f5ee")
#let warm = rgb("#fff0e5")
#let linegray = rgb("#d7e0e6")
#let mono = "DejaVu Sans Mono"
#set document(title: "猜错的分值，几步能纠正？", author: "Four-way-Xeon · AI 辅助研究记录",
  description: "关于 i-Mark 的 11 个最优收敛界、一个完整分值公式和两条更强下界。")
#set text(font: ("Noto Sans SC", "Libertinus Serif"), weight: 420, size: 11.4pt, fill: ink, lang: "zh")
#set par(leading: 0.78em, spacing: 0.88em, justify: true)
#set page(width: 154mm, height: 199mm, margin: (x: 14mm, top: 18mm, bottom: 17mm),
  header: [
    #set text(size: 8.2pt, weight: 620, fill: dim)
    #link(repo)[#text(fill: mark)[i-Mark]　 /　组合博弈]
    #h(1fr)#text(font: mono, size: 8pt)[LEAN 4.37.1]
    #v(3pt)#line(length: 100%, stroke: .6pt + linegray)
  ],
  footer: context [
    #line(length: 100%, stroke: .6pt + linegray)
    #v(1pt)
    #set text(size: 8pt, fill: dim)
    #link(repo)[Four-way-Xeon　/　imark-convergence-lean]
    #h(1fr)#text(fill: mark, weight: 650)[#counter(page).display("01")　/　07]
  ])
#show link: set text(fill: mark)
#show strong: set text(weight: 720)
#let head(label, title) = [
  #text(fill: mark, weight: 650, size: 9.5pt, tracking: .04em)[#label]
  #v(2pt)
  #block(width: 100%)[#text(weight: 750, size: 21pt, tracking: -.03em)[#title]]
  #v(7pt)
]
#let sub(title) = block(above: 13pt, below: 6pt, text(weight: 680, size: 13pt, title))
#let note(body, color: mark, bg: cool) = block(width: 100%, fill: bg,
  stroke: (left: 2.2pt + color), inset: (x: 10pt, y: 8pt))[
  #set par(leading: .64em)
  #body
]
#let small(body) = text(size: 8.4pt, fill: dim, body)
#let source(file, decl) = block(above: 8pt, below: 1pt)[
  #text(size: 8.3pt, fill: dim)[查看证明　]#link(src(file))[
    #text(font: mono, size: 8pt)[#decl]
  ]
]
#let gridfill(x,y) = if y == 0 {ink} else if calc.even(y) {paperblue} else {white}
#let heads(..cells) = cells.pos().map(c => text(fill: white, weight: 600, c))
#let stat(num, body) = [
  #text(size: 21pt, fill: mark, weight: 710)[#num] \
  #text(size: 8.5pt, fill: dim)[#body]
]


#head[01　从一堆石子说起][猜错的分值，几步能纠正？]

一堆石子，两个人轮流走。每次可以拿走 1 颗，也可以把石子数除以 2、3 或 5，前提是能整除。空堆不能再走，轮到你时面对空堆就输了。

#sub[给每个石堆打分]
空堆的分值是 0。对于其他石堆，列出一步能走到的所有分值，选出里面缺少的最小非负整数。这叫 *mex*。比如已经有 0、1、3，分值就是 2。双方都采用最优策略时，零分堆恰好是先手必败的局面。

#sub[把起点的分值猜错，会怎样？]
从 28,066 颗开始，一次往上算一个位置。减法用自己刚算出的分值，除法用较小石堆的真实分值。下面两次分别从 0 和 1 开始猜。

#block[
  #set text(size: 10.2pt)
  #table(columns: (1.4fr, 1fr, 1fr, 1fr, 1fr, 1fr), align: center + horizon,
    stroke: none, inset: (x: 2pt, y: 5.4pt),
    fill: (x,y) => if y == 0 {ink} else if x == 4 {warm} else if x == 5 {cool} else {gridfill(x,y)},
    ..heads([偏移量], [0], [9], [10], [11], [12]),
    [猜 0], [0], [1], [2], [#text(fill: hot)[*1*]], [#text(fill: mark)[*0*]],
    [猜 1], [1], [0], [1], [#text(fill: hot)[*2*]], [#text(fill: mark)[*0*]],
    [真实分值], [2], [0], [1], [2], [0])
]

#note[*第 11 步还有分歧，第 12 步一定对齐。* 这对每个起点和任意自然数初值都成立。之后，错误不会再出现。]

#small[这里数的是向上计算的偏移量。实际对局从大堆走向小堆，方向刚好相反。]
#v(7pt)
#grid(columns: (1fr, 1fr, 1fr), stat[11][已证明的最优步数], stat[2][更强的下界], stat[2][已知不收敛的情形])
#source("IMark/Sharp.lean", "IMark.sharp235")

#pagebreak()
#head[02　证明的起点][两个相邻位置就能消除错误]

固定减法为减 1，允许有限种除法，除数都至少为 2。若石堆能用一次除法走到零分，就在它下面画一个实心点。空心点表示没有这种除法，但仍可能有通往非零分的除法。

#block(width: 100%, inset: (x: 8pt, y: 9pt), fill: paperblue)[
  #set align(center)
  #grid(columns: (1fr, .35fr, 1fr), row-gutter: 5pt,
    [$m$], [], [$m+1$],
    [#circle(radius: 5pt, fill: mark)], [$arrow.r$], [#circle(radius: 5pt, stroke: 1.4pt + mark)],
    [#text(weight: 660)[所有猜测都非零]], [], [#text(weight: 660)[所有猜测都为零]],
    [#small[除法选项里已有 0]], [], [#small[所有选项都没有 0]])
]

*为什么能一直对齐？* 因为再下一步只用到刚算出的同一个分值，以及两边相同的真实除法分值。这条理由可以不断重复。

#sub[怎样保证实心点先出现，又会中断？]

假设实心点最多连续出现 $r$ 个，允许的除数之一为 $d$。

#enum(spacing: 6pt,
  [每 $r+2$ 个连续石堆中，至少一个为零分。假如全非零，从第二个起都得靠除法提供零分，就有 $r+1$ 个连续实心点。],
  [在起点之后最多 $d$ 步就会遇到 $d q$。在 $q$ 到 $q+r+1$ 之间选一个零分堆，乘回 $d$，得到一个距起点最多 $d(r+2)$ 步的实心点。],
  [再往后至多 $r$ 步必遇到空心点。结合上面的两格论证，所有猜测都已正确。])

#note[所以总上界是 $d(r+2)+r$。若除数集合有限非空，最小公倍数为 $M$，每 $M$ 个位置都有一个除以 $M$ 余 1 的位置。取 $r=M-1$，就证明了*任意有限种除法*都能收敛。]
#source("IMark/Bound.lean", "IMark.convergence_of_runBound")

#pagebreak()
#head[03　最优步数][从 13 步压到 12 步]

回到除以 2、3、5 的游戏。两个零分堆不能相邻，所以同一个除数画出的两个实心点至少相隔 4。三个除数无法覆盖连续四格。取 $r=3$、$d=2$，代入上一页的公式得到 13 步。

#sub[如果第 12 步仍可能算错]

设起点为 $a$。偏移 1 到 12 内不能出现“实心后接空心”。因此前 9 格全得是空心，否则末尾至少连续 4 格实心。

第一个偶数必须在偏移 2 处。若在偏移 1，前 9 格就有五个偶数。它们的商是连续五个数，其中必有零分，和全空心矛盾。写 $a+2=2q$。于是 $q$ 到 $q+3$ 都非零，$q+4$ 必为零。由此得到两段连续实心点。

#align(center)[$q+1, q+2, q+3 quad "和" quad u, u+1, u+2 quad (u=2(q+4)).$]

$u+1$ 是奇数。$u+2$ 除以 2 会走到 $q+5$，它紧邻零分堆，必非零。于是这两格只能用 3 和 5。检查模 30 的余数后只剩下四种。

#block[
  #set text(size: 9.6pt)
  #table(columns: (1.1fr, 2.8fr), align: (center, left), stroke: none, inset: 4.7pt, fill: gridfill,
    ..heads([$q mod 30$], [不能成立的原因]),
    [0], [$q+1$ 没有合法除数。],
    [13], [$q+1$ 和 $q+3$ 只能用 2，却仅相隔 2。],
    [15], [$q+2$ 没有合法除数。],
    [28], [$q+1$ 没有合法除数。])
]
#note[四种情况都与实心点的要求矛盾。这就证明了 12 步足够。第一页的具体例子又证明了 11 步不够。]
#source("IMark/Extreme.lean", "IMark.bound235")

#pagebreak()
#head[04　两种除法的完整判定][减法步长也可以改变]

现在每次只能拿走固定的 $s$ 颗，或整除 $d$、$e$。由于减法一次跨 $s$ 个位置，开头要猜连续 $s$ 个分值，之后按除以 $s$ 的余数分开追踪。

#note[*收敛的充要条件*　至少有一个除数与 $s$ 互质。两个数互质，指它们的最大公约数是 1。]

#sub[四个位置为什么足够？]
设 $e$ 与 $s$ 互质。任取 $a$，在 $a$ 和 $a+s$ 里至少有一个数 $x$ 不能被 $e$ 整除。假设下面四个位置都是实心点。

#block(width: 100%, fill: paperblue, inset: (x: 6pt, y: 9pt))[
  #set align(center)
  #grid(columns: (1fr, .4fr, 1.1fr), row-gutter: 6pt,
    [#small[只能由 $d$ 标记]], [], [#small[只能由 $e$ 标记]],
    [$x$], [$arrow.r$], [$x+d s$],
    [$x+e s$], [$arrow.r$], [$x+d s+e s$])
]
左列都不能用 $e$，所以只能由 $d$ 标记。同一行的两格相隔 $d s$，若都由 $d$ 标记，商就会是两个相隔 $s$ 的零分堆，矛盾。于是右列只能由 $e$ 标记，但它们相隔 $e s$，再次矛盾。

这就限制了实心点的连续长度。由于 $e$ 与 $s$ 互质，每条余数序列都能遇到 $e$ 的倍数。套用第 2 页的论证，就能保证纠错。

#sub[如果两个除数都不与步长互质]
所有 $1+k s$ 都不能用这两种除法。从 $1+s$ 开始分别猜 0 与 1，这两套猜测会始终交替错开。例如减 6、除以 4 或 9 就是这种情况。
#source("IMark/TwoDivisors.lean", "IMark.classification_two")

#pagebreak()
#head[05　双步长的分值公式][不用从零算到目标]

换一套规则。每步可以减 1、减 2，或在整除时除以 2、3。前 13 个分值从石堆 0 开始依次为

#align(center)[#text(font: mono, size: 12pt, weight: 700)[0 1 2 0 1 2 3 0 2 1 0 2 #text(fill: hot)[4]]]

再往后，设石子数为 $m$。如果它除以 3 余 1 或 2，分值就分别是 0 或 1。对于 3 的倍数，先把 $m$ 除以 3，再把商里的因子 2 和 3 全部除掉。

#block(fill: paperblue, width: 100%, inset: 10pt)[
  #align(center)[$m = 3 dot 2^u dot 3^v dot w, quad gcd(w,6)=1.$]
  若 $w$ 为 5 或 11，从分值 3 开始，否则从 2 开始。把 2 和 3 互换 $u+v$ 次，得到最终分值。
]

*例子*　$1080=3 dot 2^3 dot 3^2 dot 5$。剩下的是 5，从 3 开始，翻转五次，得到 2。最初除以 3 的那一次不计入翻转次数。

#sub[公式怎样通过检查？]
逐项核验前 39 个位置。之后，3 的倍数前面两格恰好有 0 和 1。把商乘 2 或乘 3，公式里的奇偶性都会翻转。Lean 分别检查了每种合法除法，再证明这个满足递推式的解是唯一的。

#note[先手必败的堆数恰好是 *0、3，以及从 7 起每次加 3*。整个无限序列中，分值 4 只在 12 颗时出现。此时减 2 到 10 颗就能把零分堆留给对手。]
#source("IMark/PairFormula.lean", "IMark.Pair.formula / Pair.reply_sound")

#pagebreak()
#head[06　结果对照][哪些步数已经最优？]
#text(size: 10.3pt)[Nivasch 与 Rubinstein 的论文在表 1 中报告了起点不超过一百万时的实验结果。下面 11 行均已证明上界，并用最后一列的起点证明再少一步就不够。]

#block[
  #set text(size: 9.3pt)
  #table(columns: (1.1fr, 1.5fr, 1.35fr, 1.2fr, 1.25fr), align: center + horizon, stroke: none,
    inset: (y: 4.4pt, x: 2pt), fill: (x,y) => if x == 3 and y > 0 {cool} else {gridfill(x,y)},
    ..heads([减法], [除法], [原证明上界], [最优步数], [反例起点]),
    [1], [2、3], [64], [*10*], [60],
    [1], [2、4], [19], [*5*], [4],
    [1], [2、5], [23], [*10*], [46],
    [1], [3、4], [149], [*14*], [795],
    [1], [3、5], [231], [*13*], [5,781],
    [1], [4、5], [406], [*18*], [5,768],
    [2], [2、3], [—], [*14*], [2],
    [2], [3、4], [—], [*18*], [3],
    [3], [2、3], [—], [*24*], [4,357],
    [1、2], [2、3], [—], [*21*], [1],
    [1], [2、3、5], [—], [*12*], [28,066])
]
#small[横线表示原表未列证明上界。第一列有两个数时，任选其一。]

#sub[21 步为什么要限定合法初值？]
#text(size: 10.3pt)[论文规定，每格的猜测值不超过它的走法数。空堆没有走法，只能猜 0。从 1 颗开始猜 $(0,0)$，到 21 颗时算出 3，真实分值是 2，相差 20 个位置仍算错。第 21 步保证纠正。如果允许从空堆开始猜 $(1,1)$，最优上界就变成 22。]

#sub[两组已有的不收敛结果]
#text(size: 10.3pt)[减 2、除以 2 或 4，以及减 1 或 3、除以 2 或 3，均不收敛。原文已给出理由，本项目将其形式化。]
#source("IMark.lean", "IMark.table_one / IMark.other_rows")

#pagebreak()
#head[07　仍然开放的问题][一百万以后的反例]

原表还有两项标了星号。作者观察到，随着搜索范围扩大，测出的最大步数还在增加。这两组游戏都允许除以 2 或 3。我们将开头的分值分别全猜 0 和全猜 1。

#block[
  #set text(size: 9.4pt)
  #table(columns: (1.1fr, 1.15fr, 1.65fr, 1.65fr, 1.25fr), align: center + horizon, stroke: none,
    inset: (y: 6pt, x: 2pt), fill: (x,y) => if x == 4 and y>0 {warm} else {gridfill(x,y)},
    ..heads([减法], [原记录], [起点], [仍不同处], [新下界]),
    [1、4], [6,551], [9,410,922], [9,438,277], [*27,356*],
    [2、3], [5,816], [12,483,196], [12,510,067], [*26,872*])
]

#note(color: hot, bg: warm)[这两行只证明了*下界*。若有统一上界，它必须至少这么大。是否有一个有限的统一上界，仍有待研究。]

#sub[读者怎样复核？]
Lean 会检查无限情形的推理。对于较大的反例，只记录每个位置是否为零分，分块验算整个递推式。生成候选记录的程序即使算错，也无法让错误证书通过。

#block(fill: paperblue, width: 100%, inset: 9pt)[
  #set text(font: mono, size: 9pt)
  #raw("lake build\nlake env lean Audit.lean\nlake env lean --run Demo.lean", block: true)
]

#text(size: 9.7pt)[这些命令在项目根目录执行。#link(src("VERIFY.md"))[复核指南]还列出了独立检查器的使用方法。#link(src("NOTE.md"))[英文证明说明]给出更完整的推导。]

#v(5pt)
#small[*主要来源*　G. Nivasch 与 O. Rubinstein，#link(paper)[A convergence technique for the game i-Mark]，Theoretical Computer Science 1057 (2025), 115557，特别是第 2 节、表 1 和第 5 节。]

#small[2026-12-31　·　AI 辅助研究记录。证明已由机器核验，尚未经过独立同行评审。查重范围和相关工作见#link(src("PRIOR-ART.md"))[文献记录]。]
