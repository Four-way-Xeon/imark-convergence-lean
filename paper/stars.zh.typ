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
#set document(title: "起点只差一格，错误多走百万步", author: "Four-way-Xeon · AI 辅助研究记录",
  description: "i-Mark 表 1 的两条星号记录、同步判据与无限族分类。")
#set text(font: ("Noto Sans SC", "Libertinus Serif"), weight: 420, size: 11.4pt, fill: ink, lang: "zh")
#set par(leading: 0.78em, spacing: 0.88em, justify: true)
#set page(width: 154mm, height: 199mm, margin: (x: 14mm, top: 18mm, bottom: 17mm),
  header: [
    #set text(size: 8.2pt, weight: 620, fill: dim)
    #link(repo)[#text(fill: mark)[i-Mark]　 /　表 1 的两颗星]
    #h(1fr)#text(font: mono, size: 8pt)[LEAN 4.37.1]
    #v(3pt)#line(length: 100%, stroke: .6pt + linegray)
  ],
  footer: context [
    #line(length: 100%, stroke: .6pt + linegray)
    #v(1pt)
    #set text(size: 8pt, fill: dim)
    #link(repo)[Four-way-Xeon　/　imark-convergence-lean]
    #h(1fr)#text(fill: mark, weight: 650)[#counter(page).display(n => if n < 10 { "0" + str(n) } else { str(n) })　/　15]
  ])
#show link: set text(fill: mark)
#show strong: set text(weight: 720)
#let head(label, title) = [
  #text(fill: mark, weight: 650, size: 9.5pt, tracking: .04em)[#label]
  #v(2pt)
  #block(width: 100%)[#text(weight: 750, size: 20pt, tracking: -.03em)[#title]]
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


#let ref(file, decl) = source("IMark/Research/" + file + ".lean", decl)
#let words = src("WORDS.md")
#let mt(..args) = block(width: 100%)[
  #set text(size: 9.6pt)
  #table(align: center + horizon, stroke: none, inset: (x: 3pt, y: 5pt),
    fill: gridfill, ..args)
]

#head[01　表 1 的两个星号][起点只差一格，错误多走百万步]

从某个石堆开始，先猜几格分值，再照规则往后算。起点往右挪一格，原来只要 7 步或 11 步就能纠正的胜负判断，竟然能错到三百多万步以后。

#v(4pt)
#grid(columns: (1fr,1fr), gutter: 7pt,
  block(fill: cool, inset: 9pt, width: 100%)[
    #small[减 1 或 4　／　除以 2 或 3] \
    #stat[3,694,354][完整分值统一界的必要下限]
  ],
  block(fill: paperblue, inset: 9pt, width: 100%)[
    #small[减 2 或 3　／　除以 2 或 3] \
    #stat[3,926,109][完整分值统一界的必要下限]
  ])
#sub[这两个数是怎样得到的？]

固定起点 $a$，从第 0 步开始计数。让所有人随意填写合法初值。对每个石堆的胜负从此永远一致，最早要等 $T(a)$ 步。要求每个分值都一致，最早要等 $F(a)$ 步。下面三行都已求得精确值。

#align(center)[$A=floor(3^79 / 64) quad B=5 dot 2^63 dot 3^92$]
#mt(columns: (0.9fr,1.7fr,1fr,1.3fr,1.3fr),
  ..heads([减法], [起点 $a$], [$T(a-1)$], [$T(a)$], [$F(a)$]),
  [1、4], [$A-219353$], [7], [3,694,346], [*3,694,354*],
  [2、3], [$B-2204474$], [11], [3,149,506], [3,149,508],
  [2、3], [$3B-2300981$], [11], [3,926,101], [*3,926,109*])

#note(color: hot, bg: warm)[
  *两个星号仍未判定。* 原问题要求所有起点共用一个有限的上界。只要存在这样的界，它就必须涵盖表中的每一行。再大的有限例子也不能单独排除上界。
]

#small[问题来自 #link(paper + "#page=8")[Nivasch 与 Rubinstein 的论文表 1]。本讲义配有可点击的 Lean 证明。]
#source("IMark/Extremes.lean", "Stars.necessary14  /  necessary23  /  exact_full_times")

#pagebreak()
#head[02　亲手算一次][胜负先纠正，分值还会错]

两人轮流走。每次按所选规则拿走一些石子，或者把石子数除以 2 或 3，要求堆数为正且能整除。轮到自己无路可走就输。给每堆打分时，先列出一步能到达的所有分值，取其中缺少的最小非负整数，记作 $G(n)$。零分意味着先手必败。

#sub[从 14 颗开始，允许拿走 2 或 3 颗]

先猜 14、15、16 这三堆都是 0。每个猜数必须在 0 和该堆合法走法数之间。以后，做减法时读自己写的数，做除法时始终查真实分值。

#block(width: 100%)[
  #set text(size: 8.5pt)
  #let row(s) = s.clusters().map(t => [#t])
  #table(columns: (1.7fr,) + (1fr,)*14, align: center + horizon, stroke: none,
    inset: (x: 0pt, y: 5.5pt),
    fill: (x,y) => if y == 0 {ink} else if x == 0 {paperblue} else if x <= 3 {warm} else if x == 7 or x == 11 {rgb("#fbe6da")} else if x >= 12 {cool},
    ..heads([堆数], ..range(14,28).map(i => [#i])),
    [真实], ..row("22001130213001"),
    [猜测], ..row("00011200112001"))
]

#small[浅橙色是三格初值。另两处橙色标出最后一次胜负错误、最后一次分值错误。]

*17 颗时*，不能整除。减法能读到的两个猜数都是 0，于是填 1。真实的两个分值都是 2，应填 0。

*20 颗时*，猜成 0，真实是 3。此后胜负一直正确。到 24 颗，猜成 2，真实是 3，两边都判断先手能赢。

#note[到了 25、26、27 颗，连续三格的分值都相同。再往后，减法能读到的值一致，除法查的是同一份真值，所以再也不会分开。]

#small[小例子只比较了一种猜法。要证明统一界，需要同时控制每个起点的每种合法猜法。]
#source("IMark/LongGame.lean", "Follows  /  Legal  /  PaperBound.tail")

#pagebreak()
#head[03　挪动起点的代价][一格初值怎样留下百万步痕迹]

记较大的减法步长为 $v$。从 $a-1$ 开始，允许填写的最后一格是 $a+v-2$。从 $a$ 开始，填写范围恰好多覆盖了右边那一格。

#block(fill: paperblue, inset: 8pt, width: 100%)[
  #set text(size: 9.5pt)
  #let seed = [自填]
  #table(columns: (1.45fr, 1fr, 1fr, 1fr, 1.4fr, 1fr), stroke: none,
    align: center + horizon, inset: 4pt,
    fill: (x,y) => if x == 4 and y == 1 {cool} else if x == 4 and y == 2 {warm},
    [减 2、3], [$a-1$], [$a$], [$a+1$], [$a+2$], [$a+3$],
    [早一格], seed, seed, seed, [*必非零*], [递推],
    [晚一格], [—], seed, seed, [#text(fill: hot)[*自填*]], [递推])
]
在下面两个早期例子里，$a+v-1$ 都能通过除法走到零分。因此，如果这一格靠递推算，它一定非零。把它纳入初值后，填零也是合法的。

#mt(columns: (1fr,2.5fr,1fr,1.5fr),
  ..heads([减法], [起点 $a$], [$T(a-1)$], [$T(a)$]),
  [1、4], [492,988,955,489,610], [21], [1,271,751],
  [2、3], [3,837,374,544], [3], [1,146,440])

令 $f$ 为任一猜测轨迹，$t=a+T(a)-1$。两例都满足

$ f(t) = 0 quad arrow.l.r.long quad f(a+v-1) = 0. $

两处的真实分值都非零。如果最后一格填了零，从百万步以后的胜负上，仍能读出这一次错误。再往后一步，所有人的胜负预测都永远相同。

#note[*连续挪动起点也有规律。* 起点再向右移动 $j$ 格，纠正时间恰好减少 $j$ 步。第一组可连续取 $0 <= j <= 1 271 715$，第二组可取 $0 <= j <= 1 146 412$。]

#ref("SparseBounds", "Sparse.adjacent14  /  Sparse.adjacent23")
#ref("SparseIntervals", "Sparse.interval14  /  Sparse.interval23")

#pagebreak()
#head[04　再追八步][最后一格也能反着读]

回到第 1 页的三个起点。记 $m=a+T(a)-1$，这是最后一处可能猜错胜负的石堆。三例的真实分值 $G(m)$ 都是零。对任何按规则更新的轨迹 $f$，现在有

#note[
  #align(center)[$ f(m) = 0 quad arrow.l.r.long quad f(a+v-1) != 0. $]
  最后一格初值只要填非零，在 $m$ 就会填零。若最后一格填零，在 $m$ 就会填非零。其他初值怎样填都改变不了这一点。
]

#sub[第一行，胜负差异怎样变成分值差异？]

#mt(columns: (1.7fr,1fr,1fr,1fr,1.35fr),
 ..heads([末格初值], [$m$], [$m+4$], [$m+8$], [$m+9$ 起]),
 [填零], [1], [2], [#text(fill: hot)[*1*]], [全部一致],
 [填非零], [0], [1], [#text(fill: mark)[*3*]], [全部一致])

从 $m+1$ 开始，每一格都已猜对胜负。到了 $m+8$，两种猜法都认为先手能赢，仍分别填 1 和 3。随后四格的分值逐格相同，于是永远相同。这就得到 $F(a)=T(a)+8$。

#sub[另两行也能精确检查]

第二行的最后分歧在 $m+2$，可能填 3 或 1。第三行的最后分歧在 $m+8$，可能填 2 或 3。每一行都有合法猜法实现这两个值。

#small[只需递归验证除以 2、3 后用到的短区间，区间相遇时共用结果。大起点本身无须从头遍历。#link(src("RAYS.md"))[样本与独立复算]]
#ref("SparseFull14", "Sparse.ray_numerical14")
#ref("SparseFull23", "Sparse.ray_numerical_full23  /  triple_numerical_full23")

#pagebreak()
#head[05　缩小问题][只猜一种初值，只看一位信息]

把每个分值压缩成一位。$P(m)=1$ 表示轨迹在 $m$ 猜零分。再从真实分值生成输入 $H(m)$。如果能从 $m$ 通过一次合法除法走到零分，就写 1，否则写 0。对于减法步长 $u$ 和 $v$，每次更新只看三项。

#block(fill: paperblue, inset: 8pt, width: 100%)[
  #set align(center)
  #grid(columns: (1fr,1fr,1fr), row-gutter: 6pt,
    [$P(m-u)$], [$P(m-v)$], [$H(m)$],
    [#small[短减法]], [#small[长减法]], [#small[除法真值]])
  #v(3pt)
  #text(weight: 680, fill: mark)[三个输入全是 0 时输出 1，其他情况都输出 0。]
]

#sub[一条等价定理]

能否找到一个数 $c$，使得对所有起点，从第 $c$ 步起，*初值全部填零* 的轨迹都判断对胜负？Lean 证明，这个问题与原论文的完整分值统一收敛问题有相同答案。

#mt(columns: (1.1fr,2fr,1.6fr),
  ..heads([减法], [若全零猜法按时猜对胜负], [完整分值最迟纠正]),
  [1、4], [从第 $c$ 步起], [$c+493$],
  [2、3], [从第 $c$ 步起], [$2c+685$])

*从一位到所有分值。* 知道零分位置后，再标记哪些位置等于 1，继续向上。因为合法走法至多四种，分值最多为 4。局部反证限制了第 1 层的错误可以怎样延续，随后一个有限检查排除了高分错误的长距离传播。

#note[反过来，若完整分值在 $c$ 步内必然纠正，全零猜法也一定在 $c$ 步内猜对胜负。这个方向不增加步数。]
#source("IMark/Stars.lean", "Stars.one_guess  /  Stars.from_guess14  /  Stars.from_guess23")
#pagebreak()
#head[06　每个起点只测一次][能把“以后都对”换成“此处对”吗？]

可以。令 $X_a$ 是从 $a$ 起初值全填 0 的轨迹，$Y_a$ 的初值则全填 1。选定下表任意一行，固定一种比较方式。

#note[
  *完整分值有统一界*　等价于　*存在一个共同的延迟 $d >= 36$，在每个 $a >= v$ 处都通过一次比较。*
]

#mt(columns: (1.1fr,1.5fr,1.7fr),
  ..heads([模式], [左边是否零分], [右边是否零分]),
  [真实值], [$X_a (a+d)$], [$G(a+d)$],
  [常数初值], [$X_a (a+d)$], [$Y_a (a+d)$],
  [相邻起点], [$X_a (a+d)$], [$X_(a+1) (a+d)$])

两边答案相同就通过。最后一行读取同一堆，右边只走了 $d-1$ 步。若所有起点都通过，完整分值界第一局可取 $d+697$，第二局可取 $2d+1093$。

#sub[只测 60 个起点，会发生什么？]

以第 1 页三行为例，从各自的 $a$ 加上下表偏移开始，取连续 60 个起点。每列都给出该组首次全部通过的精确延迟。

#mt(columns: (0.9fr,1fr,1fr,1fr),
  ..heads([首个起点], [真实值], [常数初值], [相邻起点]),
  [$a+12$], [3,694,316], [3,694,333], [3,694,326],
  [$a+14$], [3,149,487], [3,149,492], [3,149,489],
  [$a+5$], [3,926,096], [3,926,095], [3,926,094])

#small[首次通过只限这组起点和该次比较。用第 36 至 39 步的四位判断两条猜法是否进入不同的后续，再查两类后续在检测位置是否仍不同，就能复核表中的每一项。#link(src("ONEBIT.md"))[证明思路与复算]]
#ref("OneBit","uniform_iff_adjacent  /  local_test")
#ref("OneBitTimes","Batch.times14  /  times23  /  timesTriple")
#pagebreak()
#head[07　一段真实输入][17 位足以重置，等待却很长]

保留最近 $v$ 格胜负。第一组要求四格中没有相邻零分，任意初值更新三次后就满足。第二组允许全部三格历史。若两份历史对今后所有相同输入都给出一样的输出，就归为同一个状态。能把所有允许状态汇成一个的输入叫 *重置词*。

#sub[把石堆编号变成一串数字]

在减 2 或 3 的游戏里，检查 24,204 到 24,220 这 17 堆。只有下图的四处能通过除法走到零分。下排给出相对第一堆的偏移量。

#block(width: 100%, fill: paperblue, inset: (x: 5pt, y: 8pt))[
  #set align(center)
  #grid(columns: (1fr,)*17, row-gutter: 4pt, align: center,
    ..range(17).map(i => if i in (0,4,14,16) {
      text(fill: hot, weight: 750, [1])
    } else { text(fill: dim, [0]) }),
    ..range(17).map(i => text(size: 8pt, fill: dim, [#i])))
]
四处的堆数除以 5，余数依次是 4、3、3、0。合并相邻重复项得到 4、3、0。相邻两项相减再取模 5，得到 $(4,2)$，恰好是能让这组游戏重置的四种相邻差值对之一。

#mt(columns: (1.05fr,1.3fr,1.4fr,1.2fr),
  ..heads([减法], [稳定状态数], [最小重置词数], [最长词]),
  [1、4], [7], [39], [33 位],
  [2、3], [5], [13], [17 位])

#note[“最小”指删去前后若干位之后，剩下的任何更短连续片段都不能重置。两份清单中的每个词都在真实输入里出现过。]

*词很短，等待可以很长。* 第二组中，连续 3,926,100 次更新都未完整出现清单中的任何词。统一界存在，当且仅当有一个固定长度 $L$，让每段长度为 $L$ 的更新都完整包含本组的某个词。

#small[#link(words)[查看全部 52 个词与对应堆数]　·　#link(src("IMark/Research/Dictionaries.lean"))[查看两个方向的证明]]

#pagebreak()
#head[08　换一个角度][把错误的传播画成路径]

从石堆 $s$ 到石堆 $t$ 画一条箭头，表示在 $s$ 填零会迫使 $t$ 也填零。把这些箭头首尾相接，就能追踪一格初值能影响多远。最后要落在 *真实分值非零* 的位置，才看得见错误。

#sub[减 2 或 3 时，只有三种箭头]

每条边都要求终点 $t$ 的除法输入 $H(t)=0$。以下列出额外条件。

#mt(columns: (1fr,1.5fr),
  ..heads([从 $s$ 走向], [还需检查]),
  [$s+4$], [$H(s+1)=1$],
  [#text(fill: mark)[*$s+5$*]], [无需额外条件],
  [$s+6$], [$H(s+4)=1$])

为什么能走 5？在初值末格或其后的位置 $s$ 填零，$s+2$ 和 $s+3$ 都只能填非零。到了 $s+5$，两种减法都走不到零分，除法也走不到，就只能再填零。

#sub[减 1 或 4 时，可以做有限检查]

考察 $1 <= t-s <= 57$。固定在 $s$ 填零，前面三格的胜负共八种可能。读完对应的真实除法输入后，若八种情况都迫使 $t$ 填零，就画一条箭头。

#note[*两组的判据完全平行。* 取 $s >= v-1$，让 $s$ 作为初值末格。存在跨度 $t-s$ 任意大、终点真实非零的路径，当且仅当原游戏没有统一界。反向推导要证明长分歧一定能追溯到此类路径。]

#small[第 3 页两例的路径都从最后一格初值出发。Lean 还证明，若要到达指定终点，不存在更早的合法路径起点。]
#ref("Turns14", "Turns14.no_bound_iff_paths")
#ref("TurnsGame", "Turns.no_bound_iff_paths23")

#pagebreak()
#head[09　先放宽一个要求][每个起点分别等，能等到吗？]

如果允许纠正时间随起点变化，就得到 *逐点收敛* 问题。对两组游戏，已经证明下面两句话等价。

#note[
  每个起点的每组合法猜测最终都能恢复真实分值。\
  #align(center)[$arrow.t.b$]
  在 5 的倍数中，有无穷多个真实分值为零的石堆。
]

*为什么会出现 5？* 两种减法步长相加恰好是 5。在初值末格或其后填零，若向后 5 格处不能通过除法走到零分，那一格也只能填零。若晚期所有 5 的倍数都非零，取足够晚的 5 倍数作最后一格初值并填零，错误就能每隔 5 步一直传下去。

反方向要比较同一区间在一半和三分之一尺度上的变化。还有更强的结论。上框的 5 换成 10、15、20、30 或 *60*，等价仍然成立。也可改为要求连续三个零分 5 倍数的组合出现无穷次。

#sub[固定起点和猜法，胜负只查一处]

#mt(columns: (1fr,3.3fr),
  ..heads([减法], [绝对堆数 $C(a)$]),
  [1、4], [2,754,990,144 $a$ + 275,548,619,849],
  [2、3], [17,006,112 $a$ + 1,711,635,253])

取不小于 $C(a)$ 的第一个 5 倍数。如果该处胜负猜对，那么从 $C(a)$ 起每一处胜负都对。如果猜错，那么从 $C(a)$ 起每一个 5 倍数都会猜错。计算该处真值仍可能很费时。

#small[这条检验针对胜负。能否把对起点的依赖完全去掉，以及上述两句等价命题本身的真假，仍未解决。]
#small[#link(src("MARKS.md"))[三连与 60 倍数的证明思路]　·　#link(src("IMark/Research/FiveTest.lean"))[五倍数判据]]
#ref("LinearStop", "Stars.test_one_heap")

#pagebreak()
#head[10　逐点判据][每 30 个石堆，只看其中一个]

例如第二局，只需看第 17、47、77、107 堆，依此类推。

#note[
  固定下面任意一个余数 $h$。相应游戏逐点收敛，当且仅当这一列出现无穷多个*必胜*局面，即 $G(30n+h) != 0$。
]

#mt(columns:(0.9fr,3.3fr),
  ..heads([减法],[可单独使用的余数]),
  [1、4], [1、4、6、11、16、19、21、24、29],
  [2、3], [17、23])

#sub[从零分的 5 倍数找到这一列]

以第二局为例，取 $k >= 8$。假如 $180k,180k+5,dots,180k+175$ 这 36 个石堆里有一个零分，就必有一个 $n$ 使 $G(30n+17) != 0$，并且

#align(center)[$a k - 1 <= n <= a k+a, quad a in {2,3,4,6,12}.$]

候选编号至多 37 个。若全部零分，就与游戏规则矛盾。只要零分的 5 倍数无穷多，第 17 列的必胜位置也无穷多。

反过来，如果逐点收敛失败，真实输赢最终遵循已证明的例外规律。第 17 列会从某个位置起全部零分。

#sub[还能排除统一界吗？]

若有统一界，表中各列的必胜比例都必须从某处起高于一个固定正数。任一列的必胜比例能在任意晚处逼近零，就能排除统一界。实际下密度仍未确定。

#small[#link(src("COLUMNS.md"))[各列的显式上限、计数下界与证明]]
#ref("Column14","pointwise_iff  /  pointwise_iff_ten_one")
#ref("Sample30","pointwise_iff_17  /  pointwise_iff_23")
#pagebreak()
#head[11　两个计数判据][一直猜不对，会错多少？]

固定一条按规则更新的猜测轨迹。在连续 $N$ 个石堆中，数一数有多少次把胜负猜错。两组规则都只有下面两种可能。

#grid(columns: (1fr,1fr), gutter: 7pt,
  block(fill: cool, inset: 9pt, width: 100%)[
    #small[胜负最终全部猜对] \
    #stat[0%][长区间的错误比例趋于零]
  ],
  block(fill: warm, inset: 9pt, width: 100%)[
    #small[胜负始终未能永久纠正] \
    #text(size: 21pt, fill: hot, weight: 710)[70%] \
    #small[长区间的错误比例趋于七成]
  ])

在第二种情形中，实际错误次数与 $0.7N$ 的差至多是某个常数乘以 $1+log_3 N$。常数可以随猜法变化，和区间起点无关。所以只要能找到任意长、至少猜对一半的区间，就能断定这条轨迹最终会猜对所有胜负。

#sub[如果只统计真实分值呢？]

记 $A(N)$ 是从 0 到 $N-1$ 里真实分值为零的石堆个数。考察 $L(N)=2N+7-5A(N)$。对每组游戏，以下两种情形恰有一种成立。

#note[
 *逐点收敛。* $frac(L(N), log_3 N)$ 趋于正无穷。\
 *逐点失败。* $L(N)$ 与 $p log_3 N$ 只相差有界的量。第一组的 $p$ 为正的 10 的倍数，第二组为 15 或至少 25 的 5 的倍数。
]

#small[第一条判据说的是一条猜测轨迹，第二条说的是全部起点。这些定理没有预设真实游戏落在哪一种情形。#link(src("COUNTS.md"))[计数证明思路]]
#ref("WrongDensity", "Wrong.alternatives  /  Wrong.settles_iff_half")
#ref("OutcomeSlope", "Stars.slope_dichotomy  /  Stars.pointwise_iff_superlog")

#pagebreak()
#head[12　给猜法打分][只猜对一半，能保证以后全对？]

给每条猜法一个共同期限 $N$。从第一格初值开始，它可以自己选择长度 $m$，其中 $1<=m<=N$。计算前 $m$ 格的胜负错误数 $E$。分值 1 错猜成 3 不扣分，零分错猜成 1 才扣分。

#note[
 *两组游戏中，下列两件事等价。* \
 存在对所有起点、所有合法猜法都有效的统一收敛界。\
 存在共同期限 $N$，让每个起点的每条合法猜法都能选出至少猜对一半胜负的非空前缀。
]

#mt(columns: (1fr,1.7fr,1.55fr),
  ..heads([减法], [由 $N$ 恢复的完整分值界], [还可放宽的通过条件]),
  [1、4], [$N+22713$], [$108E < 55m$],
  [2、3], [$2N+8209$], [$36E < 19m$])

#small[中列按至少猜对一半计算。右列也给出等价条件，但恢复完整分值时使用另一组常数。]

#sub[为什么一次通过可以反复使用？]

假如从 $a$ 开始的猜法在第 $m$ 格通过检查，就从 $a+m$ 处继续，把接下来的几格当作初值。因为除法一直读取真值，这仍是合法猜法，所以又能找到一段至少猜对一半的前缀。两段相加，仍至少猜对一半。

把这些小段拼到长度首次达到 22,221 格或 3,763 格，超出门槛的长度小于 $N$。Lean 已证明，达到门槛时若还没有永久合流，错误一定超过一半。最后用胜负恢复完整分值。

#small[如果找不到共同期限，却能让每条合法猜法各自通过一次，就恰好得到逐点收敛。这里始终要求覆盖全部起点。#link(src("ACCURACY.md"))[严格比例与证明细节]]
#ref("AdaptiveAccuracy", "uniform_iff_adaptive_half  /  AdaptiveHalf.bound")
#ref("SplitCount", "majority14  /  majority23")

#pagebreak()
#head[13　用计数找反例][30 格里恰好九个零分]

取任意连续 $N$ 堆，记真实零分堆数为 $Z$。两局都已经无条件证明

#note[
 #align(center)[$3N <= 10Z+144 quad "且" quad 5Z <= 2N+6.$]
 区间越来越长时，零分比例的极限点都在 30% 到 40% 之间。若存在统一界，比例和两端都必须保持正距离。
]

#sub[怎样才能逼近 30%？]

能在越来越长的区间逼近 30%，等价于能从某个 6 的倍数开始，一块紧接一块，连续拼出任意多块下表所列的 30 格图案。每块的偏移从 0 数到 29。两局都先占据 0、5、10、15、20、25，再按表补齐三个零分。

#mt(columns:(1fr,1.3fr,2fr),
 ..heads([减法],[额外必选],[每对各选一格]),
 [1、4],[13],[3 或 7，22 或 23],
 [2、3],[19 和 29],[9 或 11])

#small[每一块必须恰好有这九个零分，其余全部非零。各块的选法可以不同。哪些排列确实会出现，还要看商数行的真值。]

#sub[缩小一半，密度反而接近上端]

若这样的组合能任意长，任取正整数 $k$，就能找到一个 $x$，使从 $2x$ 开始的 $1440k$ 格中恰有 $432k$ 个零分。同时从 $x$ 开始的 $k$ 块 720 格里，每块各自至少有 276 个或 282 个零分，比例超过 38% 或 39%。

#small[能否真的构造任意多块，仍然未知。若能做到，就能排除统一收敛界。#link(src("COUNTS.md"))[双边计数与频率]]
#ref("Tiles14", "Tiles14.sharp_iff")
#ref("HalfTiles23", "HalfTiles23.sharp_iff")

#pagebreak()
#head[14　一般有限规则][预先排一张表，每次只问一位]

允许任意有限非空的正减法集合和任意有限的除数集合。除数都大于 1，也可以没有除法。记最大减法步长为 $w$。

#note[
  可以在选择延迟前，按规则生成一张周期为 $P$ 的表。每行给出两组 $w$ 格初值和一个分值 $h$。从起点 $a$ 出发时使用对应行，初值若超出合法范围就截到上限。
]

#sub[只问“这里等于 $h$ 吗？”]

把两条猜法称为 $f$ 和 $g$。存在完整分值统一界，当且仅当有一个延迟 $T$，使每个起点 $a$ 的两条猜法都给出相同答案。

#align(center)[$f(a+T)=h quad arrow.l.r.double quad g(a+T)=h$]

若所有起点通过，$T+2P$ 就是完整分值统一界。也可以用真实分值取代右边的猜法。两款星号游戏可用第 6 页更简单的版本。

#sub[为什么能事先把初值选好？]

#strong[第一步，数有多少种可能。] 把分值和除法输入一起记下来。两条除法路径如果乘积相同，取整后的商数也相同。把它们合并，任意长度的片段都能用短得多的记录表示。

#strong[第二步，覆盖全部目标。] 把连续 $w$ 格组成一组，枚举可能出现的两组初值和一组检测目标。用计数证明存在一张表，让每种组合都能在两个周期内连续命中 $w$ 格。这样就能把检测处的一位相等，变成连续 $w$ 个完整分值相等。

#small[Lean 还给出了有限枚举生成器。表的理论规模极大，本文只实测了小例子。这个判据保留了对所有起点的要求。#link(src("PROBES.md"))[一般定理与规模估计]]
#ref("ProbeGenerator","generateTable_ok  /  uniform_iff_generated")
#ref("ProbeWindows","generated_pointwise  /  uniform_iff_frequent")
#pagebreak()
#head[15　一个完整分类][哪些成倍放大的规则能收敛？]

保留除法 2 和 3，改成可以拿走 $k$ 或 $2k$ 颗石子。这时对每个正整数 $k$ 都能给出完整答案。

#note[
  #align(center)[
    *存在有限统一收敛界　等价于　$gcd(k,6)=1$*
  ]
  当 $k$ 既不能被 2 整除也不能被 3 整除时，$496k$ 步足够。这个系数未必最优。例如 $k=1$ 时，最优界只有 21。
]

按堆数除以 $k$ 的余数分组。减法总在同组里退一格或两格。若 $k$ 与 6 互质，在每组内每次加 $k$，至多 35 次就能遇到 36 的倍数，从而对齐除法的检查位置。反之，可以找出一条特殊等差数列，构造永远不合并的胜负轨迹。

#sub[还有两批完整结果]

#mt(columns: (1.8fr,2fr),
  ..heads([两种减法], [统一收敛]),
  [$(1,6)$、$(2,5)$、$(3,4)$], [最优界依次为 72、62、56],
  [两数之和为 9 的四组及其正整数倍], [全部没有统一界])

#sub[怎样独立复核]

#small[从 #link(repo)[公开仓库] 下载代码，安装 Lean 工具链管理器 elan 后，在仓库根目录打开 PowerShell 7。以下命令按项目锁定的版本运行，并检查主要定理依赖的公理。]
#block(fill: paperblue, width: 100%, inset: 7pt)[
  #set text(font: mono, size: 9pt)
  `.\Check.ps1 -Replay -Test`
]
#small[#link(src("VERIFY.md"))[复核说明]　·　#link(src("PRIOR-ART.md"))[论文与查重记录]　·　#link(src("STARS.md"))[研究说明]　·　#link(src("IMark/Research.lean"))[无限族定理]]
#v(4pt)
#small[本项目由 AI 辅助完成，尚未经独立同行评审。Lean 核验写下的命题。文献优先权与原问题的对应关系仍需读者审查。]
