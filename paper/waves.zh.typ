// Typst 0.15.1. Standalone source. No external packages or images.
#let repo = "https://github.com/Four-way-Xeon/imark-convergence-lean"
#let src(file) = repo + "/blob/main/" + file
#let linkmod(name) = src("IMark/Research/" + name + ".lean")
#let nr = "https://arxiv.org/abs/2503.23196v1"
#let doi = "https://doi.org/10.1016/j.tcs.2025.115557"
#let ink = rgb("#152e40")
#let dim = rgb("#425d70")
#let sea = rgb("#00695f")
#let hot = rgb("#a53f1c")
#let mist = rgb("#eef4f7")
#let mint = rgb("#e8f5f0")
#let gridline = rgb("#ccdbe1")
#let sans = ("Noto Sans SC", "Microsoft YaHei", "Libertinus Serif")
#let bodyfont = ("Noto Sans SC", "Microsoft YaHei", "Libertinus Serif")
#let mono = "DejaVu Sans Mono"
#set document(title: "i-Mark 的最优同步延迟界", description: "减法为 3 和 15 时的最优线性界，以及三次幂族的奇偶分类。")
#set text(font: bodyfont, size: 10.95pt, lang: "zh", fill: ink, weight: 410)
#set par(justify: true, leading: .7em, spacing: .8em)
#set page(width: 170mm, height: 230mm,
  margin: (x: 16.5mm, top: 19mm, bottom: 17.5mm),
  header: [
    #set text(font: sans, size: 8.6pt, fill: dim, weight: 600)
    #link(repo)[#text(fill: sea, weight: 740)[i-Mark] #h(5pt) / #h(5pt) 同步延迟]
    #h(1fr)#text(tracking: .08em)[研究短文]
    #v(3pt)#line(length: 100%, stroke: .6pt + gridline)
  ],
  footer: context [
    #line(length: 100%, stroke: .6pt + gridline)
    #v(.5pt)
    #set text(font: sans, size: 8.5pt, fill: dim)
    #link(repo)[Four-way-Xeon #h(2pt) / #h(2pt) imark-convergence-lean]
    #h(1fr)#text(weight: 700, fill: sea)[#counter(page).display("1") #h(1pt)/#h(1pt) #counter(page).final().at(0)]
  ])
#show link: set text(fill: sea)
#show strong: set text(weight: 720)
#show raw: set text(font: mono, size: .83em)
#show math.equation.where(block: false): it => box(it)
#show math.equation.where(block: true): set block(above: 6.2pt, below: 6.2pt)
#show heading.where(level: 1): it => block(width: 100%, above: 1pt, below: 10pt)[
  #text(font: sans, size: 18.7pt, weight: 740, tracking: -.018em)[#it.body]
]
#let label(t) = text(font: sans, weight: 690, fill: sea, size: 9.1pt, tracking: .06em, t)
#let head(cap, title) = [
  #label(cap)
  #v(7.5pt)
  #heading(level: 1, title)
]
#let sub(t) = block(above: 12pt, below: 6pt, width: 100%)[
  #text(font: sans, size: 12.7pt, weight: 720, fill: ink)[#t]
]
#let hint(t) = text(font: sans, size: 9.25pt, fill: dim, t)
#let note(body, bg: mint) = block(width: 100%, fill: bg, stroke: (left: 2.1pt + sea),
  above: 8pt, below: 8pt, inset: (x: 9pt, y: 7.5pt))[
  #set par(leading: .54em, spacing: .5em)
  #body
]
#let ref(mod, t) = link(linkmod(mod), t)
#let refs(..rs) = [
  #v(1fr)
  #block(width: 100%, above: 5pt, below: 0pt)[
    #set text(font: sans, size: 8.45pt, fill: dim)
    #set par(justify: false, leading: .4em)
    #text(weight: 650)[LEAN] #h(4pt)
    #rs.pos().map(r => ref(r.at(0), r.at(1))).join([ #h(3pt)·#h(3pt) ])
  ]
]
#let heads(..cells) = cells.pos().map(c => text(fill: white, weight: 660, c))
#let tab(cols, ..cells) = block(width: 100%, above: 7pt, below: 6pt)[
  #set text(font: sans, size: 9.35pt)
  #table(columns: cols, align: center+horizon, stroke: none, inset: (x: 3pt, y: 4.2pt),
    fill: (x,y) => if y == 0 {ink} else if calc.odd(y) {mist} else {white},
    ..cells.pos())
]
#let plot() = block(width: 100%, height: 151pt, fill: mist, above: 8pt, below: 6pt)[
  #set text(font: sans, size: 9.2pt, fill: dim)
  #let x0 = 53pt
  #let x1 = 340pt
  #let y0 = 121pt
  #let height = 91pt
  #let y(v) = y0 - v/23472*height
  #let dot(x, v, c) = place(top+left, dx: x - 2.6pt, dy: y(v) - 2.6pt, circle(radius: 2.6pt, fill: c))
  #let seg(a,b,c,w: .65pt) = place(top+left, line(start: a,end: b,stroke: w+c))
  #let txt(x,v,t) = place(top+left, dx:x, dy:v, t)
  #for v in (0,15669,23472) {
    seg((x0,y(v)),(x1,y(v)),gridline)
  }
  #seg((x0,y(23472)),(x0,y0),gridline)
  #seg((x1,y(23472)),(x1,y0),gridline)
  #seg((x0,y(15669)),(x1,y(23472)),hot,w:1.4pt)
  #seg((x0,y(15669)),(x1,y(63)),sea,w:2.4pt)
  #dot(x0,15669,sea)
  #dot(x1,63,sea)
  #txt(11pt,9pt,text(weight: 690)[延迟])
  #txt(16pt,y(23472) - 3pt,[23,472])
  #txt(16pt,y(15669) - 3pt,[15,669])
  #txt(37pt,y0 - 3pt,[0])
  #txt(39pt,129pt,[30,958])
  #txt(326pt,129pt,[46,564])
  #txt(173pt,129pt,text(weight: 680)[起点 $a$])
  #txt(143pt,12pt,text(fill:hot,weight:650)[上界 $(a+380)/2$])
  #txt(90pt,97pt,text(fill:sea,weight:660)[$F(a)=T(a)=46 thin 627-a$])
  #txt(346pt,111pt,text(fill:sea,weight:700)[63])
]

#head[01　/　主要结果][i-Mark 的最优同步延迟界]

所有猜法最终都会正确，为什么一次错误还能延续几千步？考虑每次能拿走 3 颗或 15 颗石子，也能在整除时把石子数除以 2 或 3 的游戏。从堆大小 $a$ 开始，记 $F(a)$ 为所有合法猜法的完整分值从此永远一致的最短等待步数。若只要求大家对“分值是否为零”的判断一致，就记为 $T(a)$。

#note[
  *定理 1*　对每个非负整数 $a$，都有
  $ 2 T(a) <= 2 F(a) <= a + 380. $
  两个延迟中任意一个达到最右侧上界的充要条件都是
  $ a + 146 = 864 dot 6^k, quad k = 0, 1, 2, dots $
  对两种延迟，常数 $380$ 都不能再减小。
]

#plot()
#hint[*图 1*　图示整数区间内的精确延迟，连线便于阅读。对这些起点，首次永久同步的堆大小都是 $46 thin 627$。上方直线表示定理 1 的界。]

#sub[为什么起点如此重要]

对每个固定起点，所有合法猜法最终都会一致。若要让同一个等待步数对所有起点都够用，就没有这样的常数。实际上，当起点趋于无穷时，$F(a)/a$ 和 $T(a)/a$ 的极限点集合都是整个区间 $[0,1/2]$。对每个极限点，两者还能沿同一条子序列逼近它。

把两个减法步长同时乘以 3，还会出现另一种现象。令步长为 $3^j$ 和 $5 dot 3^j$，保留两种除法。对每个非负整数 $j$，每个起点都能收敛。存在统一延迟上界当且仅当 $j$ 是偶数。

#hint[本研究讨论的减法步长与#link(nr)[原论文表 1] 中两组带星号的步长不同。下文的结论没有判定那两组游戏是否存在统一上界。]

#refs(("SixWavesSharp", "optimal  ·  least_constant"), ("SixWavesSharpSpectrum","spectrum"), ("SixWavesClassification","classification"))

#pagebreak()

#head[02　/　游戏与猜法][从哪一堆开始，答案永远一致？]

轮到谁无法行动，谁就输。设两个减法步长为 $0<u<v$。面对大小为 $m$ 的正整数堆，可以减去 $u$ 或 $v$，只要剩余量非负。若能整除，也可以除以 2 或 3。真实分值 $G(m)$ 是所有合法后继的分值中缺失的最小非负整数，记这个运算为 *mex*。因此 $G(0)=0$。零分表示轮到行动者必败。

#sub[预测时，除法读真实值]
依照 #link(nr)[Nivasch 与 Rubinstein 论文第 2 节]，先在 $a,dots,a+v-1$ 这 $v$ 堆上填写初值。每个值可以独立选择从 0 到该堆合法走法数之间的任意整数，含两端。记 $D(m)$ 为所有整除后继的真实分值构成的集合。对每个 $m>=a+v$，按下式更新预测值
$ f(m) = op("mex") ( {f(m-u), f(m-v)} union D(m) ). $

所有猜法读取相同的 $D(m)$。真实分值本身也是一组合法猜法，因而所有猜法两两一致，等价于它们都和真实分值一致。只要连续 $v$ 堆完整分值一致，此后就由归纳保证永远一致。延迟为 $c$ 时，同步从 $a+c$ 本身算起。这里的步数按堆大小的增量计算。精确定义为
$ F(a) = min { c in NN_0 | forall f,g "合法" quad forall m >= a+c, f(m)=g(m) }. $
把等式换成 $f(m)=0 <=> g(m)=0$，就得到 $T$ 的定义。

#sub[定理 2　整段起点共享一个同步位置]
取 $(u,v)=(3,15)$，令 $z=36 dot 6^k$，其中 $k>=0$。在下列区间中，两个最短延迟有完全相同的公式
$ 24z-146 <= a <= 36z-300, quad F(a)=T(a)=36z-29-a. $
当 $k>=2$，右端还能延长至 $36z-92$。以上右端只表示已证明的范围，是否还能延长需要另证。

#tab((.75fr,1fr,1fr,1.1fr),
  ..heads([$z$],[最左起点],[该点延迟],[首次永久同步]),
  [36],[718],[549],[1,267],
  [216],[5,038],[2,709],[7,747],
  [1,296],[30,958],[15,669],[46,627])

取最左起点 $a=24z-146$，延迟为 $12z+117$，恰好取到定理 1 的上界。例如从 718 开始，有两组合法猜法在第 1266 堆仍对胜负意见不同，从第 1267 堆起所有猜法的完整分值就永久一致。

#note(bg: mist)[取 $z=216 dot 6^k$，起点 $27z-21$ 也落在上述区间里。代入可得 $F=T=9z-8$。例如 $z=216$ 时，从 5811 开始，最短延迟恰好是 1936。]

#refs(("SixWavesSharpDelay","full_iff  ·  local_iff  ·  plateau"), ("SixWavesSharp","all_plateaux"), ("SixWavesSharpFirst","first"))

#pagebreak()

#head[03　/　真实零点][两段区间怎样放大六倍]

两个减法都保持除以 3 的余数。若 $m$ 不是 3 的倍数，则 $G(m)=0$ 当且仅当 $m$ 是奇数。这可用归纳证明。偶数 $m>=4$ 能减 3 走到奇数，2 能除以 2 走到 1。奇数则只能走到偶数，所有这些后继仍不是 3 的倍数。

#sub[只看 3 的倍数]
把第 $3n$ 堆称为第 $n$ 格。记 $Z(n)$ 为 $G(3n)=0$，$P(n)$ 为 $f(3n)=0$。更新过的第 $n$ 格报零，恰好需要预测的第 $n-1,n-5$ 格都非零、真实值 $G(n)!=0$，并且当 $n$ 为偶数时还有 $not Z(n/2)$。因此，若 $n$ 是不被 3 整除的奇数，更新后 $P(n)$ 一定不成立。对 $n equiv 3 (mod 6)$，定义
$ J(n) = Z((n-1)/2) and Z((n-5)/2). $
#note[
  $ P(n) <=> not Z(n/3) and (P(n-6) or J(n)). $
  预测只需 $3n>=a+45$。真实游戏把 $P$ 换成 $Z$，对该数列中 $n>=10$ 的各格都成立。
]
展开前面两个偶数格的递推式。两式都读取第 $n-6$ 格，另两个输入 $n-2$ 和 $n-10$ 都是不被 3 整除的奇数。因此，每个偶数格非零，恰好等价于 $P(n-6)$ 成立或它自己的半商是零点。

#sub[对尺度做归纳]
取 $z=216 dot 6^k$，下表两行都只看满足 $n equiv 3 (mod 6)$ 的格。
#tab((1.25fr,1fr), ..heads([$n$ 的范围，含端点],[真实胜负]),
  [$z-39 <= n <= 2z-15$],[$Z(n)$],
  [$2z-9 <= n <= 4z-9$],[$not Z(n)$])
基例直接核验第 0 至 2565 堆。对 $[z-4,2z-12]$ 内不被 3 整除的偶数格，减法能到达第一行的零点，因此它们非零。结合第二行，$[2z-8,4z-24]$ 内不被 3 整除的偶数格都报零，因为半商和两个减法后继都非零。

这给出 $J(4z-3)$ 和 $J(6z-39)$。前者推出 $Z(4z-3)$，后者使零点连续传到 $12z-15$，途中没有三分之一处的零点阻断。到 $12z-9$，三分之一处恰好是 $4z-3$，本格必非零。此后直至 $24z-9$，$(n-5)/2$ 或是不被 3 整除的奇数，或能减 5 走到新第一行的零点。故 $J$ 一直不成立。这就完成了从 $z$ 到 $6z$ 的归纳。

#refs(("SixWaves","scaled_update  ·  recurrence"), ("SixWavesBands","initial  ·  Band.grow  ·  powers"))

#pagebreak()

#head[04　/　下界][最后一格初值怎样传到最后一次错误]

令 $z=216 dot 6^k$，$a_0=24z-146$，$n_0=8z-39$。用 1 表示分值为零，0 表示分值非零。*不论如何填写初值*，即使不限制初值大小，第 $36z-30$ 堆都会重现初值末格的这一位。

#tab((1.6fr,1fr,1.1fr),
 ..heads([堆大小],[$z=216$ 的例子],[是否为零]),
 [$a_0+14=3(n_0-5)$],[5,052],[$b$],
 [$3n_0$],[5,067],[$1-b$],
 [$3(12z-15)$],[7,731],[$1-b$],
 [$36z-30$],[7,746],[$b$])

#sub[证明　初值如何进入长区间]

在 $n_0$ 处，$J(n_0)$ 中的两个半商 $4z-20$ 和 $4z-22$ 都是真实零点。对这两格，第 3 页表中第二行以及不被 3 整除的奇数格规律，保证了两个减法后继都非零。再看它们各自的半商 $2z-10$ 和 $2z-11$。前者能减 5 走到零点，后者是不被 3 整除的奇数。

第 $n_0-1$ 格已经更新，它的半商为零，故这一格非零。第 $n_0-5$ 格仍是初值的末格。尺度 $6z$ 的第一行包含 $n_0$，所以三分之一处不能是零点。因此第 $n_0$ 格的零位是 $1-b$。

#sub[证明　复制与读回]

取 $n=n_0+6,n_0+12,dots,12z-15$。三分之一处一直非零。若 $J(n)$ 中的两个半商是奇数，就都不被 3 整除。若是偶数，其中必有一个能被 4 整除。它再除以 2 后，是 $[2z-8,4z-24]$ 内不被 3 整除的偶数，必为零点。两种情况都使 $J(n)$ 不成立。因此第 3 页的递推式每次都复制 $1-b$。

到了 $n=12z-10$，半商 $6z-5$ 和减法后继 $n-1$ 都是不被 3 整除的奇数，三分之一处也非零。只剩第 $n-5$ 格决定本格，于是零位又翻回 $b$。

#note[
  合法的全 0 初值和全 1 初值在这里仍有分歧。更新出的 mex 不超过输入个数，故把合法轨迹从任意更晚的起点重新截取，仍是合法猜法。于是定理 2 的相应区间内都有 $a+T(a)>=36z-29$。
]

#sub[把起点提前一堆]
若从 $a_0-1$ 开始，第 $n_0$ 格的两条减法分支都已更新，两个真实半商便会强制重置胜负。第 5 页给出 $z>=1296$ 时 $F(a_0-1)<=114$。因此 $F(30 thin 957)<=114$，而 $F(30 thin 958)=15 thin 669$。

#refs(("SixWavesSharpEight","eight"), ("SixWavesSharpEight","final_jump"), ("SixWavesSharpGap","no_jump  ·  inverse  ·  echo"), ("SparseRange","legal_later"), ("SixWavesSharp","profile"))

#pagebreak()

#head[05　/　上界][五个窗口覆盖所有大起点]

*证明提纲*　对不是 3 的倍数的堆，从 $a+63$ 起所有预测都和真实值一致。理由是更新过的模 4 余 2 的堆，其半商为零。于是从 $a+30$ 起模 4 余 1 的堆全是零点。接着从 $a+33$ 起，所考虑的偶数堆全非零，从 $a+48$ 起奇数堆全为零。再走 15 步，完整分值就一致了。

余下只需固定连续五格的完整分值。若首格为 $b$，绝对期限 $t$ 满足 $t>=a+63$ 且 $t<=3b<=t+2$，则从 $t$ 开始的 15 堆里恰好包含这五个 3 的倍数。因此从 $t$ 起永远一致。

#sub[怎样选窗口]

取 $z=1296 dot 6^k$，区间 $6z-91 <= a <= 36z-92$ 恰好无缝覆盖 $a>=7685$。令 $x=144 floor(z/32)-132$，$y=6z-132$。按顺序选第一个满足条件的行。
#tab((1.3fr,1fr,1fr), ..heads([适用条件],[首格 $b$],[绝对期限 $t$]),
  [$a+27<=9z$],[$3z+12$],[$9z+36$],
  [$a+120<=3x$],[$x-2$],[$3x-6$],
  [$a+120<=3y$],[$y-2$],[$3y-6$],
  [$a+147<=24z$],[$8z-11$],[$24z-33$],
  [$a+92<=36z$],[$12z-9$],[$36z-29$])

每行的固定窗口都由第 3 页的区间规律及局部 mex 计算得到。用 $(9z)/2-275<=x<=(9z)/2-132$，前四行都给出严格不等式 $2t<3a+380$。选中最后一行时 $a>=24z-146$，所以 $2t<=3a+380$，且只有该左端点能取等。

#sub[中间两个窗口如何固定分值]
取 $s=x$ 或 $y$，从 $s-2$ 开始的五格依次为 $0,1,0,1,0$。第 $s-3$ 格有一个真实零分的除三后继，故这一格非零。于是第 $s-2$ 格与 $s+2$ 格都报零。区间规律还能排除 $s-6$ 和 $s$ 两格的零分除法后继，使两格都报零。又因 $G(s-4)=1$，第 $s-4$ 格不能报 1，余下两个奇数格的值由此确定。

#sub[最后一行如何固定完整分值]

最后一行的五格依次是 $1,0,1,3,1$。最关键的是第四格 $n=12z-6$。上一尺度的规律给出其三分之一处真实值 $G(n)=2$，半商真实值为 0，第 $n-1$ 格为 1。第 $n-5$ 格形如 $op("mex"){r,0,0}$，至多为 2。因此四个输入的 mex 必为 3。

最后一行单独对每个 $a<=36z-92$ 都有效。配合第 4 页的下界，便得到定理 2 延长后的区间。余下的有限检查见第 8 页。

#refs(("SixWavesSharpUpper","budget  ·  cover"), ("SixWavesSharpTwo","two"), ("SixWavesSharpTwelve","twelve"), ("SixWavesSharpWindows","bridge  ·  finish"))

#pagebreak()

#head[06　/　渐近行为][中间的每个比例都能逼近]

*推论*　当 $a$ 趋于无穷时，$F(a)/a$ 和 $T(a)/a$ 的极限点集合都是 $[0,1/2]$。对其中每个实数 $r$，都能选出同一列严格递增的起点，让两个比值同时趋于 $r$。

*证明*　对正起点 $a$，定理 1 把两个比值都限制在 $1/2+190/a$ 以内。由于有任意大的起点取得等号，上极限就是 $1/2$。令 $z=1296 dot 6^k$，在起点 $a=36z-92$ 处，两个延迟都等于 63，故下极限都是 0。

#note[
  对任意满足 $2p<=q$ 的正整数 $p,q$，令 $t=36z-29$，取
  $ a=floor((q t)/(p+q)). $
  当尺度 $z$ 足够大时，这一起点落在定理 2 延长后的区间内。两种延迟都等于 $t-a$，从而
  $ 0 <= q F(a)-p a < p+q. $
]

这是因为 $a>=floor((2t)/3)>=24z-146$，而 $t-a>=(p t)/(p+q)$ 最终会超过 63。将上式除以 $q a$，就得到两个比值同时趋于 $p/q$。Lean 核验的是任意晚的起点上都能实现这一整数误差界。再由有理数的稠密性，依次选择更晚的起点逼近越来越接近 $r$ 的有理数，即得实数结论。

#sub[定理 3　两个减法步长同时乘以 3]

记 $A=3^j$，用 $G_A$ 表示减法步长为 $A,5A$，除数为 2 和 3 的游戏的真实分值。对每个起点都能收敛。存在一个适用于所有起点的有限延迟上界，当且仅当 $j$ 是偶数。

#tab((1fr,.9fr,1.9fr),
 ..heads([指数],[步长],[保证同步的期限]),
 [$j=0$],[$1,5$],[至多 642 步],
 [$j>0$ 且为偶数],[$A,5A$],[至多 $281 A$ 步],
 [$j$ 为奇数],[$A,5A$],[到第 $max(3900 A, 9a+228 A)$ 堆])

前两行给的是足够的延迟，未断言最优。第三行给出依赖起点的绝对堆大小。当 $j=1$ 时，定理 1 还给出了更紧的最优线性界。

#sub[比 $A$ 的倍数少一个因子 3]
若 $j>0$，不被 $A$ 整除的堆从 $a+38A$ 起就能同步。对 $3 ∤ n$，第 $A n$ 堆的除三后继是 $3^(j-1)n$。按堆中因子 3 的个数归纳，若 $j$ 为奇数，这个后继是零点当且仅当 $n$ 为奇数。若 $j$ 为正偶数，这个后继在 $n$ 为奇数时非零，在 $n equiv 2 (mod 4)$ 时为零。

#refs(("ExactThird","layers"), ("ExactThirdSync","outside"), ("SixWavesSharpSpectrum","limsup_half  ·  small  ·  spectrum"), ("SixWavesClassification","all_pointwise  ·  alternate"))

#pagebreak()

#head[07　/　奇偶翻转][为何多乘一个 3 就会改变答案]

*定理 3 的证明提纲*　当 $j=0$ 时，步长 $(1,5)$ 的游戏最后一个偶数零点是 18。#ref("OddExamples","pair1_5") 由收敛判据给出 642 步的界。以下设 $j>0$，只需考虑第 $A n$ 堆组成的数列。

#sub[奇数指数保留零点]
在这列中，减法使下标 $n$ 减 1 或 5。能除以 2 时，半商仍在列中。当 $3 divides n$，除以 3 也留在列中。否则第 6 页给出的除三后继零位与 $A=3$ 的游戏完全相同。从 $n=0$ 做归纳，跳过无法执行的走法，就得到
$ G_A(A n)=0 quad <=> quad G(3n)=0. $
同样的归纳适用于对齐起点的全 1 预测。令 $z=216 dot 6^k$，从 $A(9z-7)$ 开始猜全 1。第 $9z-3$ 格的非零预测按第 4 页的规律传到 $A(11z-3)$，而该堆真实值为零。首次复制时尚未更新的奇数输入都猜了 1。两位置的差没有上界。

对每个固定起点，选择满足 $a+24A<=12A z$ 的最小尺度 $z$。在尺度 $6z$ 的第二个区间，预测和真实分值在 $18z+8$ 至 $18z+16$ 的五个偶数下标处都为零。因此从 $18z+12$ 起连续五格完整值一致。利用 $z$ 的最小性，便得到第 6 页的绝对期限。

#sub[正偶数指数排除长时间分歧]
记 $L(n)=(3 ∤ n) or (9 divides n and 27 ∤ n)$。先证明正偶数格都非零。直接检查 2、4、6、10。其余正偶数中，每个都有一个大于 5 且不被 3 整除的奇数后继。由归纳可得该后继为零点。从下标 54 起，满足 $L$ 的奇数都是真实零点。从 108 起，满足 $L$ 且模 4 余 2 的下标都有零分的半商。对模 108 的偶数余数，按下标每次加 2 依次读取下表的秩 $R$。
#block(fill: mist, inset: (x: 6pt, y: 5pt), width:100%)[
  #set par(leading: .4em)
  #set text(size: 11.45pt)
  #align(center)[#raw("  0–34    3  0  3  4  5  0  5  0  5  0  1  0  1  0  1  2  3  0\n 36–70    3  0  3  4  5  0  5  0  5  6  7  0  7  0  1  8  1  0\n72–106    9  0  9 10 11  0 11  0 11  0  1  0  1  0  1  2  1  0")]
]

逐项检查可知，对其余偶数 $n>=108$，都能选 $d in {1,5}$ 使 $L(n-d)$ 成立，且 $R(n-d-1)$ 和 $R(n-d-5)$ 都小于 $R(n)$。若预测在 $n$ 报零，就必须在 $n-d$ 报非零。这个奇数没有零分除法后继，因而它的某个偶数减法后继必须报零，秩也严格变小。取 $s=floor(a/A)+1$，归纳可排除 $n>=s+108+10R(n)$ 的偶数零点。

从 $s+223$ 起，出现分歧的奇数必须不满足 $L$。每个分歧都来自某个减法后继的分歧。回溯两步，距离只能是 2、6、10 中可被 3 整除的 6。连续九个这样的奇数必经过模 27 余 9 的位置，矛盾。因此从 $s+275$ 起奇数一致，从第 $a+281A$ 堆起完整分值全部一致。

#refs(("SixWavesPower","Power.zeros"), ("SixWavesFamily","Power.witness  ·  Power.tail"), ("SixWavesEven","no_even"), ("OddRank","ranking"), ("SixWavesEvenSync","Square.full"))

#pagebreak()

#head[08　/　复核][怎样独立检查有限部分]

下表每对 $(B,t)$ 都有一份证书，证明每个 $a<=B$ 的起点都从绝对堆大小 $t$ 起完整分值永久一致。选满足条件的最小 $B$，直接比较可得 $2t<=3a+380$。在小于 7685 的起点中，仅有 718 和 5038 可能取到等号。

#tab((1fr,1fr,1fr,1fr,1fr,1fr), ..heads([$B$],[$t$],[$B$],[$t$],[$B$],[$t$]),
 [24],[91],[717],[823],[3,912],[3,975],
 [164],[227],[996],[1,267],[5,037],[5,143],
 [374],[437],[1,622],[1,685],[7,476],[7,747],
 [672],[735],[2,561],[2,624],[7,684],[7,759])

Lean 内核先从游戏规则核验第 0 至 4095 堆的真实零点。每张表的前五格允许任意取值。随后可对每格标记五种信息中的任意几种——零、非零、一、非一，以及对所有猜法取相同值。每个标记都需要证明。比如，某个除法后继已知为 1，就能排除本格为 1。连续五格的完整分值固定后，应用第 5 页的论证。

最小尺度的下界另用一份 549 位记录，从第 718 堆合法地猜全 0，到第 1266 堆仍报零，而真实值非零。把这条轨迹截到更晚起点，同一个同步位置可一直证明到起点 996。对起点 5038 至 7476，直接使用第 4 页 $z=216$ 的读回结论。由此补齐定理 2 的前两个尺度和定理 1 的所有取等情形。

#sub[重放形式化证明]
本机安装 Lean 4.37.1 后，在#link(repo)[公开仓库]的根目录执行以下命令。
#block(fill: mist, width:100%, inset: 7pt)[
  #set text(size: 10.6pt)
  #raw("lake build IMark.Research.SixWavesSharp\nlake build IMark.Research.SixWavesClassification\nlake env leanchecker IMark.Research.SixWavesSharp\nlake env leanchecker IMark.Research.SixWavesClassification\nnode scripts/replay-six.mjs", block:true)
]
#hint[最后一条可选，使用 #link(src("scripts/replay-six.mjs"))[Node.js 复算脚本]独立枚举前 7,685 个起点，并核验五组尺度样本。每页下方的链接通往对应的 Lean 代码。全项目检查步骤见#link(src("VERIFY.md"))[复核指南]。]

#sub[文献与范围]
#hint[Gabriel Nivasch 与 Oz Rubinstein，#link(doi)[_A convergence technique for the game i-MARK_]，_Theoretical Computer Science_ 1057 (2025)，115557。本文引用的章节与表号以 #link(nr)[arXiv:2503.23196v1] 为准。]

#hint[本文由人工智能辅助撰写，尚未经过独立同行评审。形式化验证覆盖文中对应的数学命题，未作成果优先权声明。#link(src("PRIOR-ART.md"))[文献记录]]

#refs(("SixWavesSharpChart","Chart.sound"), ("SixWavesSharpShort","Short.initial"), ("SixWavesSharpFirst","first  ·  second"), ("SixWavesSharp","optimal"))
