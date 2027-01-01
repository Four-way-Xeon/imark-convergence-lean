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
#let sans = ("Calibri", "Libertinus Serif")
#let bodyfont = "Libertinus Serif"
#let mono = "DejaVu Sans Mono"
#set document(title: "Sharp synchronization delays in i-Mark", description: "A sharp bound for subtractions 3 and 15, and a parity classification for powers of three.")
#set text(font: bodyfont, size: 11.3pt, lang: "en", fill: ink, weight: 400)
#set par(justify: true, leading: .57em, spacing: .72em)
#set page(width: 170mm, height: 230mm,
  margin: (x: 16.5mm, top: 19mm, bottom: 17.5mm),
  header: [
    #set text(font: sans, size: 8.6pt, fill: dim, weight: 600)
    #link(repo)[#text(fill: sea, weight: 740)[i-Mark] #h(5pt) / #h(5pt) Synchronization delays]
    #h(1fr)#text(tracking: .08em)[RESEARCH NOTE]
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
  #text(font: sans, size: 20pt, weight: 740, tracking: -.018em)[#it.body]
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
  #set text(font: sans, size: 10pt)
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
  #txt(11pt,9pt,text(weight: 690)[Delay])
  #txt(16pt,y(23472) - 3pt,[23,472])
  #txt(16pt,y(15669) - 3pt,[15,669])
  #txt(37pt,y0 - 3pt,[0])
  #txt(39pt,129pt,[30,958])
  #txt(326pt,129pt,[46,564])
  #txt(173pt,129pt,text(weight: 680)[Start $a$])
  #txt(143pt,12pt,text(fill:hot,weight:650)[Upper bound $(a+380)/2$])
  #txt(90pt,97pt,text(fill:sea,weight:660)[$F(a)=T(a)=46 thin 627-a$])
  #txt(346pt,111pt,text(fill:sea,weight:700)[63])
]

#head[01   /   MAIN RESULTS][Sharp synchronization delays in i-Mark]

An error can persist across thousands of heap sizes, even when every prediction is guaranteed to become correct. For subtractions $3,15$ and exact divisions by $2,3$, we determine the sharp cost of that wait. For a start $a$, let $F(a)$ be the least delay after which all legal predictions agree forever on the full Grundy value. Let $T(a)$ require agreement only on whether the value is zero.

#note[
  *Theorem 1.* For every integer $a >= 0$,
  $ 2 T(a) <= 2 F(a) <= a + 380. $
  Either delay attains the upper bound exactly at the starts
  $ a + 146 = 864 dot 6^k, quad k = 0, 1, 2, dots $
  The additive constant $380$ is optimal for both delays.
]

#plot()
#hint[*Figure 1.* The exact delays on the integer interval shown, joined for clarity. Every start here has the same first permanent agreement heap, $46 thin 627$. The upper line is the bound in Theorem 1.]

#sub[Why the start matters]
For every fixed start, all legal guesses eventually agree. No single delay works for all starts. In fact, both ratios $F(a)/a$ and $T(a)/a$ have the entire interval $[0,1/2]$ as their set of limit points. For each limit point a single subsequence works for both.

A related family exhibits a different effect. With subtraction steps $3^j,5 dot 3^j$ and the same two divisors, all starts settle for every $j >= 0$. A uniform delay exists exactly when $j$ is even.

#hint[The two starred games in #link(nr)[Table 1 of Nivasch and Rubinstein] have different subtraction steps. Whether those games have uniform delays remains unresolved here.]

#refs(("SixWavesSharp", "optimal  ·  least_constant"), ("SixWavesSharpSpectrum","spectrum"), ("SixWavesClassification","classification"))

#pagebreak()

#head[02   /   THE MODEL][What does synchronization mean?]

In normal play, the player unable to move loses. From a positive heap $m$ one may subtract $u$ or $v$, with $0<u<v$, if the result is nonnegative. One may also divide by $2$ or $3$ when the result is integral. The true value $G(m)$ is the least nonnegative integer missing from the values of its followers, their *mex*. Thus $G(0)=0$, and zero means a loss for the player to move.

#sub[Predictions use true division values]
Following #link(nr)[Nivasch and Rubinstein, §2], assign guesses at heaps $a,dots,a+v-1$. Each may be any integer from zero through the number of legal moves at that heap. Write $D(m)$ for the set of true division values. At every $m>=a+v$, update by
$ f(m) = op("mex") ( {f(m-u), f(m-v)} union D(m) ). $
All guesses see the same $D(m)$. True play is itself legal. Hence pairwise agreement is equivalent to agreement with $G$. Agreement on $v$ consecutive full values suffices by induction. For either delay $c$, the tail starts at $a+c$, including that heap. The delay counts consecutive heap sizes. Equivalently,
$ F(a) = min { c in NN_0 | forall f,g "legal" quad forall m >= a+c, f(m)=g(m) }. $
The definition of $T$ replaces equality by $f(m)=0 <=> g(m)=0$.

#sub[Theorem 2   ·   A common absolute deadline]
For $(u,v)=(3,15)$ put $z=36 dot 6^k$ with $k>=0$. On the interval
$ 24z-146 <= a <= 36z-300, quad F(a)=T(a)=36z-29-a. $
For $k>=2$ the formula holds up to $36z-92$. These are guaranteed intervals. The right endpoint may admit further extension.

#tab((.75fr,1fr,1fr,1.1fr),
  ..heads([$z$],[First start],[Delay there],[Permanent from]),
  [36],[718],[549],[1,267],
  [216],[5,038],[2,709],[7,747],
  [1,296],[30,958],[15,669],[46,627])

At the first start $a=24z-146$ the delay is $12z+117$, giving equality in Theorem 1. For instance, at $a=718$ two legal predictions still differ at heap $1266$, and all agree at every heap from $1267$ onward.

#note(bg: mist)[For $z=216 dot 6^k$, the start $27z-21$ also lies in this interval. Substitution yields $F=T=9z-8$. At $z=216$ the start is $5811$ and the exact delay is $1936$.]

#refs(("SixWavesSharpDelay","full_iff  ·  local_iff  ·  plateau"), ("SixWavesSharp","all_plateaux"), ("SixWavesSharpFirst","first"))

#pagebreak()

#head[03   /   THE ZERO POSITIONS][Two intervals that grow sixfold]

Both subtractions preserve residues modulo $3$. Off the multiples of $3$, $G(m)=0$ precisely when $m$ is odd. Indeed, even $m>=4$ can move to the odd heap $m-3$, and $2$ can move to $1$. An odd heap in these classes has only even followers. Induction proves the assertion.

#sub[The rule on multiples of three]
Call heap $3n$ cell $n$. Write $Z(n)$ for $G(3n)=0$ and $P(n)$ for $f(3n)=0$. On an updated cell, $P(n)$ holds exactly when both predecessors $n-1,n-5$ are nonzero in the prediction, $G(n)!=0$, and for even $n$ also $not Z(n/2)$. Thus every odd $n$ prime to $3$ has $P(n)$ false after update. For $n equiv 3 (mod 6)$, put
$ J(n) = Z((n-1)/2) and Z((n-5)/2). $
#note[
  $ P(n) <=> not Z(n/3) and (P(n-6) or J(n)). $
  This holds for $3n>=a+45$, and for true play with $Z$ replacing $P$ whenever $n>=10$ on this progression.
]
To see this, expand the two even predecessors. They share $n-6$. Their other inputs $n-2$ and $n-10$ are odd and prime to $3$. Each even predecessor is therefore nonzero precisely if $P(n-6)$ holds or its own half is a true zero.

#sub[Induction on the scale]
For $z=216 dot 6^k$, use only $n equiv 3 (mod 6)$ in the following two rows.
#tab((1.25fr,1fr), ..heads([Inclusive range of $n$],[True outcome]),
  [$z-39 <= n <= 2z-15$],[$Z(n)$],
  [$2z-9 <= n <= 4z-9$],[$not Z(n)$])
The base case checks heaps $0$ through $2565$. The first row gives a zero subtraction follower to each even cell prime to $3$ in $[z-4,2z-12]$. Hence every even cell prime to $3$ in $[2z-8,4z-24]$ is zero. Its half and both subtraction inputs are nonzero.

These even zeros give $J$ at $4z-3$ and $6z-39$. The former yields $Z(4z-3)$. The latter starts a run of zeros through $12z-15$, since no third blocks it. At $12z-9$ the third is $4z-3$, so the cell is nonzero. Through $24z-9$, $(n-5)/2$ is either odd and prime to $3$, or can subtract $5$ to reach the new zero run. Thus $J$ stays false. This proves both rows for $6z$.

#refs(("SixWaves","scaled_update  ·  recurrence"), ("SixWavesBands","initial  ·  Band.grow  ·  powers"))

#pagebreak()

#head[04   /   LOWER BOUND][One initial bit survives to the last error]

Let $z=216 dot 6^k$, $a_0=24z-146$, and $n_0=8z-39$. Mark a zero by a bit equal to one. For *every* initial assignment, even without the legal upper limits, the last initial bit reappears at heap $36z-30$.

#tab((1.6fr,1fr,1.1fr),
 ..heads([Heap],[Example $z=216$],[Zero bit]),
 [$a_0+14=3(n_0-5)$],[5,052],[$b$],
 [$3n_0$],[5,067],[$1-b$],
 [$3(12z-15)$],[7,731],[$1-b$],
 [$36z-30$],[7,746],[$b$])

#sub[Proof   ·   Entering the long interval]
At $n_0$, both halves $4z-20$ and $4z-22$ are true zero cells. For each, the two subtraction inputs are nonzero by the second row on page 3 and the odd cells prime to $3$. Their halves are $2z-10$ and $2z-11$. The first can subtract $5$ to reach a zero, and the second is odd and prime to $3$.

Cell $n_0-1$ is already updated. Its half forces it to be nonzero. Cell $n_0-5$ is still the final initial guess. The true run at scale $6z$ contains $n_0$, so its third does not block it. Thus the zero bit at $n_0$ is $1-b$.

#sub[Proof   ·   Copying and reading back]
For $n=n_0+6,n_0+12,dots,12z-15$, the third stays clear. If the two halves in $J(n)$ are odd, both are prime to $3$. If even, one is divisible by $4$. Its own half is even, prime to $3$, and in $[2z-8,4z-24]$, hence a true zero. Either way $J(n)$ is false. The rule on page 3 copies $1-b$ at every step.

At $n=12z-10$, the half $6z-5$ and the predecessor $n-1$ are odd and prime to $3$. The third is nonzero. Only $n-5$ remains, so the bit flips back to $b$.

#note[
  The legal all-zero and all-one guesses disagree there. A legal history remains legal at every later restart, since an updated mex never exceeds its number of inputs. Thus $a+T(a)>=36z-29$ throughout the claimed interval.
]

#sub[Move the start one heap earlier]
At $a_0-1$ both inputs at $n_0$ are updated and their true halves force a reset. Page 5 gives $F(a_0-1)<=114$ for $z>=1296$. Thus $F(30 thin 957)<=114$ while $F(30 thin 958)=15 thin 669$.

#refs(("SixWavesSharpEight","eight"), ("SixWavesSharpEight","final_jump"), ("SixWavesSharpGap","no_jump  ·  inverse  ·  echo"), ("SparseRange","legal_later"), ("SixWavesSharp","profile"))

#pagebreak()

#head[05   /   UPPER BOUND][Five windows cover every large start]

*Proof outline.* Away from multiples of $3$ every prediction agrees with $G$ by $a+63$. Indeed, updated heaps congruent to $2$ modulo $4$ see a true zero at their half. Heaps congruent to $1$ then become zeros by $a+30$. Every even heap off multiples of $3$ is nonzero by $a+33$, every odd one zero by $a+48$, and their full values agree by $a+63$.

It remains to fix five consecutive cells. If their first index is $b$, an absolute deadline $t>=a+63$ with $t<=3b<=t+2$ works, since the next 15 heaps contain precisely those five multiples of three.

#sub[Choosing a window]
For $z=1296 dot 6^k$, the intervals $6z-91 <= a <= 36z-92$ partition $a>=7685$. Put $x=144 floor(z/32)-132$ and $y=6z-132$. Use the first applicable row.
#tab((1.3fr,1fr,1fr), ..heads([Condition],[First cell $b$],[Deadline $t$]),
  [$a+27<=9z$],[$3z+12$],[$9z+36$],
  [$a+120<=3x$],[$x-2$],[$3x-6$],
  [$a+120<=3y$],[$y-2$],[$3y-6$],
  [$a+147<=24z$],[$8z-11$],[$24z-33$],
  [$a+92<=36z$],[$12z-9$],[$36z-29$])

The intervals on page 3 give each row by local mex calculations. The first four give $2t<3a+380$, using $(9z)/2-275<=x<=(9z)/2-132$. In the last row $a>=24z-146$, so $2t<=3a+380$ with equality only at that left endpoint.

#sub[What the middle windows fix]
For $s=x$ or $y$, the five cells from $s-2$ read $0,1,0,1,0$. A zero third at $s-3$ forces a nonzero there. Thus cells $s-2$ and $s+2$ are zero. The bands exclude zero division inputs at $s-6$ and $s$, forcing both cells to zero. Finally $G(s-4)=1$ excludes $1$ at cell $s-4$, which pins down the remaining odd values.

#sub[The last row fixes full values]
The five values are $1,0,1,3,1$. For the delicate fourth cell $n=12z-6$, the previous scale gives the true third $G(n)=2$. Its half has value $0$, and cell $n-1$ has value $1$. Cell $n-5$ is $op("mex"){r,0,0}$ for some $r$, hence at most $2$. These four inputs force mex $3$.

The last row alone works for all $a<=36z-92$. Together with page 4 it proves the extended interval of Theorem 2. Page 8 gives the remaining finite certificates.

#refs(("SixWavesSharpUpper","budget  ·  cover"), ("SixWavesSharpTwo","two"), ("SixWavesSharpTwelve","twelve"), ("SixWavesSharpWindows","bridge  ·  finish"))

#pagebreak()

#head[06   /   ASYMPTOTICS][Every intermediate ratio occurs]

*Corollary.* As $a$ tends to infinity, the set of limit points of each ratio is $[0,1/2]$. For every $r$ in this interval, one sequence of increasing starts makes both ratios tend to $r$.

*Proof.* Theorem 1 bounds either ratio by $1/2+190/a$ for $a>0$. Equality at arbitrarily large starts gives the upper limit. At $a=36z-92$ for $z=1296 dot 6^k$, both delays are $63$, giving lower limit zero.

#note[
  For positive integers $p,q$ with $2p<=q$, put $t=36z-29$ and take
  $ a=floor((q t)/(p+q)). $
  For all sufficiently large scales $z$, this start lies in the extended interval of Theorem 2. Both delays equal $t-a$, giving
  $ 0 <= q F(a)-p a < p+q. $
]

Indeed, $a>=floor((2t)/3)>=24z-146$. Also $t-a>=(p t)/(p+q)$, which eventually exceeds $63$. Dividing the error by $q a$ gives simultaneous convergence to $p/q$. Lean proves the integer inequalities at arbitrarily late starts. Density of the rationals and a diagonal subsequence give the real statement.

#sub[Theorem 3   ·   Multiplying both steps by three]
Let $A=3^j$ and write $G_A$ for the game with steps $A,5A$ and divisors $2,3$. Every start settles. There is one finite delay valid for every start precisely when $j$ is even.

#tab((1fr,1fr,1.8fr),
 ..heads([Exponent],[Steps],[Guaranteed agreement]),
 [$j=0$],[$1,5$],[Within 642 steps],
 [$j>0$ even],[$A,5A$],[Within $281 A$ steps],
 [$j$ odd],[$A,5A$],[By heap $max(3900 A, 9a+228 A)$])

The first two entries are sufficient delays. The third gives an absolute heap and depends on $a$. For $j=1$, Theorem 1 gives the sharper optimal affine bound.

#sub[The layer just below multiples of $A$]
For $j>0$ predictions outside the multiples of $A$ agree by $a+38A$. For $3 ∤ n$, dividing $A n$ by $3$ reaches $3^(j-1)n$. By induction on the exact power of $3$ dividing the heap, its value is zero precisely for odd $n$ when $j$ is odd. For even $j>0$, it is nonzero for odd $n$ and zero for $n equiv 2 (mod 4)$.

#refs(("ExactThird","layers"), ("ExactThirdSync","outside"), ("SixWavesSharpSpectrum","limsup_half  ·  small  ·  spectrum"), ("SixWavesClassification","all_pointwise  ·  alternate"))

#pagebreak()

#head[07   /   THE PARITY CHANGE][Why powers of three alternate]

*Proof outline for Theorem 3.* For $j=0$ the verified last even zero of the $(1,5)$ game is $18$. The convergence criterion in #ref("OddExamples","pair1_5") gives 642. For $j>0$ we need only consider the cells $A n$.

#sub[Odd exponents preserve the zero positions]
The index steps are $1,5$. Halving stays in the cells, as does division by $3$ when $3 divides n$. Otherwise page 6 gives exactly the same zero test as in the game with $A=3$. Induction from $n=0$, omitting unavailable moves, gives
$ G_A(A n)=0 quad <=> quad G(3n)=0. $
The same argument transfers aligned all-one predictions. For $z=216 dot 6^k$, start at $A(9z-7)$ and test heap $A(11z-3)$. The nonzero guess at $9z-3$ propagates to $11z-3$, a true zero. The first copy uses initial ones for any still unupdated odd inputs. The delay is unbounded.

For each fixed start, choose the first such $z$ with $a+24A<=12A z$. In the second interval at scale $6z$, both histories have zeros at the five even indices from $18z+8$ through $18z+16$. These fix five consecutive full values starting at $18z+12$. Minimality of $z$ gives the absolute bound on page 6.

#sub[Positive even exponents eliminate long errors]
Put $L(n)=(3 ∤ n) or (9 divides n and 27 ∤ n)$. First, no positive even cell is zero. Check $2,4,6,10$ directly. Every other even index has an odd predecessor above $5$ prime to $3$, a zero by induction. It follows that odd indices with $L$ are true zeros from $54$ onward. Even indices congruent to $2$ modulo $4$ with $L$ have a zero half from $108$ onward. For even residues modulo $108$, read the ranks $R$ from left to right in steps of two.
#block(fill: mist, inset: (x: 6pt, y: 5pt), width:100%)[
  #set par(leading: .4em)
  #set text(size: 11.45pt)
  #align(center)[#raw("  0–34    3  0  3  4  5  0  5  0  5  0  1  0  1  0  1  2  3  0\n 36–70    3  0  3  4  5  0  5  0  5  6  7  0  7  0  1  8  1  0\n72–106    9  0  9 10 11  0 11  0 11  0  1  0  1  0  1  2  1  0")]
]

For all remaining even $n>=108$, some $d in {1,5}$ has $L(n-d)$ and both $R(n-d-1),R(n-d-5)<R(n)$. A predicted zero forces a nonzero at $n-d$. That odd index has no zero division input, so a smaller-rank even predecessor must be predicted zero. With $s=floor(a/A)+1$, this excludes even zeros at $n>=s+108+10R(n)$.

Odd errors from $s+223$ must fail $L$. Every error has an erroneous subtraction input. Two steps back, the distance must be $6$, the sole multiple of $3$ among $2,6,10$. Nine successive odd errors would visit residue $9$ modulo $27$, impossible. This yields odd agreement by $s+275$ and complete agreement by $a+281A$.

#refs(("SixWavesPower","Power.zeros"), ("SixWavesFamily","Power.witness  ·  Power.tail"), ("SixWavesEven","no_even"), ("OddRank","ranking"), ("SixWavesEvenSync","Square.full"))

#pagebreak()

#head[08   /   VERIFICATION][How to check the finite part]

For each pair $(B,t)$ below, a certificate proves full agreement from absolute heap $t$ for every start $a<=B$. Use the smallest eligible $B$. Direct comparison gives $2t<=3a+380$, with equality possible only at $718$ and $5038$ among starts below $7685$.

#tab((1fr,1fr,1fr,1fr,1fr,1fr), ..heads([$B$],[$t$],[$B$],[$t$],[$B$],[$t$]),
 [24],[91],[717],[823],[3,912],[3,975],
 [164],[227],[996],[1,267],[5,037],[5,143],
 [374],[437],[1,622],[1,685],[7,476],[7,747],
 [672],[735],[2,561],[2,624],[7,684],[7,759])

The kernel verifies the true zero positions through heap $4095$. Each chart starts with five unrestricted cells. Later cells carry any justified subset of five claims about their values, namely zero, nonzero, one, different from one, and fixed across histories. For example, a known division input of one excludes one. Five consecutive fixed cells suffice by page 5.

The first lower bound uses a separate 549-bit record for a legal all-zero guess starting at $718$. It reports zero at $1266$, where true play is nonzero. Restriction to later starts gives the same deadline through $996$. For $5038$ through $7476$ use the bit on page 4 with $z=216$. This completes the two initial cases of Theorem 2 and the equality cases of Theorem 1.

#sub[Replaying the formal proofs]
With Lean 4.37.1 installed, run these commands at the #link(repo)[repository root].
#block(fill: mist, width:100%, inset: 7pt)[
  #set text(size: 10.6pt)
  #raw("lake build IMark.Research.SixWavesSharp\nlake build IMark.Research.SixWavesClassification\nlake env leanchecker IMark.Research.SixWavesSharp\nlake env leanchecker IMark.Research.SixWavesClassification\nnode scripts/replay-six.mjs", block:true)
]
#hint[The last command is optional. The #link(src("scripts/replay-six.mjs"))[Node.js replay] independently enumerates all 7,685 early starts and checks samples at five scales. Each page links to the Lean sources. See the #link(src("VERIFY.md"))[verification guide] for project-wide checks.]

#sub[Reference and scope]
#hint[Gabriel Nivasch and Oz Rubinstein, #link(doi)[_A convergence technique for the game i-MARK_], _Theoretical Computer Science_ 1057 (2025), 115557. Section and table numbers follow #link(nr)[arXiv:2503.23196v1].]

#hint[This AI-assisted note has not undergone independent peer review. The formal checks establish the stated mathematical claims, without asserting priority. #link(src("PRIOR-ART.md"))[Literature notes]]

#refs(("SixWavesSharpChart","Chart.sound"), ("SixWavesSharpShort","Short.initial"), ("SixWavesSharpFirst","first  ·  second"), ("SixWavesSharp","optimal"))
