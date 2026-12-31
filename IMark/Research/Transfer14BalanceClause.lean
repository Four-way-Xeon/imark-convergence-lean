import IMark.Research.Transfer14Check

/-!
# Local constraints for the count identity

The nine rows are centred at five times the quotients of n by 2^i 3^j
for i,j in {0,1,2}. Column 34 is the centre of a row. The update at
column i+4 reads the two subtraction inputs at i and i+3.

Two flags per block indicate a loss of at least one and at least two.
Both the five-site count and the comparison of a loss with the sum of
three child losses use eight literals. A block needs exactly two true
literals. For a triple, complementing the two parent flags leaves at
most two true literals when the combined shortage does not increase.
-/

namespace IMark.Long.Rank.Phase14.Balance

open Transfer.Check

def atom (a r t : Nat) := 1 + a*1152 + r*128 + t

def p := atom 0
def half := atom 1
def third := atom 2
def clk (r d e : Nat) := atom 3 r (if d = 2 then e else 2+e)
def loss := atom 4
def empty := atom 5
def blank := atom 6 0 0

def nor (v a b c d j : Nat) : Clause :=
  if j = 0 then pos v ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg v ||| neg a
  else if j = 2 then neg v ||| neg b
  else if j = 3 then neg v ||| neg c
  else neg v ||| neg d

def gates (k i d j : Nat) : Clause :=
  let e := i%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k-3 else k-1
  let u := p parent (34-30/d+(i+5*e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then 3 ≤ k else k%3 ≠ 0) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def row (k i j : Nat) : Clause :=
  if i ≥ 64 then top else
  if j < 5 then nor (p k (i+4)) (p k i) (p k (i+3)) (half k i) (third k i) j
  else if j < 8 then gates k i 2 (j-5)
  else gates k i 3 (j-8)

def clock (r j : Nat) : Clause :=
  if 9 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 3 ≤ r ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r-3) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%3 ≠ 0 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r-1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def basic (j : Nat) : Clause :=
  if j = 0 then neg blank
  else if j = 1 then pos (p 8 34)
  else neg (p 8 29)

def yes (f : Nat → Nat) (s i : Nat) := if i < s then neg (f i) else pos (f i)
def no (f : Nat → Nat) (s i : Nat) := if i < s then pos (f i) else neg (f i)

/-- Exclude one position and take a disjunction over the others. -/
def except (f : Nat → Nat) (s j : Nat) : Nat → Clause
  | 0 => 0
  | n+1 => (if n = j then 0 else yes f s n) ||| except f s j n

def atMostTwo (f : Nat → Nat) (s j : Nat) : Clause :=
  let a := (j-8)/64
  let b := ((j-8)/8)%8
  let c := (j-8)%8
  if a < b ∧ b < c then no f s a ||| no f s b ||| no f s c else top

def exactlyTwo (f : Nat → Nat) (s j : Nat) : Clause :=
  if j < 8 then except f s j 8 else atMostTwo f s j

def blockAtoms (r b i : Nat) :=
  if i = 0 then loss r b else
  if i = 1 then empty r b else
  if i < 7 then p r (3+5*b+(i-2)) else blank

def tripleAtoms (r b a i : Nat) :=
  if i = 0 then loss r b else
  if i = 1 then empty r b else
  if i < 5 then loss (r+1) (a+(i-2)) else empty (r+1) (a+(i-5))

def triple (r b e j : Nat) : Clause :=
  if r%3 ≠ 2 ∧ b < 13 ∧ 12+e ≤ 3*b ∧ 3*b ≤ 22+e then
    neg (clk (r+1) 3 e) ||| atMostTwo (tripleAtoms r b (3*b-12-e)) 2 j
  else top

def part (k i j : Nat) : Clause :=
  if k < 9 then row k i j
  else if k = 9 then clock i j
  else if k = 10 then basic j
  else if k < 20 then
    if i < 13 then exactlyTwo (blockAtoms (k-11) i) 0 j else top
  else if k < 29 then triple (k-20) (i/3) (i%3) j
  else top

def input (x : Nat) : Clause :=
  part ((x-1)/65536) (((x-1)/1024)%64) ((x-1)%1024)

end IMark.Long.Rank.Phase14.Balance
