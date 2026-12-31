import IMark.Research.Transfer14FrontClause

/-!
# Ruling out persistently isolated single and double centre hits

Row r is centred at 5⌊n/(2^(r/5) 3^(r%5))⌋ with column 60 at the
centre. A clock records one remainder of the block index. The twenty-five
rows all retain their own fixed-width interval, so quotient data at
different depths can be combined. The local test for {2,3} has one
additional alternative, inheritance from ⌈n/3⌉ when n is not divisible
by three.
-/

namespace IMark.Long.Train.TripleTest

open Rank.Transfer.Check

def atom (a r t : Nat) := 1+a*3200+r*128+t
def p := atom 0
def half := atom 1
def third := atom 2
def clk (r d e : Nat) := atom 3 r (if d = 2 then e else 2+e)

def gates (k i d j : Nat) : Clause :=
  let e := i%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k+5 else k+1
  let u := p parent (60-60/d+(i+5*e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then k < 20 else k%5 < 4) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def row (u v k i j : Nat) : Clause :=
  if i < 4 ∨ 120 < i then top else
  if j < 5 then Front.Local.nor (p k i) (p k (i-u)) (p k (i-v)) (half k i) (third k i) j
  else if j < 8 then gates k i 2 (j-5)
  else if j < 11 then gates k i 3 (j-8)
  else if 10 ≤ i ∧ i%5 = 0 then neg (p k i) ||| neg (p k (i-5)) ||| neg (p k (i-10))
  else top

def clock (r j : Nat) : Clause :=
  if 25 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if r < 20 ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r+5) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%5 < 4 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r+1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def part (u v k i j : Nat) : Clause :=
  if k < 25 then row u v k i j
  else if k = 25 then clock i j
  else if j = 0 then pos (p 0 60)
  else if u = 2 then pos (clk 0 3 0) ||| neg (p 1 65)
  else top

def input (u v t : Nat) : Clause :=
  part u v ((t-1)/32768) (((t-1)/128)%256) ((t-1)%128)

end IMark.Long.Train.TripleTest
