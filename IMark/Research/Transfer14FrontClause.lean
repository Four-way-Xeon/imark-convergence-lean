import IMark.Research.Transfer14FrontCommon
import IMark.Research.Transfer14Check

/-!
# Shared finite transition test for both starred rows

Let n be the nearest block index to a proposed extra zero x, so
|x−5n| ≤ 2. Row r is centred at five times the integer part of
2^(r/7)·3^(r%7)·n/216. Column 52 represents the centre. Thus row
24 is the original row, and the two residues of the block centre
modulo two and three determine the quotient columns.

A mode is a pair consisting of one of eight states and one of thirty
residues. A forbidden pair (r,s) means that any zero in row r with
residue s modulo thirty would be a valid advancing step.
-/

namespace IMark.Long.Front.Local

open Rank.Transfer.Check

def atom (a r t : Nat) := 1 + a*6272 + r*128 + t
def p := atom 0
def half := atom 1
def third := atom 2
def clk (r d e : Nat) := atom 3 r (if d = 2 then e else 2+e)
def ban := atom 4
def mode (i : Nat) := 31361+i

def nor (v a b c d j : Nat) : Clause :=
  if j = 0 then pos v ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg v ||| neg a
  else if j = 2 then neg v ||| neg b
  else if j = 3 then neg v ||| neg c
  else neg v ||| neg d

def gates (k i d j : Nat) : Clause :=
  let e := i%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k-7 else k-1
  let u := p parent (52-48/d+(i+5*e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then 7 ≤ k else k%7 ≠ 0) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def row (g : Config) (k i j : Nat) : Clause :=
  if i ≥ 97 then top else
  if j < 5 then nor (p k (i+4)) (p k (i+4-g.u)) (p k (i+4-g.v)) (half k i) (third k i) j
  else if j < 8 then gates k i 2 (j-5)
  else gates k i 3 (j-8)

def clock (r j : Nat) : Clause :=
  if 49 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 7 ≤ r ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r-7) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%7 ≠ 0 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r-1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else if 4 ≤ r/7 ∧ 3 ≤ r%7 ∧ j = 70 then pos (clk r 2 0)
  else if 3 ≤ r/7 ∧ 4 ≤ r%7 ∧ j = 71 then pos (clk r 3 0)
  else top

def disj : Nat → Clause
  | 0 => 0
  | k+1 => pos (mode k) ||| disj k

def rootCol (s : Nat) := 50+(s+2)%5

def pick (g : Config) (i j : Nat) : Clause :=
  if j = 0 then disj 240
  else if 240 ≤ i then top
  else if j = 1 then
    if g.score (i/30) (i%30) > 72 then neg (mode i) else top
  else if j = 2 then neg (mode i) ||| pos (p 24 (rootCol (i%30)))
  else if j = 3 then neg (mode i) ||| pos (clk 24 2 (((i%30+2)/5)%2))
  else if j = 4 then neg (mode i) ||| pos (clk 24 3 (((i%30+2)/5)%3))
  else neg (mode i) ||| neg (p 24 (rootCol (i%30)+30))

def event (r i s : Nat) : Clause :=
  if i < 85 ∧ s < 30 ∧ 5 ∣ s+103-i then
    let a := (s+103-i)/5
    neg (clk r 2 (a%2)) ||| neg (clk r 3 (a%3)) ||| neg (p r (9+i)) ||| neg (ban r s)
  else top

def next (r u : Nat) := u+3-r/7

def allowed (g : Config) (r i s : Nat) : Bool :=
  let u := i/30
  let v := next r u
  decide (r/7 ≤ u+3 ∧ v ≤ 7 ∧ s < 30 ∧ s%5 ≠ g.u ∧ s%5 ≠ g.v ∧
    g.score v s ≤ 72 ∧ g.score v s + 25 ≤ g.score u (i%30) + 8*(r%7))

def select (g : Config) (r i s : Nat) : Clause :=
  if i < 240 ∧ allowed g r i s then neg (mode i) ||| pos (ban r s)
  else top

def part (g : Config) (k i j : Nat) : Clause :=
  if k < 49 then row g k i j
  else if k = 49 then clock i j
  else if k = 50 then pick g i j
  else if k < 100 then event (k-51) i j
  else if k < 149 then select g (k-100) i j
  else top

def input (g : Config) (u : Nat) : Clause :=
  part g ((u-1)/32768) (((u-1)/128)%256) ((u-1)%128)

end IMark.Long.Front.Local
