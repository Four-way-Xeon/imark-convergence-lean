import IMark.Research.Transfer14Check

/-!
# Local constraints for the parity of a count increment

There are sixteen quotient rows. Each group of five outcomes has
a bit giving the parity of its number of zeros. At a tested parent,
the parity of the parent and its three children must add up to an
even number. This is the parity of the count increment.
-/

namespace IMark.Long.Rank.Phase14.OddShell

open Transfer.Check

def atom (a r t : Nat) := 1 + a*2048 + r*128 + t

def p := atom 0
def half := atom 1
def third := atom 2
def clk (r d e : Nat) := atom 3 r (if d = 2 then e else 2+e)
def odd := atom 4

def nor (v a b c d j : Nat) : Clause :=
  if j = 0 then pos v ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg v ||| neg a
  else if j = 2 then neg v ||| neg b
  else if j = 3 then neg v ||| neg c
  else neg v ||| neg d

def gates (k i d j : Nat) : Clause :=
  let e := i%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k-4 else k-1
  let u := p parent (64-60/d+(i+5*e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then 4 ≤ k else k%4 ≠ 0) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def row (k i j : Nat) : Clause :=
  if i ≥ 124 then top else
  if j < 5 then nor (p k (i+4)) (p k i) (p k (i+3)) (half k i) (third k i) j
  else if j < 8 then gates k i 2 (j-5)
  else gates k i 3 (j-8)

def clock (r j : Nat) : Clause :=
  if 16 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 4 ≤ r ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r-4) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%4 ≠ 0 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r-1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def population (mask : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => population mask n + (mask.testBit n).toNat

def forbid (f : Nat → Nat) (mask : Nat) : Nat → Clause
  | 0 => 0
  | n+1 => forbid f mask n ||| (if mask.testBit n then neg (f n) else pos (f n))

def parity (f : Nat → Nat) (mask len : Nat) : Clause :=
  if population mask len % 2 = 1 then forbid f mask len else top

def block (r b i : Nat) := if i < 5 then p r (3+5*b+i) else odd r b

def family (r b a i : Nat) :=
  if i = 0 then odd r b else odd (r+1) (a+(i-1))

def test (r b e j : Nat) : Clause :=
  if r%4 ≠ 3 ∧ 24+e ≤ 3*b ∧ 3*b ≤ 46+e then
    neg (clk (r+1) 3 e) ||| parity (family r b (3*b-24-e)) j 4
  else top

def part (k i j : Nat) : Clause :=
  if k < 32 then row (k/2) (64*(k%2)+i) j
  else if k = 32 then clock i j
  else if k = 33 then if j = 1 then pos (p 15 64) else neg (p 15 59)
  else if k < 50 then
    if i < 25 then parity (block (k-34) i) j 6 else top
  else if k < 66 then test (k-50) (i/3) (i%3) j
  else top

def input (x : Nat) : Clause :=
  part ((x-1)/65536) (((x-1)/1024)%64) ((x-1)%1024)

end IMark.Long.Rank.Phase14.OddShell
