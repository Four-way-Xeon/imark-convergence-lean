import IMark.Research.Transfer14Check

/-!
# Two one-residue tests for the game with subtractions 2 and 3

In one group of 36 consecutive multiples of five, at least one is
assumed losing. Row r, column t denotes the heap a*n+t-36 where
a = 5 * 2^i * 3^j. The row index is i*stride+j. Coefficients in the
rows used for a sample are multiples of 30, so the tested residue is
independent of n. Exact division by two or three leads to a lower row.

The two resolution certificates use different rectangles. The one for
residue 17 uses four by three rows. The one for 23 uses three by five.
-/

namespace IMark.Long.Sample30

open Rank.Transfer.Check

def scales (h : Nat) : List Nat :=
  if h = 17 then [2,3,4,6,12] else [2,3,6,18,27,54]

def stride (h : Nat) := if h = 17 then 3 else 5
def coeff (h r : Nat) := 5 * 2^(r/stride h) * 3^(r%stride h)
def p (r t : Nat) := 1+2048*r+t
def target (h : Nat) := 2*stride h+2

def start (h : Nat) : Nat → Clause
  | 0 => 0
  | k+1 => pos (p (target h) (36+5*k)) ||| start h k

def play (z a b x y t : Nat) : Clause :=
  pos z ||| pos a ||| pos b ||| (if 2 ∣ t then pos x else 0) |||
    (if 3 ∣ t then pos y else 0)

def row (h r t j : Nat) : Clause :=
  if 15 ≤ r then start h 36
  else if 6 ≤ t ∧ t < 2048 then
    let a := coeff h r
    let x := p (r-stride h) ((t+36)/2)
    let y := p (r-1) ((t+72)/3)
    if j = 0 ∧ a = 2*coeff h (r-stride h) ∧ a = 3*coeff h (r-1) then
      play (p r t) (p r (t-2)) (p r (t-3)) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-2))
    else if j = 2 then neg (p r t) ||| neg (p r (t-3))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*coeff h (r-stride h) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*coeff h (r-1) then neg (p r t) ||| neg y
    else if j = 5 ∧ a/30 ∈ scales h ∧ a%30 = 0 ∧ t ≤ a+66 ∧ (t+24)%30 = h then
      pos (p r t)
    else top
  else top

def inputs (h u : Nat) : Clause :=
  row h ((u-1)/16384) ((u-1)/8%2048) ((u-1)%8)

end IMark.Long.Sample30
