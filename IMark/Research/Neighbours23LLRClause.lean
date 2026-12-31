import IMark.Research.Transfer14Check

/-!
# Three successive rows of an aligned rectangle

Use row 4i+j for the centre 2^i 3^j x, with 0 ≤ i ≤ 7 and
0 ≤ j ≤ 3. The column t is the distance to the left. All cells
exclude zeros at distances 2 and 3. The forbidden pattern has left
zeros in rows j=3 and j=2, then a missing left zero in row j=1.
-/

namespace IMark.Long.Neighbours23.LLR

open Rank.Transfer.Check

def p (r t : Nat) := 1+160*r+t

def play (z a b h v t q : Nat) : Clause :=
  if q = 0 then
    pos z ||| pos a ||| pos b ||| (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos v else 0)
  else if q = 1 then neg z ||| neg a
  else if q = 2 then neg z ||| neg b
  else if q = 3 ∧ 2 ∣ t then neg z ||| neg h
  else if q = 4 ∧ 3 ∣ t then neg z ||| neg v
  else top

def row (r t q : Nat) : Clause :=
  if 32 ≤ r then top
  else if t = 1 ∧ q = 5 then neg (p r 2)
  else if t = 1 ∧ q = 6 then neg (p r 3)
  else if t = 1 ∧ q = 7 then
    if r%4 = 0 then top else if r%4 = 1 then neg (p r 1) else pos (p r 1)
  else if 4 ≤ r ∧ 0 < r%4 ∧ 1 ≤ t ∧ t ≤ 142 then
    play (p r t) (p r (t+2)) (p r (t+3)) (p (r-4) (t/2)) (p (r-1) (t/3)) t q
  else top

def input (u : Nat) : Clause := row ((u-1)/1280) ((u-1)/8%160) ((u-1)%8)

end IMark.Long.Neighbours23.LLR
