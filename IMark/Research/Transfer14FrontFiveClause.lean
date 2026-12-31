import IMark.Research.Transfer14FrontClause

/-!
# Five consecutive hits in an exactly aligned quotient grid

The top block index is 6^6 times a parameter h. Row r has block
index 2^(6-r/7) 3^(6-r%7) times h. We use the rows with both
exponents still positive for the recurrence and need one further
quotient at the boundary. Column 240 is the centre of each row.
-/

namespace IMark.Long.Train.Aligned

open Rank.Transfer.Check

def p (r i : Nat) := 1+512*r+i
def blocked := 32000

def gate (r i d : Nat) :=
  if i%d = 0 then p (if d = 2 then r+7 else r+1) (240-240/d+i/d)
  else blocked

def part (u v r i j : Nat) : Clause :=
  if r = 49 then
    if j = 0 then pos (p 0 240) else neg blocked
  else if r/7 < 6 ∧ r%7 < 6 ∧ 165 ≤ i ∧ i ≤ 315 then
    if j < 5 then Front.Local.nor (p r i) (p r (i-u)) (p r (i-v))
      (gate r i 2) (gate r i 3) j
    else if i%5 = 0 ∧ i ≤ 295 then
      neg (p r i) ||| neg (p r (i+5)) ||| neg (p r (i+10)) |||
        neg (p r (i+15)) ||| neg (p r (i+20))
    else top
  else top

def input (u v t : Nat) : Clause :=
  part u v ((t-1)/32768) (((t-1)/32)%1024) ((t-1)%32)

end IMark.Long.Train.Aligned
