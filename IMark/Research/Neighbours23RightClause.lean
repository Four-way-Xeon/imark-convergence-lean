import IMark.Research.Neighbours23LLRClause

/-!
# A local test to the left of a right-neighbour rectangle

Rows 5*i+j represent the centres 2^i * 3^j * x. Each row prescribes
distances one through five to the left. All further input clauses
are instances of the game recurrence or of the negated conclusion.
The four tested centres have row indices 23, 24, 28 and 29.
-/

namespace IMark.Long.Neighbours23.RightTest

open Rank.Transfer.Check

def p (r t : Nat) := 1+336*r+t

/-- Distances to the left that must have value zero, up to forty. -/
def offsets := [4,5,9,13,14,19,20,24,25,31,32,36,37]

def miss : Nat → Clause
  | 0 => 0
  | t+1 => miss t ||| (if t+1 ∈ offsets then neg (p 24 (t+1)) else pos (p 24 (t+1)))

def failure (q : Nat) : Clause :=
  (if q = 0 then pos (p 24 41) ||| pos (p 29 41)
   else if q = 1 then neg (p 24 41) ||| neg (p 29 41)
   else pos (p 24 41) ||| pos (p 23 41) ||| neg (p 28 41)) ||| miss 40

def row (r t q : Nat) : Clause :=
  if 30 ≤ r then failure q
  else if q = 5 ∧ 1 ≤ t ∧ t ≤ 5 then
    if t < 4 then neg (p r t) else pos (p r t)
  else if 5 ≤ r ∧ 0 < r%5 ∧ 1 ≤ t ∧ t ≤ 330 then
    LLR.play (p r t) (p r (t+2)) (p r (t+3)) (p (r-5) (t/2)) (p (r-1) (t/3)) t q
  else top

def input (u : Nat) : Clause := row ((u-1)/4096) ((u-1)/8%512) ((u-1)%8)

end IMark.Long.Neighbours23.RightTest
