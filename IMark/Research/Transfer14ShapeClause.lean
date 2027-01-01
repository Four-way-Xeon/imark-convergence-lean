import IMark.Research.ThreeBridge23Clause

/-!
# Recovering both zero classes on the index scale

The rule clauses come directly from the ternary descent model.
At row 9, column t represents the heap 18b+t. A tag q says that
the pair q±1 has no zero in columns 20 through 24, even though
some column congruent to q±2 between 14 and 31 is also nonzero.
Row 0 has no zero at columns 12, 24, ..., 504.
-/

namespace IMark.Long.Train.Twelve.Shape

open Rank.Transfer.Check ThreeBridge23.Local

def tag (q : Nat) := 8200+q

def choose (i j : Nat) : Clause :=
  if j = 0 then pos (tag 0) ||| pos (tag 1) ||| pos (tag 2) ||| pos (tag 3) ||| pos (tag 4)
  else if i%12 = 0 ∧ 12 ≤ i ∧ i ≤ 504 then neg (atom 0 i)
  else top

def hole (q : Nat) : Nat → Clause
  | 0 => 0
  | k+1 =>
    if (14+k+2)%5 = q%5 ∨ (14+k)%5 = (q+2)%5 then
      neg (atom 9 (14+k)) ||| hole q k
    else hole q k

def test (q j : Nat) : Clause :=
  if q < 5 then
    if j = 0 then neg (tag q) ||| hole q 18
    else if j ≤ 5 ∧ ((19+j+1)%5 = q%5 ∨ (19+j)%5 = (q+1)%5) then
      neg (tag q) ||| neg (atom 9 (19+j))
    else top
  else top

def clause (r i j : Nat) : Clause :=
  if r < 16 then rule r i j
  else if r = 16 then choose i j
  else if r = 17 then test i j
  else top

def input (n : Nat) : Clause :=
  clause ((n-1)/4096) (((n-1)/8)%512) ((n-1)%8)

end IMark.Long.Train.Twelve.Shape
