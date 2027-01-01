import IMark.Research.Transfer14Check

/-!
# Clauses for a ternary descent in the {2,3} game

Write x = 24(b+1). Row 4i+j, column t is the heap
(216 / (2^i 3^j)) b + t. The three main rows have centres
9x, 3x and x. The last row or column of the exponent rectangle
can still furnish exclusions, but a move may leave the rectangle,
so the positive recurrence is restricted to its interior.
-/

namespace IMark.Long.ThreeBridge23.Local

open Rank.Transfer.Check

def atom (r t : Nat) := 1+512*r+t

def rule (r t k : Nat) : Clause :=
  if r < 16 ∧ 3 ≤ t ∧ t < 512 then
    let a := atom r t
    let b := atom r (t-2)
    let c := atom r (t-3)
    let h := atom (r+4) (t/2)
    let q := atom (r+1) (t/3)
    if k = 0 ∧ r < 12 ∧ r%4 < 3 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 12 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%4 < 3 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def boundary (k : Nat) : Clause :=
  if k = 0 then pos (atom 0 214)
  else if k = 1 then pos (atom 0 218)
  else if k = 2 then pos (atom 1 84) ||| pos (atom 1 94)
  else if k = 3 then pos (atom 0 198) ||| pos (atom 0 228) ||| pos (atom 0 238)
  else if k = 4 then neg (atom 2 22) ||| neg (atom 2 26) |||
    neg (atom 1 70) ||| neg (atom 1 74) ||| neg (atom 1 54) ||| neg (atom 1 84)
  else top

def input (n : Nat) : Clause :=
  let i := n-1
  if i/4096 = 16 then boundary (i%8)
  else rule (i/4096) (i/8%512) (i%8)

end IMark.Long.ThreeBridge23.Local
