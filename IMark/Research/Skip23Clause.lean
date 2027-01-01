import IMark.Research.Transfer14Check

/-!
# Clauses for repairing a missed ternary observation

For x = 288b with b positive, a cell (6i+j,t) represents
27x/(2^i 3^j) + t − 60. The scale check ensures that the current
heap is at least three even when b is one. Only interior rows
assert that all possible division moves have been listed.
-/

namespace IMark.Long.Skip23.Local

open Rank.Transfer.Check

def scale (r : Nat) := 2^(5-r/6) * 3^(5-r%6)
def atom (r t : Nat) := 1+128*r+t

def rule (r t k : Nat) : Clause :=
  if r < 36 ∧ 3 ≤ t ∧ t < 128 ∧ 63 ≤ scale r+t then
    let a := atom r t
    let b := atom r (t-2)
    let c := atom r (t-3)
    let h := atom (r+6) (30+t/2)
    let q := atom (r+1) (40+t/3)
    if k = 0 ∧ r < 30 ∧ r%6 < 5 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 30 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%6 < 5 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def boundary (k : Nat) : Clause :=
  if k = 0 then pos (atom 0 58)
  else if k = 1 then pos (atom 0 62)
  else if k = 2 then pos (atom 0 72) ||| pos (atom 0 82)
  else if k = 3 then pos (atom 2 72) ||| pos (atom 2 82)
  else if k = 4 then pos (atom 3 72) ||| pos (atom 3 82) |||
    pos (atom 2 42) ||| pos (atom 2 62) ||| pos (atom 2 78)
  else if k = 5 then neg (atom 1 72)
  else top

def input (n : Nat) : Clause :=
  let i := n-1
  if i/1024 = 36 then boundary (i%8)
  else rule (i/1024) (i/8%128) (i%8)

end IMark.Long.Skip23.Local
