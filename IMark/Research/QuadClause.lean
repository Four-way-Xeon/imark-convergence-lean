import IMark.Research.TwinSixClause

/-!
# Four equal outcome windows, at centres six apart modulo 36

Row 25*s + 5*h + j is the game at the s-th centre divided by
2^h * 3^j. Only the four top rows share outcome variables.
The auxiliary flags record a discrepancy at distance thirty.
-/

namespace IMark.Long.Quad

open Rank.Transfer.Check
open TwinSix (atom clk residue rule)

def zero (r t : Nat) := atom (if r%25 = 0 then 0 else r) t

def child (r i d : Nat) :=
  zero (if d = 2 then r+5 else r+1) (154-150/d+(i+(d-i%d)%d)/d)

def row (u v r i j : Nat) : Clause :=
  if 300 < i ∨ 20 ≤ r%25 ∨ 4 ≤ r%5 then top
  else rule (zero r (i+4)) (zero r (i+4-u)) (zero r (i+4-v))
    (residue r i 2) (residue r i 3) (child r i 2) (child r i 3) j

def clock (r j : Nat) : Clause :=
  if 100 ≤ r then top
  else if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 40 ≤ j ∧ j < 46 ∧ r%25 < 20 then
    let s := j-40
    neg (clk r 2 (s%2)) ||| neg (clk (r+5) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if 50 ≤ j ∧ j < 56 ∧ r%5 < 4 then
    let s := j-50
    neg (clk r 3 (s%3)) ||| neg (clk (r+1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def anchor (s d : Nat) : Clause :=
  if s < 4 ∧ (d = 2 ∨ d = 3) then pos (clk (25*s) d 0) else top

def phase (s d : Nat) : Clause :=
  if s < 4 ∧ (d = 2 ∨ d = 3) then pos (clk (25*s+6) d (s%d)) else top

def flag (i : Nat) := atom 100 i

def any : Nat → Clause
  | 0 => 0
  | i+1 => any i ||| pos (flag i)

def mismatch (i j : Nat) : Clause :=
  if 36 ≤ i then top
  else if j = 0 then neg (flag i) ||| pos (zero 0 (154+i)) ||| pos (zero 0 (184+i))
  else neg (flag i) ||| neg (zero 0 (154+i)) ||| neg (zero 0 (184+i))

def input (u v n : Nat) : Clause :=
  let r := (n-1)/32768
  let i := (n-1)/64%512
  let j := (n-1)%64
  if r < 100 then row u v r i j
  else if r = 100 then clock i j
  else if r = 101 then anchor i j
  else if r = 102 then phase i j
  else if r = 103 then any 36
  else mismatch i j

end IMark.Long.Quad
