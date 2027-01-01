import IMark.Research.Transfer14Check

/-!
# From either marked residue to a zero at 20j+1

At row 4a+b the heap is 432B/(2^a·3^b)+t. Row 9 has coefficient
36. A tag 2t+s records a zero at 36B+t-s, where 36B+t is a multiple
of five, or a multiple of ten when s=1. Each active row tests for
the absence of zeros in residue one modulo twenty.
-/

namespace IMark.Long.RightTwenty

open Rank.Transfer.Check

def coeff (r : Nat) := 2^(4-r/4)*3^(3-r%4)
def tag (t : Nat) := 20500+t
def mode (q : Nat) := 20700+q

def atom (r t : Nat) := 1+1024*r+t

def rule (u v r t k : Nat) : Clause :=
  if r < 20 ∧ v ≤ t ∧ t < 1024 then
    let a := atom r t
    let b := atom r (t-u)
    let c := atom r (t-v)
    let h := atom (r+4) (t/2)
    let q := atom (r+1) (t/3)
    if k = 0 ∧ r < 16 ∧ r%4 < 3 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 16 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%4 < 3 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def enabled (w : Nat) : Prop := 72 ≤ w ∧ w < 144 ∧ w%4 ≠ 3

instance (w : Nat) : Decidable (enabled w) := by unfold enabled; infer_instance

def choose : Nat → Clause
  | 0 => 0
  | w+1 => if enabled w then pos (tag w) ||| choose w else choose w

def phase (w : Nat) := (5-(w/2)%5)%5

def pick (w j : Nat) : Clause :=
  if enabled w then
    if j = 0 then neg (tag w) ||| pos (mode (phase w))
    else neg (tag w) ||| pos (atom 9 (w/2-w%2))
  else top

def test (r i q : Nat) : Clause :=
  if r < 20 ∧ 36 ≤ coeff r ∧ coeff r ≤ 432 ∧ 4 ∣ coeff r ∧
      i < 1024 ∧ q < 5 ∧ (coeff r*q+i)%20 = 1 then
    neg (mode q) ||| neg (atom r i)
  else top

def part (r i j : Nat) : Clause :=
  if r < 20 then rule 2 3 r i j
  else if r = 20 then choose 144
  else if r = 21 then pick i j
  else test (r-22) i j

def input (n : Nat) : Clause :=
  part ((n-1)/8192) (((n-1)/8)%1024) ((n-1)%8)

end IMark.Long.RightTwenty
