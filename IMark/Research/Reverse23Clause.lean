import IMark.Research.Transfer14Check

/-!
# Finite constraints for reversing two scaled observations

The rows are placed at 2^i 3^j times a positive base, with
0 ≤ i,j ≤ 5. A position t stores the outcome at offset t−60.
The central row is (4,4), row 28. The sampled rows (5,4) and (4,5)
have indices 34 and 29. Only equations at valid positive heaps enter.
-/

namespace IMark.Long.Reverse23

open Rank.Transfer.Check

/-- Digit 60 refers to the anchor itself. -/
def twice : List Nat := [32,36,49,54,58,60,61,62,70,78,82,94]
def triple : List Nat := [34,63,69,70,72,90]

def factor (r : Nat) := 2^(r/6%6)*3^(r%6)

def atom (r t : Nat) := 2+128*r+t

def half (r t : Nat) := if t%2 = 0 then atom (r-6) (30+t/2) else 1
def third (r t : Nat) := if t%3 = 0 then atom (r-1) (40+t/3) else 1

def nor (z a b c d j : Nat) : Clause :=
  if j = 0 then pos z ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg z ||| neg a
  else if j = 2 then neg z ||| neg b
  else if j = 3 then neg z ||| neg c
  else neg z ||| neg d

def row (r t j : Nat) : Clause :=
  if r/6%6 = 0 ∨ r%6 = 0 ∨ t < 3 ∨ 120 < t ∨ factor r+t < 63 then top
  else nor (atom r t) (atom r (t-2)) (atom r (t-3)) (half r t) (third r t) j

end IMark.Long.Reverse23
