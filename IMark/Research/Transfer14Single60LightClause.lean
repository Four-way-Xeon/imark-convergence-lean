import IMark.Research.Transfer14Single60Clause

/-!
# The first three quotient levels for a single losing centre

The candidate is at 5n = 36b+t on row 5 except for short lists of
residues modulo 36. For those residues use 216b+t in the first game
or 108b+t in the second. Three classes modulo 108 in the second game
are left to the deeper certificate.
-/

namespace IMark.Long.Train.Single60.Light

open Rank.Transfer.Check

def rare (y : Nat) : Prop := y%108 = 65 ∨ y%108 = 70 ∨ y%108 = 97

def extra (u y : Nat) : Prop :=
  if u = 1 then y%36 ∈ [3,33,21,31,5,10] else y%36 ∈ [25,29,34]

instance (y : Nat) : Decidable (rare y) := by unfold rare; infer_instance

instance (u y : Nat) : Decidable (extra u y) := by unfold extra; split <;> infer_instance

def enabled (u t : Nat) : Prop :=
  (24 ≤ t ∧ t < 60 ∧ ¬ extra u t) ∨
  (extra u t ∧ ((u = 1 ∧ 144 ≤ t ∧ t < 360) ∨
    (u = 2 ∧ 72 ≤ t ∧ t < 180 ∧ ¬ rare t)))

instance (u t : Nat) : Decidable (enabled u t) := by unfold enabled; infer_instance

def target (u t : Nat) := if t < 60 then 5 else if u = 1 then 0 else 4
def phase (u t : Nat) := (5-((if target u t = 4 then 2 else 1)*t)%5)%5
def key (q : Nat) := 8700+q

def choose (u : Nat) : Nat → Clause
  | 0 => 0
  | t+1 => if enabled u t then pos (tag t) ||| choose u t else choose u t

def pick (u t j : Nat) : Clause :=
  if enabled u t then
    if j = 0 then neg (tag t) ||| pos (key (phase u t))
    else neg (tag t) ||| pos (atom (target u t) t)
  else top

def factor (r : Nat) := 2^(r/4)*3^(r%4)

def test (u r i q : Nat) : Clause :=
  if r ∈ [0,1,2,4,5,6] ∧ i < 512 ∧ i < 504/factor r+24 ∧ q < 5 ∧
      (coeff r*q+i)%60 = 24*u then
    neg (key q) ||| pos (atom r i)
  else top

def part (u v r i j : Nat) : Clause :=
  if r < 16 then rule u v r i j
  else if r = 16 then choose u 360
  else if r = 17 then pick u i j
  else test u (r-18) i j

def formula (u v n : Nat) : Clause :=
  part u v ((n-1)/4096) (((n-1)/8)%512) ((n-1)%8)

end IMark.Long.Train.Single60.Light
