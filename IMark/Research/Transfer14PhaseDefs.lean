import IMark.Research.RankLiftGeneral

/-!
# The local phases of the first starred game

Two zeros a distance two apart, ending at m, determine a centre
m−1 modulo five. We use the doubled class 2(m−1), so consecutive
motion can be expressed by the balanced steps −1, 0 and 1.
-/

namespace IMark.Long.Rank.Phase14

abbrev zeroAt := Lift.zeroAt
abbrev bal := Lift.bal
abbrev base := Lift.base
abbrev sign := Lift.sign
abbrev topStep := Lift.topStep
abbrev off := Lift.off
abbrev small := Lift.small
abbrev old := Phase.old 2 (-2)
abbrev change := Phase.change 2
abbrev zone := Phase.zone 2 (-2)

/-- Every four consecutive positions contain a disagreement with truth. -/
def Separate (a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a ≤ m → ∃ i, i < 4 ∧ zeroAt (value 1 4) (m+i) ≠ zeroAt f (m+i)

def Pair (m : Nat) : Prop :=
  zeroAt (value 1 4) m = true ∧ zeroAt (value 1 4) (m-2) = true

instance (m : Nat) : Decidable (Pair m) := by unfold Pair; infer_instance

abbrev Recent := Phase.Recent Pair

def jumpOK (g : Nat) : Prop := -1 ≤ bal (2*g) ∧ bal (2*g) ≤ 1

instance (g : Nat) : Decidable (jumpOK g) := by unfold jumpOK; infer_instance

/-- The 5-by-5 rectangle of divisors 2^i 3^j, in descending exponents. -/
def den (r : Nat) := 2^(4-r/5) * 3^(4-r%5)
def parent (s : Nat) := if s ≤ 3 then 19 else 23
def rootRow (r : Nat) : Prop := r = 19 ∨ r = 23 ∨ r = 24
instance (r : Nat) : Decidable (rootRow r) := by unfold rootRow; infer_instance

/-- Modes 2 and 4 are main-row jumps. Modes 3 and 5 are upstream jumps
at exact multiples. A row of the final two tests is centred at one of
`n/2,n/3,n` and covers offsets −42 through 42. -/
inductive Fault (n : Nat) : Nat → Nat → Nat → Prop
  | gap (bad : ∀ i, 1 ≤ i → i ≤ 20 → ¬ Pair (n-i)) : Fault n 0 1 1
  | jump {g : Nat} (hg : Recent n g) (hit : Pair n) (bad : ¬ jumpOK g) : Fault n 1 g 1
  | link {s g h : Nat} (hs : 2 ≤ s ∧ s ≤ 5) (hg : Recent n g)
      (hh : Recent ((n-1)/base s + 1) h)
      (hit : if topStep s then Pair n else base s ∣ n ∧ Pair (n/base s))
      (bad : ¬ small (old s (n%base s) g h + change s g h)) : Fault n s g h
  | isolated (hz : zeroAt (value 1 4) n = true)
      (bad : ∀ i, i ≤ 70 → i%5 = 0 → ¬Pair (n-35+i) ∧ ¬Pair (n-35+i+2)) :
      Fault n 6 1 1
  | side {s : Nat} (hs : s = 7 ∨ s = 8) (hd : 6 ∣ n)
      (bad : ∀ r, rootRow r → ∀ i, i ≤ 84 →
        Pair (n/den r + i - 42) → zone s i) : Fault n s 1 1

/-- A single threshold suffices for every local test. -/
def Valid (n : Nat) : Prop := ∀ s g h, ¬ Fault n s g h

end IMark.Long.Rank.Phase14
