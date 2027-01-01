import IMark.Research.CrossTests

/-!
# Four explicit comparisons of the two error words

For starts a and b the two words consist of 32 flags each, using
the all-zero guess against the actual outcome. A flag is the
disagreement about zero, so the two words can be compared without
comparing full Grundy values.

Containment of either word in the other detects the corresponding
game. Disjointness detects convergence in at least one of the games.
Equality detects convergence in both. In the last test one can just
compare the predicted and actual parities of the two losing bits.
-/

namespace IMark.Long.Cross
open Rank

def All (P : Nat → Nat → Nat → Prop) := ∃ t, ∀ a b, P a b t
def Each (P : Nat → Nat → Nat → Prop) := ∀ a b, ∃ t, P a b t

def Sub14 (a b t : Nat) :=
  ∀ j, j < 32 → (first a t).flag j = true → (second b t).flag j = true

def Sub23 (a b t : Nat) :=
  ∀ j, j < 32 → (second b t).flag j = true → (first a t).flag j = true

def Disjoint (a b t : Nat) :=
  ∀ j, j < 32 → ¬ ((first a t).flag j = true ∧ (second b t).flag j = true)

def Match (a b t : Nat) :=
  ∀ j, j < 32 → (first a t).flag j = (second b t).flag j

/-- Exactly one of the two forecasts describes a losing heap. -/
def Parity (f g : Nat → Nat) (x y : Nat) := ¬ (f x = 0 ↔ g y = 0)

def ParityTest (a b t : Nat) :=
  ∀ j, j < 32 →
    (Parity (guess 1 4 a 0) (guess 2 3 b 0) (origin a t+34+j) (origin b t+34+j) ↔
     Parity (value 1 4) (value 2 3) (origin a t+34+j) (origin b t+34+j))

theorem parity_iff (a b t : Nat) : ParityTest a b t ↔ Match a b t := by
  unfold ParityTest Match
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [Bool.eq_iff_iff]
  simp only [Parity,Pair.flag,first,second,probe]
  grind

private theorem criterion {R : Bool → Bool → Prop} {P : Nat → Nat → Nat → Prop}
    (good : ¬ R false false) (eq : ∀ a b t, Test R a b t t ↔ P a b t) :
    (Reads R (Uniform 1 4) (Uniform 2 3) ↔ All P) ∧
    (Reads R (Pointwise 1 4) (Pointwise 2 3) ↔ Each P) := by
  simp only [uniform_iff good,pointwise_iff good,eq,All,Each,and_self]

theorem first_iff :
    (Uniform 1 4 ↔ All Sub14) ∧ (Pointwise 1 4 ↔ Each Sub14) := by
  have e := criterion (P := Sub14) (R := fun p q => p = true ∧ q = false) (by decide)
    (by simp [Test,Quiet,Sub14])
  simpa [Reads] using e

theorem second_iff :
    (Uniform 2 3 ↔ All Sub23) ∧ (Pointwise 2 3 ↔ Each Sub23) := by
  have e := criterion (P := Sub23) (R := fun p q => q = true ∧ p = false) (by decide)
    (by simp [Test,Quiet,Sub23])
  simpa [Reads] using e

theorem either_iff :
    ((Uniform 1 4 ∨ Uniform 2 3) ↔ All Disjoint) ∧
    ((Pointwise 1 4 ∨ Pointwise 2 3) ↔ Each Disjoint) := by
  have e := criterion (P := Disjoint) (R := fun p q => p = true ∧ q = true) (by decide)
    (fun _ _ _ => Iff.rfl)
  simpa [Reads] using e

theorem both_iff :
    ((Uniform 1 4 ∧ Uniform 2 3) ↔ All Match) ∧
    ((Pointwise 1 4 ∧ Pointwise 2 3) ↔ Each Match) := by
  have e := criterion (P := Match) (R := fun p q => p ≠ q) (by decide)
    (by simp [Test,Quiet,Match])
  simpa [Reads] using e

theorem both_iff_parity :
    ((Uniform 1 4 ∧ Uniform 2 3) ↔ All ParityTest) ∧
    ((Pointwise 1 4 ∧ Pointwise 2 3) ↔ Each ParityTest) := by
  simpa only [All,Each,parity_iff] using both_iff

end IMark.Long.Cross
