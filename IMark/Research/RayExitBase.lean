import IMark.Research.RaySampleExamples
import IMark.Research.RayActual14

/-!
# Intrinsic exceptions for the first starred game

The three tests below require only a heap and its own outcome.
No catalogue or candidate index is part of their definition.
-/

namespace IMark.Long.Rank.Phase14.Exit

open Tail

abbrev Z (x : Nat) := value 1 4 x = 0

/-- Losing centres, losing mirrors and even-indexed losing events. -/
def Bad (x : Nat) : Prop := Z x ∧ (x%5=0 ∨ x%5=2 ∨ x%10=8)

def Clear (P : Nat) : Prop := ∀ x, P < x → ¬ Bad x

structure Last (P : Nat) : Prop where
  hit : Bad P
  clear : Clear P

variable {P Q n x : Nat}

theorem Last.large (h : Last P) : 2250025 ≤ P :=
  Nat.le_of_not_gt fun lt => h.clear _ lt
    ⟨SparseWaves.Sample.first_value,Or.inl (by decide)⟩

theorem Last.unique (h : Last P) (w : Last Q) : P=Q := by
  exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => w.clear P lt h.hit)
    (Nat.le_of_not_gt fun lt => h.clear Q lt w.hit)

theorem Clear.off (h : Clear P) (lt : P < x) (res : x%5=0 ∨ x%5=2 ∨ x%10=8) :
    ¬ Z x := fun z => h x lt ⟨z,res⟩

theorem Clear.odd (h : Clear P) (lt : P < 5*n-2) (e : event n) : ¬ 2 ∣ n := by
  exact fun even => h.off lt (by omega) e

theorem Clear.failure (h : Clear P) : ¬ Pointwise 1 4 := by
  intro yes
  obtain ⟨x,lo,d,z⟩ := (Stars.pointwise_iff_five (Or.inl ⟨rfl,rfl⟩)).mp yes (P+1)
  exact h.off (by omega : P < x) (by omega) z

private theorem attain (h : Clear P) : ∃ Q, Last Q := by
  induction P with
  | zero =>
    exact False.elim (h _ (by decide : 0 < 2250025)
      ⟨SparseWaves.Sample.first_value,.inl (by decide)⟩)
  | succ P ih =>
    by_cases hit : Bad (P+1)
    · exact ⟨_,hit,h⟩
    apply ih
    intro x lo
    by_cases eq : x=P+1
    · exact eq.symm ▸ hit
    exact h x (by omega)

theorem failure_iff_last : ¬Pointwise 1 4 ↔ ∃ P, Last P := by
  constructor
  · intro fail
    obtain ⟨b,h⟩ := failure_iff.mp fail
    apply attain (P := 5*b+10)
    rintro x lo ⟨z,r|r|r⟩
    · exact h.center (x/5) (by omega) (by rwa [show 5*(x/5)=x by omega])
    · apply h.right_off (x/5) (by omega)
      unfold mirror
      rwa [show 5*(x/5)+2=x by omega]
    · apply h.odd (x/5+1) (by omega) _ (by omega)
      unfold event
      rwa [show 5*(x/5+1)-2=x by omega]
  rintro ⟨_,h⟩
  exact h.clear.failure

end IMark.Long.Rank.Phase14.Exit
