import IMark.Research.RayFifthPairs
import IMark.Research.RayFifthNegative

/-!
# Complete classification by one divisor for both pairs of sum five

The absence of a uniform bound for a single divisor was already
established in ResidueFamilySingle. We now distinguish genuine
pointwise convergence with exact, linearly growing delays from
permanent disagreement.
-/

namespace IMark.Driven.Fifth

open IMark.Residue

variable {u v z : Nat} {D : List Nat}

theorem negative (hu : 0 < u) (hv : u < v) (ok : ∀ e ∈ D, 1 < e)
    (pair : Five u v) (nonempty : D ≠ [])
    (residues : (∀ e ∈ D, e%5=0 ∨ e%5=2) ∨ (∀ e ∈ D, e%5=3) ∨ (∀ e ∈ D, e%5=4)) :
    ¬(Rules.pair hu hv D ok).Pointwise := by
  have s := symmetric hu hv ok pair
  rcases residues with h|h|h
  · exact permanent s (open02 hu hv ok pair nonempty h) (by unfold Five at pair;omega)
  · exact permanent s (open3 hu hv ok pair nonempty h) (by decide)
  exact permanent s (open4 hu hv ok pair nonempty h) (by decide)

def Classification (R : Rules) (z : Nat) :=
  (R.Pointwise ↔ z%5=1) ∧ (¬∃ c, R.PaperBound c) ∧
    ((∃ A, ∀ a, A ≤ a → R.Persistent a) ↔ z%5 ≠ 1)

private theorem dichotomy (R : Rules) (yes : z%5=1 → R.Pointwise ∧ ¬∃ c, R.PaperBound c)
    (no : z%5 ≠ 1 → ¬R.Pointwise) : Classification R z := by
  have point : R.Pointwise ↔ z%5=1 :=
    ⟨fun h => Classical.byContradiction (fun e => no e h),fun e => (yes e).1⟩
  refine ⟨point,?_,R.failure_iff_persistent.symm.trans (not_congr point)⟩
  rintro ⟨c,h⟩
  have pt : R.Pointwise := fun a _ _ hf hg => ⟨a+c,fun _ => R.tail h hf hg⟩
  exact (yes (point.mp pt)).2 ⟨c,h⟩

private theorem singleton (other : z%5 ≠ 1) :
    (∀ e ∈ [z], e%5=0 ∨ e%5=2) ∨ (∀ e ∈ [z], e%5=3) ∨ (∀ e ∈ [z], e%5=4) := by
  simp;omega

theorem classify14 (z : Nat) (hz : 1 < z) : Classification (row14 z hz) z := by
  apply dichotomy
  · intro h
    obtain ⟨_,pt,no,_⟩ := one_four z hz h
    exact ⟨pt,no⟩
  intro h
  exact negative (u := 1) (v := 4) (by decide) (by decide) (by simp [hz])
    (.inl ⟨rfl,rfl⟩) (by simp) (singleton h)

theorem classify23 (z : Nat) (hz : 1 < z) : Classification (row23 z hz) z := by
  apply dichotomy
  · intro h
    obtain ⟨_,pt,no,_⟩ := two_three z hz h
    exact ⟨pt,no⟩
  intro h
  exact negative (u := 2) (v := 3) (by decide) (by decide) (by simp [hz])
    (.inr ⟨rfl,rfl⟩) (by simp) (singleton h)

end IMark.Driven.Fifth
