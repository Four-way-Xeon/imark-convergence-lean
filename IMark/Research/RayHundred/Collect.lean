import IMark.Research.RayHundred.Check
import IMark.Research.OutcomeTransport

/-!
# Collecting the certified observations on a short interval

The left endpoints of the slots are two strides apart, and each slot
occupies only its first stride. This gives a uniform lower bound on
the distance between every pair of selected heaps.
-/

namespace IMark.Long.Sparse.RayHundred

theorem collect {u : Nat} (h : Block u 0 100) :
    ∃ a : Nat, 50000000000000000 ≤ a ∧ ∃ f : Nat → Nat,
      (∀ i, i < 100 → a ≤ f i ∧ 100*f i ≤ 104*a ∧ OutcomeLoss.extra u (5-u) (f i)) ∧
      (∀ i j, i < j → j < 100 → f i+10000000000000 ≤ f j) := by
  have all (i : Nat) : ∃ x, i < 100 → Slot u i x := by
    by_cases hi : i < 100
    · obtain ⟨x,p⟩ := h i (by omega) (by omega)
      exact ⟨x,fun _ => p⟩
    exact ⟨0,fun e => False.elim (hi e)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp all
  refine ⟨50000000000000000,Nat.le_refl _,f,?_,?_⟩
  · intro i hi
    obtain ⟨lo,up,a,b,c⟩ := hf i hi
    exact ⟨by omega,by omega,fun he => he.elim a b,c⟩
  intro i j lt hj
  have left := (hf i (by omega)).2.1
  have right := (hf j hj).1
  omega

end IMark.Long.Sparse.RayHundred
