import IMark.Research.Transfer14Single60Count
import IMark.Research.Transfer14PairCount
import IMark.Research.SparseIntervals

/-!
# Which type of failure could arise from the twelve-step obstruction?

Arbitrarily long dry intervals in S23 would force pointwise convergence
and preclude uniform convergence. Thus this obstruction would produce
arbitrarily large finite jumps and descents, never a permanent split.
-/

namespace IMark.Long.Train.Twelve.PairTest

open Rank

/-- Even just one four-position test at arbitrarily late starts
would force pointwise convergence. No alignment of x is needed here. -/
theorem pointwise_of_rows (often : ∀ N, ∃ x, N ≤ x ∧ Rows x 1) : Pointwise 2 3 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨b,law⟩ := Phase23.failure_iff_rays.mp no
  obtain ⟨x,hi,rows⟩ := often (5*b)
  obtain ⟨a,c,d,e⟩ := rows 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at a c d e
  have block (y : Nat) (l : 5*b ≤ y) (z : value 2 3 y = 0) : ¬ 5 ∣ y := by
    intro div
    exact law.center (y/5) (by omega) (by rwa [Nat.mul_div_cancel' div])
  have := block _ (by omega) a
  have := block _ (by omega) c
  have := block _ (by omega) d
  have := block _ (by omega) e
  have rem : x%5 = 4 := by
    have all : x%5 = 0 ∨ x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
    rcases all with e|e|e|e|e <;> omega
  have h : Waves23.R (5*((6*x+11)/5)) := by
    unfold Waves23.R
    rwa [show 5*((6*x+11)/5)+1 = 6*x+12 by omega]
  have := ((law.right _ (by omega)).mp h).1
  omega

theorem pointwise_of_gaps (gaps : ∀ L, ∃ A, Dry A (A+L)) : Pointwise 2 3 := by
  apply Single60.of_five (.inr ⟨rfl,rfl⟩)
  intro N
  obtain ⟨A,d⟩ := gaps (N+4)
  exact ⟨A+N,by omega,fun i l u => d i (by omega) (by omega)⟩

theorem outcomes (h : Long) : Pointwise 2 3 ∧ ¬ ∃ c, PaperBound 2 3 c :=
  ⟨pointwise_of_gaps (long_iff.mp h),no_bound h⟩

theorem jumps (h : Long) : Sparse.LargeJumps 2 3 :=
  (Sparse.large_iff (.inr ⟨rfl,rfl⟩)).mpr (outcomes h)

theorem descents (h : Long) : Sparse.Descents 2 3 :=
  (Sparse.descents_iff (.inr ⟨rfl,rfl⟩)).mpr (outcomes h)

end IMark.Long.Train.Twelve.PairTest
