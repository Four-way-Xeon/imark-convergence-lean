import IMark.Research.GapExpansionStars
import IMark.Research.GapProjection
import IMark.Research.SparseRay14Results
import IMark.Research.SparseRayResults

/-!
# Projecting only the starts of reset windows

Rather than testing a bounded wait at every heap, one may test the
floors of a half and a third of each successful window start, provided
there are arbitrarily late successes. A failure of the uniform bound
in a pointwise convergent game is equivalent to unbounded waits on
just one of those two kinds of test points.

Known finite windows also impose numerical lower bounds on any
projection budgets under the uniform hypothesis.
-/

namespace IMark.Long.Rank

open IMark.Gaps

variable {u v K L c d r : Nat}

theorem bound_iff_projects (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ Pointwise u v ∧
      (∃ K, Projects (resetBit u v 0) 2 K) ∧ (∃ L, Projects (resetBit u v 0) 3 L) := by
  rw [bound_iff_reset g,bounded_iff_projections,pointwise_iff_late_bit g]

theorem bound_of_projects (g : Star u v) (p : Pointwise u v)
    (two : Projects (resetBit u v 0) 2 K) (three : Projects (resetBit u v 0) 3 L) :
    PaperBound u v (2*(width u+projectionBound K L)+transferDelay u) :=
  bound_of_reset g (bounded_of_projections ((pointwise_iff_late_bit g).mp p) two three)

theorem pointwise_unbounded_iff_far (g : Star u v) :
    (Pointwise u v ∧ ¬ ∃ c, PaperBound u v c) ↔
      Far (resetBit u v 0) 2 ∨ Far (resetBit u v 0) 3 := by
  rw [pointwise_iff_late_bit g,bound_iff_reset g,late_unbounded_iff_far]

theorem projection_lower14 (bound : PaperBound 1 4 c) (hd : 1 < d)
    (proj : Projects (resetBit 1 4 0) d K) : 3694310 ≤ d*K/(d-1) := by
  have g : Star 1 4 := .inl ⟨rfl,rfl⟩
  obtain ⟨r,h⟩ := (bound_iff_reset g).mp ⟨c,bound⟩
  apply (Sparse.ray_found14 _).mp
  apply (found_iff g).mpr
  exact (reset_bounded_iff g).mp (h.tighten hd proj) Sparse.rayStart14

theorem projection_lower23 (bound : PaperBound 2 3 c) (hd : 1 < d)
    (proj : Projects (resetBit 2 3 0) d K) : 3926073 ≤ d*K/(d-1) := by
  have g : Star 2 3 := .inr ⟨rfl,rfl⟩
  obtain ⟨r,h⟩ := (bound_iff_reset g).mp ⟨c,bound⟩
  apply (Sparse.triple_found23 _).mp
  apply (found_iff g).mpr
  exact (reset_bounded_iff g).mp (h.tighten hd proj) Sparse.tripleStart

theorem projection_budgets14 (bound : PaperBound 1 4 c) :
    (∀ K, Projects (resetBit 1 4 0) 2 K → 1847155 ≤ K) ∧
    (∀ L, Projects (resetBit 1 4 0) 3 L → 2462874 ≤ L) := by
  constructor
  · intro K h
    have := projection_lower14 bound (by decide) h
    omega
  · intro L h
    have := projection_lower14 bound (by decide) h
    omega

theorem projection_budgets23 (bound : PaperBound 2 3 c) :
    (∀ K, Projects (resetBit 2 3 0) 2 K → 1963037 ≤ K) ∧
    (∀ L, Projects (resetBit 2 3 0) 3 L → 2617382 ≤ L) := by
  constructor
  · intro K h
    have := projection_lower23 bound (by decide) h
    omega
  · intro L h
    have := projection_lower23 bound (by decide) h
    omega

end IMark.Long.Rank
