import IMark.Research.Neighbours23Short
import IMark.Research.SparseRayResults

/-!
# A finite range of steps with mandatory left occurrences

The long certified example rules out the binary synchronization
time associated with a missing progression. We use the binary delay
directly to retain the full range of steps.
-/

namespace IMark.Long.Neighbours23.Reverse

open OffsetGrid (Unbounded)

variable {D c : Nat}

theorem outcome_lower (sync : Rank.Sync 2 3 c (Rank.block 2 3 0)) : 3926101 ≤ c := by
  apply (Sparse.triple_adjacent23 c).2.mp
  intro f g hf hg m hm
  have e := sync _ _ _ (Rank.zero_tracks hf.1) (Rank.zero_tracks hg.1) m hm
  simpa [Rank.bit] using e

/-- Even steps divisible by five are covered, with an explicit
alternative that would settle the uniform problem negatively. -/
theorem small_step (hd : 0 < D) (small : D ≤ 54529) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ ∃ r, 1 < D*r ∧ Z (D*r-1) := by
  by_cases seed : ∃ r, 1 < D*r ∧ Z (D*r-1)
  · exact .inr seed
  have large : 1 < D := by
    by_cases one : D = 1
    · subst D
      exact (seed ⟨2,by decide,by decide +kernel⟩).elim
    omega
  have empty : NoLeft D := fun n hn z => seed ⟨n,Nat.lt_of_lt_of_le large
    (Nat.le_mul_of_pos_right D hn),z⟩
  have high : Unbounded 2 3 := by
    apply Classical.byContradiction
    intro bounded
    have := outcome_lower (empty.sync hd bounded)
    omega
  exact .inl ⟨Classical.byContradiction fun no => seed (seed_of_unbounded no high),high⟩

/-- Positive lower density on each of these progressions is
unconditional. The denominator uses one positive witness. -/
theorem mandatory_density (hd : ¬ 5 ∣ D) (small : D ≤ 54529) :
    ∃ r, 1 < D*r ∧ Z (D*r-1) ∧ ∀ N,
      (N-r) / (15552 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨r,pos,z⟩ := (small_step (by omega) small).resolve_left (fun w => hd w.1)
  exact ⟨r,pos,z,left_coprime_density hd pos z⟩

end IMark.Long.Neighbours23.Reverse
