import IMark.Research.SparseRay23
import IMark.Research.SparseFlipWords
import IMark.Research.SparseValues

/-!
# Exact delays near T and 3T for subtractions 2 and 3

Here T = 5 · 2^63 · 3^92. The results concern two finite windows.
The lower bounds on a paper convergence time are implications and
make no assumption about the existence of such a time.
-/

namespace IMark.Long.Sparse

open Rank

/-- A uniform bound on full numerical play must cover the first example. -/
theorem ray_lower23 : ∀ c, PaperBound 2 3 c → 3149506 ≤ c := ray23.lower

/-- The larger example gives a stronger necessary bound. -/
theorem triple_lower23 : ∀ c, PaperBound 2 3 c → 3926101 ≤ c := triple23.lower

/-- The numerical values at the second subsequent heap still differ. -/
theorem triple_full_lower23 : ∀ c, PaperBound 2 3 c → 3926103 ≤ c :=
  triple23.full_lower (by decide +kernel)

/-- The all-zero guess and true play give a concrete numerical witness.
Here the offset is measured from three times the mixed power. -/
theorem triple_numerical23 :
    guess 2 3 tripleStart 0 (3*rayCenter+1625119) = 1 ∧
    value 2 3 (3*rayCenter+1625121) = 1 ∧
    guess 2 3 tripleStart 0 (3*rayCenter+1625121) ≠ 1 := by
  have hz := (guess_zero_legal triple23.game tripleStart).1
  have ht := real_follows (by decide : 0 < 2) (by decide : 2 < 3) tripleStart
  have hs : guess 2 3 tripleStart 0 (tripleStart+2) = 0 := by
    rw [guess,ite_eq_right (by omega)]
  have he : value 2 3 (tripleStart+2) ≠ 0 := (triple23.inverse _ ht).mp triple23.truth
  exact triple23.numerical triple_end_eq.symm (by decide +kernel) hz ht hs he

theorem ray_adjacent23 (c : Nat) :
    (LocalBound 2 3 (rayStart-1) c ↔ 11 ≤ c) ∧
    (LocalBound 2 3 rayStart c ↔ 3149506 ≤ c) :=
  ⟨ray23.before c,ray23.exact c⟩

theorem triple_adjacent23 (c : Nat) :
    (LocalBound 2 3 (tripleStart-1) c ↔ 11 ≤ c) ∧
    (LocalBound 2 3 tripleStart c ↔ 3926101 ≤ c) :=
  ⟨triple23.before c,triple23.exact c⟩

/-- All 3,149,479 starts share the same absolute last discrepancy. -/
theorem ray_interval23 (k : Nat) (hk : k ≤ 3149478) :
    Exact 2 3 (rayStart+k) (3149506-k) :=
  ray23.exact.shift (.inr ⟨rfl,rfl⟩) (by have := ray23.valid; omega)
    (by change k+28 ≤ _; omega)

/-- All 3,926,074 starts share the same absolute last discrepancy. -/
theorem triple_interval23 (k : Nat) (hk : k ≤ 3926073) :
    Exact 2 3 (tripleStart+k) (3926101-k) :=
  triple23.exact.shift (.inr ⟨rfl,rfl⟩) (by have := triple23.valid; omega)
    (by change k+28 ≤ _; omega)

/-- The outcome at the target is controlled solely by the final seed.
The true play has a zero there in both examples. -/
theorem ray_target23 :
    value 2 3 (rayCenter+945031) = 0 ∧
    ∀ f, Follows 2 3 rayStart f → (f (rayCenter+945031) = 0 ↔ f (rayStart+2) ≠ 0) := by
  rw [← ray_end_eq]
  exact ⟨ray23.truth,ray23.inverse⟩

theorem triple_target23 :
    value 2 3 (3*rayCenter+1625119) = 0 ∧
    ∀ f, Follows 2 3 tripleStart f →
      (f (3*rayCenter+1625119) = 0 ↔ f (tripleStart+2) ≠ 0) := by
  rw [← triple_end_eq]
  exact ⟨triple23.truth,triple23.inverse⟩

/-- Exact lengths for the first complete occurrence of any of the
thirteen dictionary words after the three initial guesses. -/
theorem ray_hit23 (L : Nat) : Stars.Hit23 (rayStart+3) L ↔ 3149506 ≤ L :=
  ray23.hit L

theorem triple_hit23 (L : Nat) : Stars.Hit23 (tripleStart+3) L ↔ 3926101 ≤ L :=
  triple23.hit L

theorem ray_omission23 : ¬ Stars.Hit23 (rayStart+3) 3149505 :=
  fun h => (by decide : ¬ 3149506 ≤ 3149505) ((ray_hit23 _).mp h)

theorem triple_omission23 : ¬ Stars.Hit23 (tripleStart+3) 3926100 :=
  fun h => (by decide : ¬ 3926101 ≤ 3926100) ((triple_hit23 _).mp h)

/-- Consecutive dictionary starts, separated by 3,149,504 heaps. -/
theorem ray_entries23 :
    Triples.Words.Spells (rayStart+2) (10,0b1000001001) ∧
    Triples.Words.Spells (rayStart+3149506) (3,0b111) ∧
    ∀ j, rayStart+2 < j → j < rayStart+3149506 → ¬ Entry23 j :=
  ⟨ray23.left_word.2,ray23.right_word.2,ray23.entries.2.2⟩

/-- Consecutive dictionary starts, separated by 3,926,099 heaps. -/
theorem triple_entries23 :
    Triples.Words.Spells (tripleStart+2) (10,0b1100000001) ∧
    Triples.Words.Spells (tripleStart+3926101) (3,0b111) ∧
    ∀ j, tripleStart+2 < j → j < tripleStart+3926101 → ¬ Entry23 j :=
  ⟨triple23.left_word.2,triple23.right_word.2,triple23.entries.2.2⟩

theorem ray_found23 (r : Nat) :
    found 2 3 (gates 2 3) rayStart 28 r = true ↔ 3149478 ≤ r :=
  ray23.found r

theorem triple_found23 (r : Nat) :
    found 2 3 (gates 2 3) tripleStart 28 r = true ↔ 3926073 ≤ r :=
  triple23.found r

end IMark.Long.Sparse
