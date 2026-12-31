import IMark.Research.SparseRay14
import IMark.Research.SparseFlipWords14
import IMark.Research.SparseValues

/-!
# A finite delay and a dictionary gap for subtractions 1 and 4

The exact waiting time concerns zero indicators at each specified start.
The bound for full numerical synchronization is a necessary condition.
-/

namespace IMark.Long.Sparse

open Rank

theorem ray_lower14 : ∀ c, PaperBound 1 4 c → 3694346 ≤ c := ray14.lower

/-- A numerical discrepancy persists beyond the last zero-bit error. -/
theorem ray_full_lower14 : ∀ c, PaperBound 1 4 c → 3694347 ≤ c :=
  ray14.full_lower (by decide +kernel)

theorem ray_adjacent14 (c : Nat) :
    (LocalBound 1 4 (rayStart14-1) c ↔ 7 ≤ c) ∧
    (LocalBound 1 4 rayStart14 c ↔ 3694346 ≤ c) :=
  ⟨ray14.before c,ray14.exact c⟩

/-- All 3,694,311 starts have the same absolute last discrepancy. -/
theorem ray_interval14 (k : Nat) (hk : k ≤ 3694310) :
    Exact 1 4 (rayStart14+k) (3694346-k) :=
  ray14.exact.shift (.inl ⟨rfl,rfl⟩) (by have := ray14.valid; omega)
    (by change k+36 ≤ _; omega)

theorem ray_target14 :
    value 1 4 (rayCenter14+3474992) = 0 ∧
    ∀ f, Follows 1 4 rayStart14 f →
      (f (rayCenter14+3474992) = 0 ↔ f (rayStart14+3) ≠ 0) := by
  rw [← ray_end_eq14]
  exact ⟨ray14.truth,ray14.inverse⟩

/-- The seven-state quotient merges one step before the full history. -/
theorem ray_hit14 (L : Nat) : Stars.Hit14 (rayStart14+4) L ↔ 3694345 ≤ L :=
  ray14.hit L

theorem ray_omission14 : ¬ Stars.Hit14 (rayStart14+4) 3694344 :=
  fun h => (by decide : ¬ 3694345 ≤ 3694344) ((ray_hit14 _).mp h)

/-- Consecutive dictionary starts, separated by 3,694,326 heaps. -/
theorem ray_entries14 :
    SevenPhase.word SevenPhase.input (rayStart14+3) 7 = (7,0b1001001) ∧
    SevenPhase.word SevenPhase.input (rayStart14+3694329) 20 = (20,0b10010000000001010100) ∧
    ∀ j, rayStart14+3 < j → j < rayStart14+3694329 → ¬ Entry14 j :=
  ⟨ray14.left_word,ray14.right_word,ray14.entries.2.2⟩

theorem ray_found14 (r : Nat) :
    found 1 4 (gates 1 4) rayStart14 36 r = true ↔ 3694310 ≤ r :=
  ray14.found (by decide) r

end IMark.Long.Sparse
