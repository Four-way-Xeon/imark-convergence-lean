import IMark.Research.SparseGenerate
import IMark.Research.SparseJump

/-!
# A last seed bit read back more than one million positions later

These are exact zero-synchronization times at two specific starting
heaps and necessary lower bounds for uniform full-value convergence.
They make no assumption about the existence of such a uniform bound.
-/

namespace IMark.Long.Sparse

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-- At heap 492988956761360 the zero indicator still equals that of
the last seed at 492988955489613. It is independent of every other seed. -/
theorem jump14 : Jump 1 4 492988955489610 1271751 20 := by
  apply certifyJump (profile% 1 4 from 492988955489610 length 1271751 split 20)
    (by decide) (by decide) (by decide) (by decide)
  decide +kernel

/-- At heap 3838520983 the zero indicator still equals that of
the last seed at 3837374546. It is independent of every other seed. -/
theorem jump23 : Jump 2 3 3837374544 1146440 2 := by
  apply certifyJump (profile% 2 3 from 3837374544 length 1146440 split 2)
    (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem profile14 : Profile 1 4 492988955489610 1271751 := jump14.profile

theorem profile23 : Profile 2 3 3837374544 1146440 := jump23.profile

/-- The best zero-test synchronization time changes from 21 to
1,271,751 when the starting heap is increased by one. -/
theorem adjacent14 (c : Nat) :
    (LocalBound 1 4 492988955489609 c ↔ 21 ≤ c) ∧
    (LocalBound 1 4 492988955489610 c ↔ 1271751 ≤ c) :=
  ⟨jump14.before, profile14.exact⟩

/-- The corresponding jump for the second starred game. -/
theorem adjacent23 (c : Nat) :
    (LocalBound 2 3 3837374543 c ↔ 3 ≤ c) ∧
    (LocalBound 2 3 3837374544 c ↔ 1146440 ≤ c) :=
  ⟨jump23.before, profile23.exact⟩

theorem lower14 : ∀ c, PaperBound 1 4 c → 1271751 ≤ c := profile14.lower

theorem lower23 : ∀ c, PaperBound 2 3 c → 1146440 ≤ c := profile23.lower

end IMark.Long.Sparse
