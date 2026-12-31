import IMark.Research.SparseRay23
import IMark.Research.SparseFactsSearch

/-! Additional division options at the terminal heaps. -/

namespace IMark.Long.Sparse

set_option Elab.async false in
set_option maxHeartbeats 200000000 in
theorem triple_digits23 : Facts.Around23 (tripleStart+3926100) := by
  rw [triple_start_eq]
  exact around23% 10867669440199304520863228663998731185330019320267970883534507039

set_option Elab.async false in
set_option maxHeartbeats 200000000 in
theorem ray_digits23 : Facts.Mixed23 (rayStart+3149505) := by
  rw [ray_start_eq]
  exact mixed23% 3622556480066434840287742887999577061776673106755990294511905671

end IMark.Long.Sparse
