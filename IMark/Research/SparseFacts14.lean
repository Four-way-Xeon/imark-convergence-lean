import IMark.Research.SparseRay14
import IMark.Research.SparseFactsSearch

/-! Additional division options at the terminal heaps. -/

namespace IMark.Long.Sparse

set_option Elab.async false in
set_option maxHeartbeats 200000000 in
theorem ray_digits14 : Facts.Around14 (rayStart14+3694345) := by
  rw [ray_start_eq14]
  exact around14% 769837653199718350604600053161721333

end IMark.Long.Sparse
