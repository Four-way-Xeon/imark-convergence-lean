import IMark.Research.SparsePacked

/-!
# A reversed observation near a ternary power

The anchor is the floor of 3^79 divided by 64. Each input to the
certificate is proved from two shorter quotient windows or directly
from the initial segment of the true game.
-/

namespace IMark.Long.Sparse

def rayCenter14 : Nat := 3^79 / 64

def rayStart14 : Nat := rayCenter14 - 219353

theorem ray_start_eq14 : rayStart14 = 769837653199718350604600053158026988 := by
  decide +kernel

theorem ray_end_eq14 : rayStart14 + 3694345 = rayCenter14 + 3474992 := by
  decide +kernel

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000000 in
theorem ray14 : Flip14 rayStart14 3694346 := by
  rw [ray_start_eq14]
  exact packed_single% 769837653199718350604600053158026988 3694346

end IMark.Long.Sparse
