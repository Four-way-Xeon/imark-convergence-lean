import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part23_3 : Block 2 30 10 := by
  exact packedHits% 2 30 [
    50604677236933720, 50628445611521731, 50645529510004384,
    50665847206920346, 50683809749696599, 50708104361893561,
    50724409889838659, 50743565977945459, 50761271433314449,
    50787927432530876]

end IMark.Long.Sparse.RayHundred
