import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_4 : Block 1 40 10 := by
  exact packedHits% 1 40 [
    50807198217703267, 50828205606650407, 50847563504916643,
    50866107702000613, 50884889384547143, 50902635057336652,
    50927526284537672, 50942881095914947, 50962519727726177,
    50981828925075817]

end IMark.Long.Sparse.RayHundred
