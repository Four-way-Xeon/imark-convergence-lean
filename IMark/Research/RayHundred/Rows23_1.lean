import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part23_1 : Block 2 10 10 := by
  exact packedHits% 2 10 [
    50205975177145414, 50223029211689531, 50241062558154840,
    50261591764053391, 50288664287867850, 50302724481993441,
    50324229135910096, 50342323696380209, 50368224902541041,
    50383547616808496]

end IMark.Long.Sparse.RayHundred
