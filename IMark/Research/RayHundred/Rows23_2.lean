import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part23_2 : Block 2 20 10 := by
  exact packedHits% 2 20 [
    50402473874699546, 50425420632227941, 50447755322565039,
    50461273752150826, 50487336980516941, 50507086531199274,
    50521145360170601, 50541833542292549, 50561924255902845,
    50586873894348021]

end IMark.Long.Sparse.RayHundred
