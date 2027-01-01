import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_2 : Block 1 20 10 := by
  exact packedHits% 1 20 [
    50402304345213943, 50428312671069583, 50444303979258198,
    50468449939572583, 50483918644577707, 50505042050423167,
    50522578260760197, 50548958782989053, 50561165778074718,
    50582645707435323]

end IMark.Long.Sparse.RayHundred
