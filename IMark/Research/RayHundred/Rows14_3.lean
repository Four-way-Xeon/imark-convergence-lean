import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_3 : Block 1 30 10 := by
  exact packedHits% 1 30 [
    50607982025255952, 50625438081207568, 50641005378601977,
    50665156730005847, 50688166116268670, 50703942224179882,
    50724795194622595, 50741415270975277, 50762898235113487,
    50787967034377952]

end IMark.Long.Sparse.RayHundred
