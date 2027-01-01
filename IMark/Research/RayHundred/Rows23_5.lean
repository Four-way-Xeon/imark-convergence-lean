import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part23_5 : Block 2 50 10 := by
  exact packedHits% 2 50 [
    51007093246753996, 51021277304199841, 51042801935032496,
    51062211027048391, 51083596149485051, 51105736947409976,
    51127348611181030, 51141480545249041, 51167719061301304,
    51185731867786441]

end IMark.Long.Sparse.RayHundred
