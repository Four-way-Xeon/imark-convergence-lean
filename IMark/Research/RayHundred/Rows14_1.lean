import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_1 : Block 1 10 10 := by
  exact packedHits% 1 10 [
    50202550686075938, 50228236980360727, 50241093173431237,
    50262535104855510, 50287446089271532, 50307876529740300,
    50324403540223212, 50343125323903407, 50361451825474853,
    50383547616808483]

end IMark.Long.Sparse.RayHundred
