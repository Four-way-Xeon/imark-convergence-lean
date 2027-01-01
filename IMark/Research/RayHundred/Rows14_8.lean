import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_8 : Block 1 80 10 := by
  exact packedHits% 1 80 [
    51605363526226858, 51621377768679377, 51642749493436060,
    51662984869434103, 51683530810085713, 51705929577860150,
    51721437302352412, 51743492377129298, 51761952607601077,
    51784884746335082]

end IMark.Long.Sparse.RayHundred
