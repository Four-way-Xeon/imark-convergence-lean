import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_6 : Block 1 60 10 := by
  exact packedHits% 1 60 [
    51208010309567538, 51223118633519333, 51246344243268145,
    51268970127116152, 51286315755977437, 51307122006765877,
    51321751317864898, 51342574492618597, 51363199416165192,
    51381127416971770]

end IMark.Long.Sparse.RayHundred
