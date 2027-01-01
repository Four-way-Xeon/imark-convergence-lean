import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part23_4 : Block 2 40 10 := by
  exact packedHits% 2 40 [
    50806017564882521, 50823874894931945, 50844528312808891,
    50862324196486519, 50888255055021199, 50902508988289504,
    50926232278730840, 50946220032352031, 50964912439837779,
    50987823988275641]

end IMark.Long.Sparse.RayHundred
