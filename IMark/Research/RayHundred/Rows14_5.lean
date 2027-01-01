import IMark.Research.RayHundred.Check

namespace IMark.Long.Sparse.RayHundred

set_option Elab.async false in
set_option maxHeartbeats 450000000 in
theorem part14_5 : Block 1 50 10 := by
  exact packedHits% 1 50 [
    51007986049545145, 51028030482107388, 51044593730319978,
    51063784982208655, 51087810110562278, 51102752320688908,
    51128776261163958, 51145732037953227, 51161519746594587,
    51185324784800977]

end IMark.Long.Sparse.RayHundred
