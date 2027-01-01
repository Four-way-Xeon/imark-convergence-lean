import IMark.Research.RayHundred.Collect
import IMark.Research.RayHundred.Rows23_0
import IMark.Research.RayHundred.Rows23_1
import IMark.Research.RayHundred.Rows23_2
import IMark.Research.RayHundred.Rows23_3
import IMark.Research.RayHundred.Rows23_4
import IMark.Research.RayHundred.Rows23_5
import IMark.Research.RayHundred.Rows23_6
import IMark.Research.RayHundred.Rows23_7
import IMark.Research.RayHundred.Rows23_8
import IMark.Research.RayHundred.Rows23_9

namespace IMark.Long.OutcomeLoss

open Sparse.RayHundred

/-- A hundred separated true zeros outside the ordinary residue classes. -/
theorem hundred23 :
    ∃ a : Nat, 50000000000000000 ≤ a ∧ ∃ f : Nat → Nat,
      (∀ i, i < 100 → a ≤ f i ∧ 100*f i ≤ 104*a ∧ extra 2 3 (f i)) ∧
      (∀ i j, i < j → j < 100 → f i+10000000000000 ≤ f j) :=
  Sparse.RayHundred.collect (u := 2) (join (i := 0) (a := 50) (b := 50)
      (join (i := 0) (a := 20) (b := 30)
      (join (i := 0) (a := 10) (b := 10)
      part23_0
      part23_1)
      (join (i := 20) (a := 10) (b := 20)
      part23_2
      (join (i := 30) (a := 10) (b := 10)
      part23_3
      part23_4)))
      (join (i := 50) (a := 20) (b := 30)
      (join (i := 50) (a := 10) (b := 10)
      part23_5
      part23_6)
      (join (i := 70) (a := 10) (b := 20)
      part23_7
      (join (i := 80) (a := 10) (b := 10)
      part23_8
      part23_9))))

end IMark.Long.OutcomeLoss
