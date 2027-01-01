import IMark.Research.RayHundred.Collect
import IMark.Research.RayHundred.Rows14_0
import IMark.Research.RayHundred.Rows14_1
import IMark.Research.RayHundred.Rows14_2
import IMark.Research.RayHundred.Rows14_3
import IMark.Research.RayHundred.Rows14_4
import IMark.Research.RayHundred.Rows14_5
import IMark.Research.RayHundred.Rows14_6
import IMark.Research.RayHundred.Rows14_7
import IMark.Research.RayHundred.Rows14_8
import IMark.Research.RayHundred.Rows14_9

namespace IMark.Long.OutcomeLoss

open Sparse.RayHundred

/-- A hundred separated true zeros outside the ordinary residue classes. -/
theorem hundred14 :
    ∃ a : Nat, 50000000000000000 ≤ a ∧ ∃ f : Nat → Nat,
      (∀ i, i < 100 → a ≤ f i ∧ 100*f i ≤ 104*a ∧ extra 1 4 (f i)) ∧
      (∀ i j, i < j → j < 100 → f i+10000000000000 ≤ f j) :=
  Sparse.RayHundred.collect (u := 1) (join (i := 0) (a := 50) (b := 50)
      (join (i := 0) (a := 20) (b := 30)
      (join (i := 0) (a := 10) (b := 10)
      part14_0
      part14_1)
      (join (i := 20) (a := 10) (b := 20)
      part14_2
      (join (i := 30) (a := 10) (b := 10)
      part14_3
      part14_4)))
      (join (i := 50) (a := 20) (b := 30)
      (join (i := 50) (a := 10) (b := 10)
      part14_5
      part14_6)
      (join (i := 70) (a := 10) (b := 20)
      part14_7
      (join (i := 80) (a := 10) (b := 10)
      part14_8
      part14_9))))

end IMark.Long.OutcomeLoss
