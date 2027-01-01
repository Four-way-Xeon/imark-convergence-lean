import IMark.Research.ScaleChangeClause

/-!
# A fixed aligned anchor for losing heaps at residue seventeen

A loss at heap 2160*n forces a loss in the list below. The pair
(a,j) denotes heap 30*(a*n+j)-13. We reuse the coordinates of the
dilation test so that the two reductions can be composed.
-/

namespace IMark.Long.Mirror17Anchor

open Rank.Transfer.Check
open AffineSample.Scheme (play)
open ScaleChange (coeff p)

def tests : List (Nat × Nat) :=
  [(9,0),(18,0),(24,0),(24,1),(36,0),(48,0),(72,0),(72,1),
   (96,0),(96,1),(144,0),(144,2),(216,0),(288,0),(288,2),(432,2),(864,1)]

def marked (r t : Nat) : Prop :=
  let a := coeff r / 30
  let j := (t-107)/30
  coeff r = 30*a ∧ (a,j) ∈ tests ∧ t = 107+30*j

instance (r t : Nat) : Decidable (marked r t) := by unfold marked; infer_instance

def row (r t j : Nat) : Clause :=
  if 6 ≤ t ∧ t < 256 ∧ 125 ≤ coeff r+t then
    let a := coeff r
    let x := p (r-7) ((t+120)/2)
    let y := p (r-1) ((t+240)/3)
    if j = 0 ∧ a = 2*coeff (r-7) ∧ a = 3*coeff (r-1) then
      play (p r t) (p r (t-1)) (p r (t-4)) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-1))
    else if j = 2 then neg (p r t) ||| neg (p r (t-4))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*coeff (r-7) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*coeff (r-1) then neg (p r t) ||| neg y
    else if j = 5 ∧ marked r t then
      neg (p r t)
    else pos (p 31 120)
  else top

def inputs (z : Nat) : Clause :=
  row ((z-1)/4096) ((z-1)/16%256) ((z-1)%16)

end IMark.Long.Mirror17Anchor
