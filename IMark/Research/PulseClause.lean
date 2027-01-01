import IMark.Research.SmoothDropClause

/-!
# A local dichotomy on aligned samples

The origin of row 8*i+j is 2^i*3^j times the base. Row 36 is at
1296 times the base. Three tests use offsets -13,17,47 or -7,23,53.
The selected bit is the first game's loss at +17 or the second
game's win at -7. If selected, it must also occur on the other rows.
Otherwise each of the three bits must be shared across the rows.
-/

namespace IMark.Long.Pulse

open Rank.Transfer.Check
open AffineSample.Scheme (play)
open SmoothDrop (p coeff)
open ScaleChange (offset)

def slot (u j : Nat) := 180+30*j-offset u
def chosen (u : Nat) := slot u (2-u)
def eligible (r : Nat) := r < 56 ∧ r%8 ≤ 6 ∧ 6 ∣ coeff r

instance (r : Nat) : Decidable (eligible r) := by unfold eligible; infer_instance

def flag (u r : Nat) : Clause :=
  if u = 1 then pos (p r (chosen u)) else neg (p r (chosen u))

def opposite (u : Nat) : Clause :=
  if u = 1 then neg (p 36 (chosen u)) else pos (p 36 (chosen u))

def row (u r t j : Nat) : Clause :=
  if 90 ≤ t ∧ t ≤ 270 then
    let a := coeff r
    let x := p (r-8) ((t+180)/2)
    let y := p (r-1) ((t+360)/3)
    if j = 0 ∧ a = 2*coeff (r-8) ∧ a = 3*coeff (r-1) then
      play (p r t) (p r (t-u)) (p r (t-(5-u))) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-u))
    else if j = 2 then neg (p r t) ||| neg (p r (t-(5-u)))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*coeff (r-8) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*coeff (r-1) then neg (p r t) ||| neg y
    else if j = 5 then opposite u ||| neg (p 36 (180+3-u))
    else if j = 6 then flag u 36 ||| pos (p 36 180)
    else if eligible r then
      if j = 7 then opposite u ||| flag u r
      else if t = slot u 0 ∨ t = slot u 1 ∨ t = slot u 2 then
        if j = 8 then flag u 36 ||| neg (p r t) ||| pos (p 36 t)
        else flag u 36 ||| pos (p r t) ||| neg (p 36 t)
      else top
    else top
  else top

def inputs (u z : Nat) : Clause :=
  row u ((z-1)/6144) ((z-1)/16%384) ((z-1)%16)

end IMark.Long.Pulse
