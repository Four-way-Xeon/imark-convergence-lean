import IMark.Research.AffineSampleClause

/-!
# A finite cover in the progression 30*n+17

For subtractions 1 and 4 the sought sample is winning. For
subtractions 2 and 3 it is losing. The cover has no assumption
on convergence. Row 7*i+j has coefficient a = 5*2^i*3^j, and
its column t represents a*n + base + t. Row origins keep the
necessary offsets in 512 columns. Any parent used in a clause
has to fit inside its row and pass the coefficient test.
-/

namespace IMark.Long.Baseline17

open Rank.Transfer.Check
open AffineSample.Scheme (play)

def scales (u : Nat) : List Nat :=
  if u = 1 then [1,2,3,4,6,8,9,12,18,24,27,36,54,72]
  else [2,3,4,6,8,12,16,18,24,27,32,36,48,54,72,81,96,108,144,
    162,216,243,288,324,432,486,648,864,972,1296,1944,2592,3888,7776]

def cap (u : Nat) := if u = 1 then 72 else 7776
def extra (u : Nat) := if u = 1 then 2 else 5

def delta (u a : Nat) := min (if u = 1 then 2 else 25) ((a+1)/2)

def coeff (r : Nat) := 5*2^(r/7)*3^(r%7)

def origin (a : Nat) : Nat :=
  if a ≤ 20 then 12
  else if a = 29160 then 300
  else if a = 38880 then 384
  else if a = 58320 then 600
  else if a = 77760 then 288
  else if 116640 ≤ a then 768
  else 216

def base (r : Nat) := 8*coeff r - origin (coeff r)
def p (r t : Nat) := 1+512*r+t
def parent (r d : Nat) := if d = 2 then r-7 else r-1
def column (r t d : Nat) := (base r+t)/d - base (parent r d)

def gate (r t d : Nat) : Prop :=
  coeff r = d*coeff (parent r d) ∧ d ∣ base r+t ∧
    base (parent r d) ≤ (base r+t)/d ∧ column r t d < 512

def marked (u r t : Nat) : Prop :=
  let a := coeff r/30
  let b := (base r+t)/30
  coeff r%30 = 0 ∧ a ∈ scales u ∧ (base r+t)%30 = 17 ∧
    (b+delta u a)/a = 8 ∧ b ≤ 8*a+extra u

instance (r t d : Nat) : Decidable (gate r t d) := by unfold gate; infer_instance
instance (u r t : Nat) : Decidable (marked u r t) := by unfold marked; infer_instance

def row (u r t j : Nat) : Clause :=
  if t < 512 ∧ 5 ≤ base r+t then
    let x := p (parent r 2) (column r t 2)
    let y := p (parent r 3) (column r t 3)
    let v := 5-u
    if j = 0 ∧ v ≤ t ∧ 6 ∣ coeff r ∧
        (2 ∣ base r+t → gate r t 2) ∧ (3 ∣ base r+t → gate r t 3) then
      play (p r t) (p r (t-u)) (p r (t-v)) x y (base r+t)
    else if j = 1 ∧ u ≤ t then neg (p r t) ||| neg (p r (t-u))
    else if j = 2 ∧ v ≤ t then neg (p r t) ||| neg (p r (t-v))
    else if j = 3 ∧ gate r t 2 then neg (p r t) ||| neg x
    else if j = 4 ∧ gate r t 3 then neg (p r t) ||| neg y
    else if j = 5 ∧ marked u r t then
      if u = 1 then pos (p r t) else neg (p r t)
    else top
  else top

def inputs (u z : Nat) : Clause :=
  row u ((z-1)/4096) ((z-1)/8%512) ((z-1)%8)

end IMark.Long.Baseline17
