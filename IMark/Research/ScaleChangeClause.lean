import IMark.Research.AffineSampleClause

/-!
# Multiplication by two and three on a pair of sample sequences

Number the samples from one. Their heaps are 30*n-13 and 30*n-7
respectively. The coefficient of row r is 5*2^i*3^j for r = 7*i+j.
Column t stands for the offset t-120. Rows 38, 39 and 45 give the
three coefficients 4320, 12960 and 8640 in the conclusion.
-/

namespace IMark.Long.ScaleChange

open Rank.Transfer.Check
open AffineSample.Scheme (play)

def powers (u : Nat) : List Nat :=
  if u = 1 then [3,4,6,8,9,12,16,18,24,27,36,48,54,108]
  else [6,8,9,12,16,18,24,32,36,48,72,96,144]

def offset (u : Nat) := 19-6*u

def coeff (r : Nat) := 5*2^(r/7)*3^(r%7)
def p (r t : Nat) := 1+256*r+t

def marked (u r t : Nat) : Prop :=
  let a := coeff r / 30
  coeff r = 30*a ∧ a ∈ powers u ∧ t = 120-offset u

instance (u r t : Nat) : Decidable (marked u r t) := by unfold marked; infer_instance

def goal (u : Nat) : Clause :=
  if u = 1 then neg (p 38 137) ||| pos (p 39 197)
  else pos (p 38 143) ||| neg (p 45 173)

def row (u r t j : Nat) : Clause :=
  if 6 ≤ t ∧ t < 256 ∧ 125 ≤ coeff r+t then
    let a := coeff r
    let x := p (r-7) ((t+120)/2)
    let y := p (r-1) ((t+240)/3)
    if j = 0 ∧ a = 2*coeff (r-7) ∧ a = 3*coeff (r-1) then
      play (p r t) (p r (t-u)) (p r (t-(5-u))) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-u))
    else if j = 2 then neg (p r t) ||| neg (p r (t-(5-u)))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*coeff (r-7) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*coeff (r-1) then neg (p r t) ||| neg y
    else if j = 5 ∧ marked u r t then
      if u = 1 then pos (p r t) else neg (p r t)
    else goal u
  else top

def inputs (u z : Nat) : Clause :=
  row u ((z-1)/4096) ((z-1)/16%256) ((z-1)%16)

end IMark.Long.ScaleChange
