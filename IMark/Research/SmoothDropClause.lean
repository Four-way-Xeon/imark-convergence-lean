import IMark.Research.ScaleChangeClause

/-!
# A two-offset test for directed changes at smooth multiples

The variables encode actual heaps 2^i*3^j*x+t-180, with row 8*i+j
and 384 columns. Only equations with positive heaps and correctly
aligned division coordinates are used. The additional clauses assert
a losing source and deny a directed change on every indicated row.
-/

namespace IMark.Long.SmoothDrop

open Rank.Transfer.Check
open AffineSample.Scheme (play)
open ScaleChange (offset)

def cap (u : Nat) := if u = 1 then 3888 else 288
def anchor (u : Nat) := if u = 1 then 36 else 33
def coeff (r : Nat) := 2^(r/8)*3^(r%8)
def source (u : Nat) := coeff (anchor u)
def index (r : Nat) := 2^(r/8-1)*3^(r%8-1)
def p (r t : Nat) := 1+384*r+t
def step (u : Nat) := 5*(3-u)
def shift (u t : Nat) := if t = 180-offset u then 0 else step u

def nextRow (r d : Nat) := if d = 2 then r+8 else r+1
def nextCol (u t d : Nat) := 180-offset u+6*(d*shift u t)

def marked (u r t d : Nat) : Prop :=
  coeff r = 6*index r ∧ index r ≤ cap u ∧
  (t = 180-offset u ∨ t = 180-offset u+6*step u) ∧
  coeff (nextRow r d) = d*coeff r

instance (u r t d : Nat) : Decidable (marked u r t d) := by unfold marked; infer_instance

def edge (u r t d : Nat) : Clause :=
  if marked u r t d then
    let z := p r t
    let w := p (nextRow r d) (nextCol u t d)
    if u = 1 then neg z ||| pos w else pos z ||| neg w
  else top

def row (u r t j : Nat) : Clause :=
  if 6 ≤ t ∧ t < 384 ∧ 185 ≤ coeff r+t then
    let a := coeff r
    let x := p (r-8) ((t+180)/2)
    let y := p (r-1) ((t+360)/3)
    if j = 0 ∧ a = 2*coeff (r-8) ∧ a = 3*coeff (r-1) then
      play (p r t) (p r (t-u)) (p r (t-(5-u))) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-u))
    else if j = 2 then neg (p r t) ||| neg (p r (t-(5-u)))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*coeff (r-8) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*coeff (r-1) then neg (p r t) ||| neg y
    else if j = 5 then pos (p (anchor u) 180)
    else if j = 6 then edge u r t 2
    else edge u r t 3
  else top

def inputs (u z : Nat) : Clause :=
  row u ((z-1)/3072) ((z-1)/8%384) ((z-1)%8)

end IMark.Long.SmoothDrop
