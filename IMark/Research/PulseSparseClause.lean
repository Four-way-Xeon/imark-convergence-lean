import IMark.Research.SmoothDropClause

/-!
# A three-reading implication on a five-by-five square

At each index m the tested bit is R(m) or the conjunction of
R(m+3-u) and the absence of R(2m). Its two clauses are checked
on smooth multiples of a common positive base. Row 11 denotes
the sample at nine times the base.
-/

namespace IMark.Long.Pulse.SparseTest

open Rank.Transfer.Check
open AffineSample.Scheme (play)
open ScaleChange (offset)
open SmoothDrop (index p)

def coeff (r : Nat) := 5*2^(r/8)*3^(r%8)
def slot (u j : Nat) := 180+30*j-offset u

def mark (u r j : Nat) : Clause :=
  if u = 1 then pos (p r (slot u j)) else neg (p r (slot u j))

def off (u r : Nat) : Clause :=
  if u = 1 then neg (p r (slot u 0)) else pos (p r (slot u 0))

def enabled (r : Nat) :=
  coeff r = 30*index r ∧ coeff (r+8) = 2*coeff r ∧ r/8-1 < 5 ∧ r%8-1 < 5

instance (r : Nat) : Decidable (enabled r) := by unfold enabled; infer_instance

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
    else if j = 5 ∧ enabled r then mark u r 0 ||| mark u r (3-u)
    else if j = 6 ∧ enabled r then mark u r 0 ||| off u (r+8)
    else off u 11
  else top

def inputs (u z : Nat) : Clause :=
  row u ((z-1)/3072) ((z-1)/8%384) ((z-1)%8)

end IMark.Long.Pulse.SparseTest
