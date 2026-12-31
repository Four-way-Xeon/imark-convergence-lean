import IMark.Research.Transfer14Check

/-!
# A common affine grid for tests on a single progression

Column t of row r represents the heap a*n+t-36. In row r the coefficient
is a = 5 * 2^i * 3^j where r = i*stride+j. Division by two or three
can be read in a lower row whenever both the coefficient and t are
divisible. The equality test on coefficients protects row boundaries.

The first clause asserts that some 5*(group*n+k) with 0 ≤ k < group
is losing. The sample clauses assert that all the designated heaps of
one particular residue modulo thirty are also losing. The two starred
games use the same encoding with different subtraction parameters.
-/

namespace IMark.Long.AffineSample

open Rank.Transfer.Check

structure Scheme where
  u : Nat
  residue : Nat
  stride : Nat
  rows : Nat
  group : Nat
  target : Nat
  scales : List Nat

namespace Scheme

def coeff (s : Scheme) (r : Nat) := 5 * 2^(r/s.stride) * 3^(r%s.stride)

def Good (s : Scheme) : Prop :=
  (s.u = 1 ∨ s.u = 2) ∧ 0 < s.residue ∧
    s.coeff s.target = 5*s.group ∧ s.group ≤ 360

def p (r t : Nat) := 1+2048*r+t

def start (s : Scheme) : Nat → Clause
  | 0 => 0
  | k+1 => pos (p s.target (36+5*k)) ||| s.start k

def play (z a b x y t : Nat) : Clause :=
  pos z ||| pos a ||| pos b ||| (if 2 ∣ t then pos x else 0) |||
    (if 3 ∣ t then pos y else 0)

def row (s : Scheme) (r t j : Nat) : Clause :=
  if s.rows ≤ r then s.start s.group
  else if 6 ≤ t ∧ t < 2048 then
    let a := s.coeff r
    let x := p (r-s.stride) ((t+36)/2)
    let y := p (r-1) ((t+72)/3)
    if j = 0 ∧ a = 2*s.coeff (r-s.stride) ∧ a = 3*s.coeff (r-1) then
      play (p r t) (p r (t-s.u)) (p r (t-(5-s.u))) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-s.u))
    else if j = 2 then neg (p r t) ||| neg (p r (t-(5-s.u)))
    else if j = 3 ∧ 2 ∣ t ∧ a = 2*s.coeff (r-s.stride) then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ a = 3*s.coeff (r-1) then neg (p r t) ||| neg y
    else if j = 5 ∧ a/30 ∈ s.scales ∧ a%30 = 0 ∧ t ≤ a+66 ∧ (t+24)%30 = s.residue then
      pos (p r t)
    else top
  else top

def inputs (s : Scheme) (u : Nat) : Clause :=
  s.row ((u-1)/16384) ((u-1)/8%2048) ((u-1)%8)

end Scheme
end IMark.Long.AffineSample
