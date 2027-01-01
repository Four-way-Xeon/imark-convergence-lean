import IMark.Research.AffineSampleClause

/-!
# A test for losing heaps at 30*n+17 in the first starred game

Rows r = 4*i+j use coefficient 5*2^i*3^j. Column t represents
the heap coefficient*n+t-96. The table of row starts keeps the
variables compact. Its separation is checked in the game model.

Row 10 has coefficient 180. The 36 auxiliary variables on row 24
mark possible ends of runs of losing multiples of five. At least
one of these variables is required to be true.
-/

namespace IMark.Long.Mirror17

open Rank.Transfer.Check
open AffineSample.Scheme (play)

def coeff (r : Nat) := 5*2^(r/4)*3^(r%4)
def offset (r : Nat) :=
  (0x433831982b38289827381e081a7818c817b812c010980f600e780b9c0a28092c0858068a0570049203c80281019400c50000 >>> (16*r)) &&& 0xffff

def p (r t : Nat) := 1+offset r+t

def multipliers : List Nat := [3,4,6,8,12,18,24,36,72,144]

def last : Nat → Clause
  | 0 => 0
  | k+1 => pos (p 24 k) ||| last k

def tag (t j : Nat) : Clause :=
  if t < 36 then
    if j = 0 then neg (p 24 t) ||| pos (p 10 (96+5*t))
    else neg (p 24 t) ||| neg (p 10 (101+5*t))
  else top

def row (r t j : Nat) : Clause :=
  if 24 < r then last 36
  else if r = 24 then tag t j
  else if 6 ≤ t ∧ t ≤ coeff r+186 then
    let x := p (r-4) ((t+96)/2)
    let y := p (r-1) ((t+192)/3)
    if j = 0 ∧ 4 ≤ r ∧ 0 < r%4 then
      play (p r t) (p r (t-1)) (p r (t-4)) x y t
    else if j = 1 then neg (p r t) ||| neg (p r (t-1))
    else if j = 2 then neg (p r t) ||| neg (p r (t-4))
    else if j = 3 ∧ 2 ∣ t ∧ 4 ≤ r then neg (p r t) ||| neg x
    else if j = 4 ∧ 3 ∣ t ∧ 0 < r%4 then neg (p r t) ||| neg y
    else if j = 5 ∧ coeff r/30 ∈ multipliers ∧ coeff r%30 = 0 ∧ t%30 = 23 then
      neg (p r t)
    else top
  else top

def input (u : Nat) : Clause := row ((u-1)/65536) ((u-1)/8%8192) ((u-1)%8)

end IMark.Long.Mirror17
