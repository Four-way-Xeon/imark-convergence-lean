import IMark.Research.Transfer14Check

/-!
# Finite premises for a local three-value test

At place x a b = 2^a 3^b x the column i has offset i-36.
A row d represents a = d/6, b = d%6. Three Boolean atoms per
column record whether the value is 0, 1 or 2. On the inner
5 by 5 rows and offsets -28 through 28 we require one of
these values. Outside, a value greater than 2 is allowed.

The group index j encodes exclusion of two distinct values (0..2),
the range assumption (3), an option of unequal value (4..15),
or the existence of each smaller option (16..18). Two extra rows
specify a deficient first or second five-heap window.
-/

namespace IMark.Long.GrowthColour

open Rank.Transfer.Check

def atom (d i z : Nat) := 2+3*(72*d+i)+z

def Active (d i : Nat) := d/6 > 0 ∧ d/6 ≤ 5 ∧ d%6 > 0 ∧ 8 ≤ i ∧ i ≤ 64

instance (d i : Nat) : Decidable (Active d i) := by unfold Active; infer_instance

def edge (u d i z e : Nat) : Clause :=
  if e = 0 then neg (atom d i z) ||| neg (atom d (i-u) z)
  else if e = 1 then neg (atom d i z) ||| neg (atom d (i-(5-u)) z)
  else if e = 2 ∧ 2 ∣ i then neg (atom d i z) ||| neg (atom (d-6) (18+i/2) z)
  else if e = 3 ∧ 3 ∣ i then neg (atom d i z) ||| neg (atom (d-1) (24+i/3) z)
  else top

def need (u d i z y : Nat) : Clause :=
  neg (atom d i z) ||| pos (atom d (i-u) y) ||| pos (atom d (i-(5-u)) y) |||
    (if 2 ∣ i then pos (atom (d-6) (18+i/2) y) else 0) |||
    (if 3 ∣ i then pos (atom (d-1) (24+i/3) y) else 0)

def clauses (u d i j : Nat) : Clause :=
  if i < 72 ∧ j < 3 then neg (atom d i j) ||| neg (atom d i ((j+1)%3))
  else if Active d i then
    if j = 3 then pos (atom d i 0) ||| pos (atom d i 1) ||| pos (atom d i 2)
    else if 4 ≤ j ∧ j < 16 then edge u d i ((j-4)/4) ((j-4)%4)
    else if j = 16 then need u d i 1 0
    else if j = 17 then need u d i 2 0
    else if j = 18 then need u d i 2 1
    else top
  else top

def shortage (q i j : Nat) : Clause :=
  if j < i ∧ i < 5 then
    (if q = 0 then pos 1 else neg 1) ||| neg (atom 21 (36+5*q+i) 0) |||
      neg (atom 21 (36+5*q+j) 0)
  else top

def input (u n : Nat) : Clause :=
  let d := (n-1)/32768
  let i := ((n-1)/256)%128
  let j := (n-1)%256
  if d < 36 then clauses u d i j
  else if d < 38 then shortage (d-36) i j
  else top

end IMark.Long.GrowthColour
