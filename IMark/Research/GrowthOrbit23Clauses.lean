import IMark.Research.Transfer14Check

/-!
# Local clauses for moving from a path to its halves

A row r stands for 2^(r/11) · 3^(r%11) · x. Column 90 is at
the row centre. The target is row 60, with exponents (5,5).
Each source starts at row 71 and takes a step of 3/2 or 3/4,
adding one to the second exponent while dropping one or two
from the first.
-/

namespace IMark.Long.GrowthOrbit23.Local

open Rank.Transfer.Check

def rows : Nat → List Nat
  | 0 => [71,50]
  | 1 => [71,61,40]
  | 2 => [71,61,51,41]
  | 3 => [71,61,51,30]
  | _ => [71,61,51,41,31,21]

def cols (s : Nat) : List Nat := if s = 4 then [87,72] else [88,92,132]

def atom (r t : Nat) := 1+144*r+t

def missing : List Nat → Clause
  | [] => 0
  | t::ts => neg (atom 60 t) ||| missing ts

def rule (r t k : Nat) : Clause :=
  if 0 < r/11 ∧ 0 < r%11 ∧ 3 ≤ t ∧ t < 144 then
    let z := atom r t
    let a := atom r (t-2)
    let b := atom r (t-3)
    let c := atom (r-11) (45+t/2)
    let d := atom (r-1) (60+t/3)
    if k = 0 then pos z ||| pos a ||| pos b |||
      (if 2 ∣ t then pos c else 0) ||| (if 3 ∣ t then pos d else 0)
    else if k = 1 then neg z ||| neg a
    else if k = 2 then neg z ||| neg b
    else if k = 3 ∧ 2 ∣ t then neg z ||| neg c
    else if k = 4 ∧ 3 ∣ t then neg z ||| neg d
    else top
  else top

def input (s n : Nat) : Clause :=
  if n = 1 then missing (cols s)
  else
    let r := (n-1)/1152
    let t := ((n-1)/8)%144
    let k := (n-1)%8
    if k = 5 ∧ r ∈ rows s ∧ t ∈ cols s then pos (atom r t)
    else rule r t k

end IMark.Long.GrowthOrbit23.Local
