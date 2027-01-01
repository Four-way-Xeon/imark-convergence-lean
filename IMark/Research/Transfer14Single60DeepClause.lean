import IMark.Research.Transfer14Check

/-!
# Resolving the three exceptional residues of the step-sixty test

The top origin is 3888b. Row 6i+j has origin 3888b/(2^i·3^j).
The candidate centre is in row 6, at 1944b+t, 1296 ≤ t < 3240.
The 54 tags cover t congruent to 65, 70 or 97 modulo 108. Different
rows use different widths. Their address ranges are checked in the
interpretation of this formula.
-/

namespace IMark.Long.Train.Single60.Deep

open Rank.Transfer.Check

def factor (r : Nat) := 2^(r/6)*3^(r%6)
def coeff (r : Nat) := 2^(4-r/6)*3^(5-r%6)
def span (r : Nat) := 8050 / factor r + 24

def offset : Nat → Nat
  | 0 => 1
  | 1 => 8075
  | 2 => 10782
  | 3 => 11700
  | 4 => 12022
  | 5 => 12145
  | 6 => 12202
  | 7 => 16251
  | 8 => 17616
  | 9 => 18087
  | 10 => 18260
  | 11 => 18333
  | 12 => 18373
  | 13 => 20409
  | 14 => 21103
  | 15 => 21350
  | 16 => 21448
  | 17 => 21496
  | 18 => 21528
  | 19 => 22558
  | 20 => 22917
  | 21 => 23052
  | 22 => 23113
  | 23 => 23149
  | 24 => 23177
  | 25 => 23704
  | 26 => 23895
  | 27 => 23974
  | 28 => 24016
  | 29 => 24046
  | _ => 24072

def atom (r t : Nat) := offset r+t
def tag (t : Nat) := 27000+t-1296
def mode (q : Nat) := 29100+q

def rule (r t k : Nat) : Clause :=
  if r < 30 ∧ 3 ≤ t ∧ t < span r then
    let a := atom r t
    let b := atom r (t-2)
    let c := atom r (t-3)
    let h := atom (r+6) (t/2)
    let q := atom (r+1) (t/3)
    if k = 0 ∧ r < 24 ∧ r%6 < 5 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 24 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%6 < 5 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def someTag : Nat → Clause
  | 0 => 0
  | k+1 =>
    let t := 1296+108*k
    pos (tag (t+65)) ||| pos (tag (t+70)) ||| pos (tag (t+97)) ||| someTag k

def start (t j : Nat) : Clause :=
  if 1296 ≤ t ∧ t < 3240 then
    if j = 0 then neg (tag t) ||| pos (mode (t%5))
    else neg (tag t) ||| pos (atom 6 t)
  else top

def sample (r i q : Nat) : Clause :=
  if r/6 < 3 ∧ r%6 < 5 ∧ i < span r ∧ q < 5 ∧ (coeff r*q+i)%60 = 48 then
    neg (mode q) ||| pos (atom r i)
  else top

def clause (r i j : Nat) : Clause :=
  if r < 30 then rule r i j
  else if r = 30 then someTag 18
  else if r = 32 then start i j
  else if 33 ≤ r then sample (r-33) i j
  else top

def input (n : Nat) : Clause :=
  clause ((n-1)/65536) (((n-1)/8)%8192) ((n-1)%8)

end IMark.Long.Train.Single60.Deep
