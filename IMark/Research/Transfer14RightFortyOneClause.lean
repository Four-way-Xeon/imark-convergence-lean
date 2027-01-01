import IMark.Research.Transfer14Check

/-!
# Testing a single right-neighbour progression

A tagged zero is at 5n = 144b+t with 144 ≤ t < 288. The 32 rows
have origins 3456b/(2^i·3^j). Rows with origin coefficient divisible
by twelve test for absence of zeros at 60m+41.
-/

namespace IMark.Long.RightFortyOne

open Rank.Transfer.Check

def factor (r : Nat) := 2^(r/4)*3^(r%4)
def coeff (r : Nat) := 2^(7-r/4)*3^(3-r%4)
def span (r : Nat) := 2*coeff r+96

def offset : Nat → Nat
  | 0 => 1
  | 1 => 7009
  | 2 => 9409
  | 3 => 10273
  | 4 => 10625
  | 5 => 14177
  | 6 => 15425
  | 7 => 15905
  | 8 => 16129
  | 9 => 17953
  | 10 => 18625
  | 11 => 18913
  | 12 => 19073
  | 13 => 20033
  | 14 => 20417
  | 15 => 20609
  | 16 => 20737
  | 17 => 21265
  | 18 => 21505
  | 19 => 21649
  | 20 => 21761
  | 21 => 22073
  | 22 => 22241
  | 23 => 22361
  | 24 => 22465
  | 25 => 22669
  | 26 => 22801
  | 27 => 22909
  | 28 => 23009
  | 29 => 23159
  | 30 => 23273
  | 31 => 23375
  | _ => 23473

def atom (r t : Nat) := offset r+t
def tag (t : Nat) := 27000+t
def mode (q : Nat) := 29100+q

def rule (r t k : Nat) : Clause :=
  if r < 32 ∧ 3 ≤ t ∧ t < span r then
    let a := atom r t
    let b := atom r (t-2)
    let c := atom r (t-3)
    let h := atom (r+4) (t/2)
    let q := atom (r+1) (t/3)
    if k = 0 ∧ r < 28 ∧ r%4 < 3 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 28 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%4 < 3 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def someTag : Nat → Clause
  | 0 => 0
  | k+1 => pos (tag (144+k)) ||| someTag k

def start (t j : Nat) : Clause :=
  if 144 ≤ t ∧ t < 288 then
    if j = 0 then neg (tag t) ||| pos (mode (t%5))
    else neg (tag t) ||| pos (atom 13 t)
  else top

def sample (r i q : Nat) : Clause :=
  if r < 32 ∧ 12 ∣ coeff r ∧ i < span r ∧ q < 5 ∧ (coeff r*q+i)%60 = 41 then
    neg (mode q) ||| neg (atom r i)
  else top

def clause (r i j : Nat) : Clause :=
  if r < 32 then rule r i j
  else if r = 32 then someTag 144
  else if r = 33 then start i j
  else sample (r-34) i j

def input (n : Nat) : Clause :=
  clause ((n-1)/65536) (((n-1)/8)%8192) ((n-1)%8)

end IMark.Long.RightFortyOne
