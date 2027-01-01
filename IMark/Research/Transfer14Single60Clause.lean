import IMark.Research.Transfer14Check

/-!
# One progression of step sixty for each starred game

Row 4i+j at column t is the heap 216b/(2^i·3^j)+t. The centre of
a triple is located at 36b+t in row 5, with 24 ≤ t ≤ 59. A tag for
this column forces the residue of b modulo five and three true zeros.
Every selected scale then requires zeros in the class 24u modulo 60.
-/

namespace IMark.Long.Train.Single60

open Rank.Transfer.Check

def coeff (r : Nat) := 2^(3-r/4)*3^(3-r%4)
def tag (t : Nat) := 8200+t
def mode (q : Nat) := 8400+q

def atom (r t : Nat) := 1+512*r+t

def rule (u v r t k : Nat) : Clause :=
  if r < 16 ∧ v ≤ t ∧ t < 512 then
    let a := atom r t
    let b := atom r (t-u)
    let c := atom r (t-v)
    let h := atom (r+4) (t/2)
    let q := atom (r+1) (t/3)
    if k = 0 ∧ r < 12 ∧ r%4 < 3 then
      pos a ||| pos b ||| pos c |||
      (if 2 ∣ t then pos h else 0) ||| (if 3 ∣ t then pos q else 0)
    else if k = 1 then neg a ||| neg b
    else if k = 2 then neg a ||| neg c
    else if k = 3 ∧ r < 12 ∧ 2 ∣ t then neg a ||| neg h
    else if k = 4 ∧ r%4 < 3 ∧ 3 ∣ t then neg a ||| neg q
    else top
  else top

def someTag : Nat → Clause
  | 0 => 0
  | k+1 => pos (tag (24+k)) ||| someTag k

def start (t j : Nat) : Clause :=
  if 24 ≤ t ∧ t < 60 then
    if j = 0 then neg (tag t) ||| pos (mode ((5-t%5)%5))
    else if j ≤ 3 then neg (tag t) ||| pos (atom 5 (t+5*(j-1)))
    else top
  else top

def dilate (r : Nat) :=
  if r = 0 then 2 else if r = 1 then 6 else if r = 4 then 4 else if r = 5 then 12 else 36

def selected (u r : Nat) : Prop :=
  r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5 ∨ (r = 6 ∧ u = 1)

instance (u r : Nat) : Decidable (selected u r) := by unfold selected; infer_instance

def sample (u r i q : Nat) : Clause :=
  let d := dilate r
  if selected u r ∧ i < 512 ∧ q < 5 ∧ d*i ≤ 1008+23*d ∧ (coeff r*q+i)%60 = 24*u then
    neg (mode q) ||| pos (atom r i)
  else top

def clause (u v r i j : Nat) : Clause :=
  if r < 16 then rule u v r i j
  else if r = 16 then someTag 36
  else if r = 17 then start i j
  else sample u (r-18) i j

def input (u v n : Nat) : Clause :=
  clause u v ((n-1)/4096) (((n-1)/8)%512) ((n-1)%8)

end IMark.Long.Train.Single60
