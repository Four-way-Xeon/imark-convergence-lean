import IMark.Research.Transfer14Check

/-!
# The thirty-periodic outcome test

The anchor is divisible by 1296. Row 4*i+j uses the anchor divided
by 2^i 3^j. Only the top row folds modulo thirty. For L = 1 we
model outcomes on 1440 heaps. For L = 2 we use both low scores on
480 heaps. Only moves remaining within the lattice are encoded,
and an unavailable quotient disables the positive clause.
-/

namespace IMark.Long.ThirtyPattern

open Rank.Transfer.Check

def width (L : Nat) := if L = 1 then 1440 else 480

def atom (L r t l : Nat) :=
  1 + width L * (16*l+r) + (if r = 0 then t%30 else t)

def clause (L r t l j u v : Nat) : Clause :=
  if width L ≤ t ∨ t < 4 then top
  else
    let z := atom L r t l
    let p := atom L r (t-u) l
    let q := atom L r (t-v) l
    let x := atom L (r+4) (t/2) l
    let y := atom L (r+1) (t/3) l
    let b := atom L r t 0
    if j = 0 then
      if (t%2 = 0 ∧ 12 ≤ r) ∨ (t%3 = 0 ∧ r%4 = 3) then top
      else pos z ||| pos p ||| pos q |||
        (if t%2 = 0 then pos x else 0) ||| (if t%3 = 0 then pos y else 0) |||
        (if l = 1 then pos b else 0)
    else if j = 1 then neg z ||| neg p
    else if j = 2 then neg z ||| neg q
    else if j = 3 ∧ t%2 = 0 ∧ r < 12 then neg z ||| neg x
    else if j = 4 ∧ t%3 = 0 ∧ r%4 < 3 then neg z ||| neg y
    else if j = 5 ∧ l = 1 then neg z ||| neg b
    else top

/-- The first five templates are rotations of the sparse word by
multiples of six. The other five are ordinary two-residue outcomes. -/
def pattern (u v q t : Nat) : Bool :=
  if q < 5 then
    let word : Nat := if u = 1 then 43033761 else 572034081
    word.testBit ((t+6*q)%30)
  else decide ((t+10-q)%5 = u ∨ (t+10-q)%5 = v)

def slot (u q : Nat) := ((if u = 1 then 1 else 3)+5-q)%5
def step (u q i : Nat) := 60+slot u q+5*i

def wrong (u v L q : Nat) : Nat → Clause
  | 0 => 0
  | t+1 => wrong u v L q t |||
    (if pattern u v q t then neg (atom L 0 t 0) else pos (atom L 0 t 0))

def barred (u L q : Nat) : Nat → Clause
  | 0 => 0
  | i+1 =>
    let t := step u q i
    barred u L q i ||| (if t%2 = 0 then pos (atom L 4 (t/2) 0) else 0) |||
      (if t%3 = 0 then pos (atom L 1 (t/3) 0) else 0)

def limit (L : Nat) := if L = 1 then 10 else 5

def exclude (u v L q : Nat) : Clause :=
  if q < limit L then wrong u v L q 30 |||
    (if L = 1 ∧ q < 5 then barred u L q 260 else 0)
  else top

def input (u v L n : Nat) :=
  let k := (n-1)/16384
  let t := (n-1)/8%2048
  let j := (n-1)%8
  if k < 16*L then clause L (k%16) t (k/16) j u v
  else if k = 32 then exclude u v L t
  else top

end IMark.Long.ThirtyPattern
