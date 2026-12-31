import IMark.Research.Transfer14Check

/-!
# A local obstruction to extreme phases

At a heap `n`, and at the five quotients with denominators 2, 3, 4,
6 and 9, look at the last marked pair. At the root the pair must end
at `n`. Elsewhere it may be up to 19 positions earlier. The proposed
end residues are either 0 or `3-u`. They switch when passing to the
half and stay unchanged when passing to the third.

The checker also uses the real game recurrence at quotients up to 27.
Columns are measured about the quotient, with column 30 at its centre.
Input addresses split into a tag and two parameters in radices 256
and 128. Unused addresses return a tautology.
-/

namespace IMark.Long.Rank.Phase.Extreme

open Transfer.Check

def relevant (d : Nat) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 9

instance (d : Nat) : Decidable (relevant d) := by unfold relevant; infer_instance

def residue (u : Nat) (b : Bool) (d : Nat) : Nat :=
  if d = 2 ∨ d = 6 then (if b then 0 else 3-u) else (if b then 3-u else 0)

def choices (d : Nat) : Nat := if d = 1 then 1 else 20

def p (d i : Nat) := 1 + 64*d + i

def clk (d k r : Nat) := 6001 + 16*d + (if k = 2 then 0 else if k = 3 then 2 else 5) + r

def sel (d g : Nat) := 8001 + 32*d + g

def flip := 8401

def disj (f : Nat → Nat) : Nat → Clause
  | 0 => 0
  | i+1 => pos (f i) ||| disj f i

def child (d i k e : Nat) := p (d*k) (30-30/k+(i+e)/k)

def offer (d i k e : Nat) :=
  if k ∣ i+e then pos (child d i k e) else 0

def row (u d i j : Nat) : Clause :=
  if 1 ≤ d ∧ d ≤ 27 ∧ 6 ≤ i ∧ i ≤ 54 then
    if j = 0 then neg (p d i) ||| neg (p d (i-u))
    else if j = 1 then neg (p d i) ||| neg (p d (i-(5-u)))
    else if j = 2 ∨ j = 3 then
      let e := (j-i%j)%j
      neg (p d i) ||| neg (clk d j e) ||| neg (child d i j e)
    else
      let e := j-4
      neg (clk d 2 (e%2)) ||| neg (clk d 3 (e%3)) |||
        pos (p d i) ||| pos (p d (i-u)) ||| pos (p d (i-(5-u))) |||
        offer d i 2 (e%2) ||| offer d i 3 (e%3)
  else top

def clock (k d j : Nat) : Clause :=
  if d ≤ 27 ∧ (k = 2 ∨ k = 3 ∨ k = 5) then
    if j = 0 then disj (clk d k) k
    else
      let a := (j-1)/5
      let b := (j-1)%5
      if a < k ∧ b < a then neg (clk d k a) ||| neg (clk d k b)
      else top
  else top

def link (d i j : Nat) : Clause :=
  let k := i/10
  let r := i%10
  let a := j/5
  let b := j%5
  if d ≤ 27 ∧ (k = 2 ∨ k = 3) ∧ (r = 2 ∨ r = 3 ∨ r = 5) ∧ a < k ∧ b < r then
    neg (clk d k a) ||| neg (clk (d*k) r b) ||| pos (clk d r ((k*b+a)%r))
  else top

def choose (u d g j : Nat) : Clause :=
  if relevant d ∧ g < choices d then
    if j = 0 then neg (sel d g) ||| pos (p d (30-g))
    else if j = 1 then neg (sel d g) ||| pos (p d (30-g-(3-u)))
    else if 2 ≤ j ∧ j < g+2 then
      neg (sel d g) ||| neg (p d (30-(j-2))) ||| neg (p d (30-(j-2)-(3-u)))
    else if j = 30 ∨ j = 31 then
      let b := decide (j = 31)
      neg (sel d g) ||| (if b then neg flip else pos flip) |||
        pos (clk d 5 ((g+residue u b d)%5))
    else top
  else top

def part (u k i j : Nat) :=
  if k ≤ 27 then row u k i j
  else if k ≤ 105 then clock (k-100) i j
  else if k ≤ 137 then link (k-110) i j
  else if k = 200 ∧ relevant i then disj (sel i) (choices i)
  else if 200 < k then choose u (k-200) i j
  else top

def input (u n : Nat) := part u ((n-1)/32768) (((n-1)/128)%256) ((n-1)%128)

end IMark.Long.Rank.Phase.Extreme
