import IMark.Research.Transfer14Check

/-!
# Twenty multiples in the first starred game

Rows use multipliers 2^i 3^j with i ≤ 4 and j ≤ 3. Columns t are
offsets t−30 from the centre. The centres are multiples of thirty.
The first five inputs use the actual game recurrence. Two further
inputs require that all central bits in a row agree, and the last
two exclude both sorts of long disagreement on each triangle.
-/

namespace IMark.Long.Rank.Phase14.Cover

open Transfer.Check

def atom (r t : Nat) := 1 + r * 1024 + t
def hit (r t : Nat) := pos (atom r t)
def miss (r t : Nat) := neg (atom r t)

def inner (r : Nat) : Prop := 4 ≤ r ∧ r%4 ≠ 0

instance (r : Nat) : Decidable (inner r) := by unfold inner; infer_instance

def must (r t : Nat) : Clause :=
  let a := hit r t ||| hit r (t-1) ||| hit r (t-4)
  let b := if 2 ∣ t then (if 4 ≤ r then hit (r-4) (15+t/2) else top) else 0
  let c := if 3 ∣ t then (if r%4 ≠ 0 then hit (r-1) (20+t/3) else top) else 0
  a ||| b ||| c

def cell (r t j : Nat) : Clause :=
  if j = 0 then must r t
  else if j = 1 then miss r t ||| miss r (t-1)
  else if j = 2 then miss r t ||| miss r (t-4)
  else if j = 3 ∧ 2 ∣ t ∧ 4 ≤ r then miss r t ||| miss (r-4) (15+t/2)
  else if j = 4 ∧ 3 ∣ t ∧ r%4 ≠ 0 then miss r t ||| miss (r-1) (20+t/3)
  else top

def part (r t j : Nat) : Clause :=
  if r < 20 ∧ t ≤ 430 then
    if j < 5 ∧ 4 ≤ t then cell r t j
    else if j = 5 ∧ 5 ∣ t then miss r t ||| hit r 30
    else if j = 6 ∧ 5 ∣ t then hit r t ||| miss r 30
    else if j = 7 ∧ inner r then hit r 30 ||| hit (r-4) 30 ||| hit (r-1) 30
    else if j = 8 ∧ inner r then miss (r-4) 30 ||| miss (r-1) 30
    else top
  else top

def input (u : Nat) : Clause :=
  part ((u-1)/65536) (((u-1)/32)%2048) ((u-1)%32)

end IMark.Long.Rank.Phase14.Cover
