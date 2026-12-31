import IMark.Research.PairedDefs23
import IMark.Research.Transfer14Check

/-!
# A five-level local diagram for the paired profile

Rows 0 through 4 are centred at X, X/3, ..., X/81. Rows 6 through 10
are centred at twice these heaps. Rows 5 and 11 supply the last thirds.
Row 12 is the common half profile and row 13 selects its index.

Position i in a game row has offset i − 120. Division by two therefore
maps even positions to i/2 + 60, and division by three maps multiples
of three to i/3 + 80.
-/

namespace IMark.Long.Paired23.Local

open Rank.Transfer.Check

def cell (r i : Nat) := 1 + 256*r + i
def pick (p : Nat) := cell 13 p
def half (r i : Nat) := if r < 5 then cell 12 i else cell (r-6) (i/2+60)
def third (r i : Nat) := cell (r+1) (i/3+80)

def valid (r : Nat) : Prop := r < 5 ∨ 6 ≤ r ∧ r < 11
instance (r : Nat) : Decidable (valid r) := by unfold valid; infer_instance

def row (r i j : Nat) : Clause :=
  let z := cell r i
  let a := cell r (i-2)
  let b := cell r (i-3)
  if j = 0 then
    pos z ||| pos a ||| pos b |||
      (if 2 ∣ i then pos (half r i) else 0) |||
      (if 3 ∣ i then pos (third r i) else 0)
  else if j = 1 then neg z ||| neg a
  else if j = 2 then neg z ||| neg b
  else if j = 3 ∧ 2 ∣ i then neg z ||| neg (half r i)
  else if j = 4 ∧ 3 ∣ i then neg z ||| neg (third r i)
  else top

def profile (p i : Nat) : Clause :=
  neg (pick p) ||| if expected p i then pos (cell 12 i) else neg (cell 12 i)

def anyPos (f : Nat → Nat) : Nat → Clause
  | 0 => 0
  | n+1 => anyPos f n ||| pos (f n)

def active (r j : Nat) : Clause :=
  if j = 0 then neg (cell r 20)
  else anyPos (fun k => cell r (25+5*k)) 39

/-- The two clauses express a failure of at least one conclusion.
The position at X decides which of the two alternatives matters. -/
def failure (j : Nat) : Clause :=
  let bad := neg (pick 4) ||| neg (cell 0 149) ||| neg (cell 0 179) |||
    pos (cell 0 200) ||| pos (cell 0 205)
  if j = 0 then bad ||| pos (cell 0 120) ||| neg (cell 1 120)
  else bad ||| neg (cell 0 120) ||| neg (cell 6 179) ||| neg (cell 6 180)

def clause (r i j : Nat) : Clause :=
  if valid r ∧ 20 ≤ i ∧ i ≤ 220 then row r i j
  else if 12 ≤ r ∧ r < 20 ∧ i < 256 then profile (r-12) i
  else if r = 20 then anyPos pick 8
  else if r = 21 ∧ i < 5 then active i j
  else failure j

def input (a : Nat) : Clause := clause ((a-1)/2048) ((a-1)/8%256) ((a-1)%8)

end IMark.Long.Paired23.Local
