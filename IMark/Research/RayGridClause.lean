import IMark.Research.RayBalanceClause

/-!
# Local inputs selecting a phase on a quotient grid

Row `7*i+j` is centred at `5*m/(2^i*3^j)`. The rows with i+j at most
five have a recurrence on the 121 columns around column 66. The next
diagonal supplies division inputs. The centres are multiples of 30.
The growth implications use the three children of an aligned block.

The last two clauses rule out the two possible phases for a losing
centre. The contradiction will therefore select one of the phases.
-/

namespace IMark.Long.RayGrid

/-- Residues of a pair of zeros at distance one in a five-heap block.
Index i represents offset i−2 from a multiple of five. -/
def fits (s i : Nat) : Prop := (i+5)%5 = s%5 ∨ (i+3)%5 = (s+2)%5

instance (s i : Nat) : Decidable (fits s i) := by unfold fits; infer_instance

namespace Local

open Rank.Transfer.Check RayBalance.Local

def depth (r : Nat) := r/7+r%7

def half (r i : Nat) := p (r+7) ((i+66)/2)
def third (r i : Nat) := p (r+1) ((i+132)/3)

def exposure (r i : Nat) :=
  pos (p r i) ||| pos (p r (i-2)) ||| pos (p r (i-3)) |||
    (if i%2 = 0 then pos (half r i) else 0) |||
    (if i%3 = 0 then pos (third r i) else 0)

def play (r i j : Nat) : Clause :=
  if 6 ≤ i ∧ i ≤ 126 then
    if j = 0 then exposure r i
    else if j = 1 then neg (p r i) ||| neg (p r (i-2))
    else if j = 2 then neg (p r i) ||| neg (p r (i-3))
    else if j = 3 ∧ i%2 = 0 then neg (p r i) ||| neg (half r i)
    else if j = 4 ∧ i%3 = 0 then neg (p r i) ||| neg (third r i)
    else top
  else top

def step (r i j : Nat) : Clause :=
  let a := 3*i-130+5*j
  if 0 < r%7 ∧ 45 ≤ i ∧ i ≤ 80 ∧ i%5 = 0 ∧ 3 ≤ (i/5+5)%9 ∧
      j < 3 ∧ 6 ≤ a ∧ a ≤ 122 then
    pos (lost r i) ||| neg (lost (r-1) a)
  else top

def wrong (r s i : Nat) :=
  if fits s i then neg (p r (64+i)) else pos (p r (64+i))

def bad (r s : Nat) := wrong r s 0 ||| wrong r s 1 ||| wrong r s 2

def different (s : Nat) : Clause :=
  bad 0 s ||| bad 7 (3*s) ||| bad 1 (2*s) ||| bad 14 (9*s) |||
    bad 8 (6*s) ||| bad 2 (4*s)

def part (k i j : Nat) : Clause :=
  if k < 49 then if depth k ≤ 5 then play k i j else top
  else if k < 98 then if depth (k-49) ≤ 5 then shortage (k-49) i j else top
  else if k < 147 then if depth (k-98) ≤ 5 then step (k-98) i j else top
  else if j = 0 then pos (p 0 66)
  else if j = 2 then different 2
  else different 3

def input (x : Nat) := part ((x-1)/32768) ((x-1)/128%256) ((x-1)%128)

end Local
end IMark.Long.RayGrid
