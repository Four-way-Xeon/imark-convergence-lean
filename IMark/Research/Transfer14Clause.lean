import IMark.Research.Transfer14Check

/-!
# A finite obstruction to the coalescence of the zero layer

Let B be a positive multiple of 36. Relative to B, process positions
0 to 142. The two true low bits are tracked at divisors 1, 2, 3, 4, 6
and 9. At the next level only the timing of divisibility and the
incompatibility of adjacent zeros at divisor 12 are imposed.

Three candidate zero tracks are seeded at relative position 32. The
formula asks for their agreement with the true zeros at offsets 103
to 106, while an alternative one track is still distinguishable from
the true ones on every four-position window.
-/

namespace IMark.Long.Rank.Transfer.Local

open Check

/-- Allocate disjoint intervals for the streams. Atom zero is unused. -/
def addr (t i : Nat) : Nat :=
  if t < 4 then 1 + t*148 + i
  else if t < 9 then 593 + (t-4)*76 + i
  else if t < 25 then 973 + (t-9)*52 + i
  else 1805 + (t-25)*3 + i

def tag (d : Nat) : Nat :=
  match d with
  | 1 => 0
  | 2 => 4
  | 3 => 9
  | 4 => 11
  | 6 => 13
  | 9 => 15
  | 8 => 17
  | 12 => 19
  | 18 => 21
  | _ => 23

-- Four extra positions before each recurrence store the past.
def src (d bit i : Nat) := addr (tag d + bit) i
def alt (i : Nat) := addr 2 i
def diff (i : Nat) := addr 3 i
def cand (s i : Nat) := addr (6+s) i
def phase (d i : Nat) := addr (if d = 4 then 25 else 26) i

/-- The three initial four-bit histories. The latest bit is the low bit. -/
def seed (s : Nat) : Nat := if s = 0 then 0 else if s = 1 then 1 else 4

def disj : List Nat → Clause
  | [] => 0
  | x::xs => pos x ||| disj xs

/-- The clauses for y = NOT (OR xs), indexed by j. -/
def norClause (y : Nat) (xs : List Nat) (j : Nat) : Clause :=
  if j = 0 then pos y ||| disj xs
  else match xs[j-1]? with
    | none => top
    | some x => neg y ||| neg x

-- Divisors 8 and 27 need the unknown phases of B/4 modulo 2 and B/9
-- modulo 3. Their signals include the divisibility test in the atom.
def divs (d bit i : Nat) : List Nat :=
  (if d = 4 then [src 8 bit (i+4)]
   else if i%2 = 0 then [src (2*d) bit (i/2+4)] else []) ++
  (if d = 9 then [src 27 bit (i+4)]
   else if i%3 = 0 then [src (3*d) bit (i/3+4)] else [])

def internal (d : Nat) : Prop :=
  d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 9

instance (d : Nat) : Decidable (internal d) := by unfold internal; infer_instance

def truth (d bit i j : Nat) : Clause :=
  if internal d ∧ i*d < 143 then
    let xs := src d bit (i+3) :: src d bit i :: divs d bit i
    norClause (src d bit (i+4)) (if bit = 0 then xs else src d 0 (i+4) :: xs) j
  else top

def alternative (i j : Nat) : Clause :=
  if i < 143 then
    norClause (alt (i+4)) (src 1 0 (i+4) :: alt (i+3) :: alt i :: divs 1 1 i) j
  else top

def discrepancy (i j : Nat) : Clause :=
  if i < 143 then
    if j = 0 then neg (diff i) ||| pos (alt (i+4)) ||| pos (src 1 1 (i+4))
    else if j = 1 then neg (diff i) ||| neg (alt (i+4)) ||| neg (src 1 1 (i+4))
    else if 3 ≤ i then pos (diff i) ||| pos (diff (i-1)) |||
      pos (diff (i-2)) ||| pos (diff (i-3))
    else top
  else top

def apart (i : Nat) : Clause :=
  if i < 11 then neg (src 12 0 (i+4)) ||| neg (src 12 0 (i+5)) else top

def timing (d e i j : Nat) : Clause :=
  if j < 2 then
    if i*d < 143 then pos (phase d (i%e)) ||| neg (src (d*e) j (i+4)) else top
  else if i < j-2 ∧ j-2 < e then neg (phase d i) ||| neg (phase d (j-2))
  else top

def trial (s i j : Nat) : Clause :=
  if i < 4 then
    if (seed s).testBit (3-i) then pos (cand s i) else neg (cand s i)
  else if i < 75 then
    if j < 6 then
      norClause (cand s i) (cand s (i-1) :: cand s (i-4) :: divs 1 0 (32+i)) j
    else if 71 ≤ i then
      if j = 6 then neg (cand s i) ||| pos (src 1 0 (36+i))
      else pos (cand s i) ||| neg (src 1 0 (36+i))
    else top
  else top

/-- Each input reference stores a family, a position and a subclause.
Unused references denote a tautology. -/
def input (u : Nat) : Clause :=
  let k := u / 2048
  let i := u / 8 % 256
  let j := u % 8
  if k < 20 then truth (k/2) (k%2) i j
  else if k = 20 then alternative i j
  else if k = 21 then discrepancy i j
  else if k = 22 then apart i
  else if k = 23 then timing 4 2 i j
  else if k = 24 then timing 9 3 i j
  else if k < 28 then trial (k-25) i j
  else top

end IMark.Long.Rank.Transfer.Local
