import IMark.Research.SplitCountClause
import IMark.Research.RankCuts

/-!
# A diagonal test of a single outcome

The two panels use the same clauses as the error-count proof. Their
origins are aligned separately. A third set of variables records the
effect of restarting a trajectory at each of 61 successive heaps on
one fixed late observation. The mask in these variables is a zero mask,
with the most recent guessed entry in the low bit.
-/

namespace IMark.Long.OneBit

open Rank Rank.Transfer.Check SplitCount

def row14 : Spec := ⟨1,4,36,60,6⟩
def row23 : Spec := ⟨2,3,36,60,6⟩

/-- Leave room for all 29 rows of a panel, including the error flags. -/
def stride := 7425

def gate (j : Nat) := 2*stride+1+j
def pick (j k : Nat) := 2*stride+257+16*j+k
def mode (k : Nat) := 2*stride+2305+k
def phase (r : Nat) := 2*stride+2310+r
def off (j : Nat) := stride + err (4+j)

def anyAt (f : Nat → Nat) : Nat → Clause
  | 0 => 0
  | k+1 => anyAt f k ||| pos (f k)

/-- One of the most recent l input bits differs from k. -/
def differs (v j k : Nat) : Nat → Clause
  | 0 => 0
  | l+1 =>
    let x := col 1 (4+j+(v-1-l))
    differs v j k l ||| (if k.testBit l then neg x else pos x)

namespace Plan
variable (s : Spec)

/-- One aligned parent either offers a true zero or has no move. -/
def parentBit (j d : Nat) := col d (4+(j+s.v)/d)

def blocking (j t : Nat) : Clause :=
  if j < 60 then
    if t = 0 then
      neg (gate j) |||
      (if 2 ∣ j+s.v then pos (parentBit s j 2) else 0) |||
      (if 3 ∣ j+s.v then pos (parentBit s j 3) else 0)
    else if (t=2 ∨ t=3) ∧ t ∣ j+s.v then neg (parentBit s j t) ||| pos (gate j)
    else top
  else top

/-- The observation at j from mask k is the same observation at j+1
from its updated mask. The actual input supplies the gate bit. -/
def move (j k t : Nat) : Clause :=
  if j < 60 ∧ k < 2^s.v then
    let y := pick (j+1) (step s.u s.v (decide (2 ≤ t)) k)
    (if 2 ≤ t then neg (gate j) else pos (gate j)) |||
      (if t%2 = 0 then neg (pick j k) ||| pos y else pos (pick j k) ||| neg y)
  else top

def reference (j k : Nat) : Clause :=
  if j ≤ 60 ∧ k < 2^s.v then neg (pick j k) ||| differs s.v j k s.v else top

def live (j : Nat) : Clause :=
  if j ≤ 60 then anyAt (pick j) (2^s.v) else top

/-- At a disagreement in the second panel, equality at the test
heap forces the same answer at the late observation. Modes one and
two mean comparison with an all-one or a shifted all-zero guess.
If both flags are absent the comparison is with the true value. -/
def test (r j t : Nat) : Clause :=
  if r < 36 ∧ j < 60 then
    let x := pick j (2^s.v-1)
    let y := pick j 0
    let z := pick (j+1) (2^s.v-1)
    neg (phase r) ||| neg (off (j+r)) ||| (match t with
      | 0 => pos (mode 1) ||| pos (mode 2) ||| neg x
      | 1 => neg (mode 1) ||| neg x ||| pos y
      | 2 => neg (mode 1) ||| pos x ||| neg y
      | 3 => neg (mode 2) ||| neg x ||| pos z
      | 4 => neg (mode 2) ||| pos x ||| neg z
      | _ => top)
  else top

def input (k : Nat) : Clause :=
  let t := (k-1)%65536
  match (k-1)/65536 with
  | 0 => s.play (t/2048) (t/8%256) (t%8)
  | 1 => s.play (t/2048) (t/8%256) (t%8) <<< (2*stride)
  | 2 => s.compare (t/8%256) (t%8) <<< (2*stride)
  | 3 => blocking s (t/4) (t%4)
  | 4 => move s (t/64) (t/4%16) (t%4)
  | 5 => reference s (t/16) (t%16)
  | 6 => live s t
  | 7 => test s (t/1024) (t/8%128) (t%8)
  | _ => anyAt phase 36

end Plan
end IMark.Long.OneBit
