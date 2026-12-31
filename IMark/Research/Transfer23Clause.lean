import IMark.Research.Transfer14Check
import IMark.Research.Transfer23Model

/-!
# Input clauses for the 63-step test

All addresses are positive. Streams are indexed in the same root units
as in Transfer23Model. A separate bit records whether each division is
eligible. The clock bits describe the residue of the start multiplier.

At division depth four we use only the exclusions from subtraction and
the positive clause conditional on *both* further divisions being absent.
This retains the dependence of divisibility on the start, even at the
boundary of the finite diagram.
-/

namespace IMark.Long.Rank.Transfer.Local23

open Check

/-- The first fifteen entries carry values, the last six only divisibility. -/
def den : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 9
  | 6 => 8
  | 7 => 12
  | 8 => 18
  | 9 => 27
  | 10 => 16
  | 11 => 24
  | 12 => 36
  | 13 => 54
  | 14 => 81
  | 15 => 32
  | 16 => 48
  | 17 => 72
  | 18 => 108
  | 19 => 162
  | 20 => 243
  | _ => 1

def slot : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 6 => 4
  | 9 => 5
  | 8 => 6
  | 12 => 7
  | 18 => 8
  | 27 => 9
  | 16 => 10
  | 24 => 11
  | 36 => 12
  | 54 => 13
  | 81 => 14
  | 32 => 15
  | 48 => 16
  | 72 => 17
  | 108 => 18
  | 162 => 19
  | 243 => 20
  | _ => 0

/-- Possible periods of the divisibility tests as functions of the multiplier. -/
def period : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 8
  | 5 => 9
  | 6 => 27
  | _ => 1

def clockSlot : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 0
  | 8 => 0
  | 9 => 2
  | 10 => 3
  | 11 => 1
  | 12 => 0
  | 13 => 2
  | 14 => 5
  | 15 => 4
  | 16 => 3
  | 17 => 1
  | 18 => 2
  | 19 => 5
  | 20 => 6
  | _ => 0

def addr (t i : Nat) := 1 + t*846 + i
def src (d b i : Nat) := addr (2*slot d+b) i
def alt (i : Nat) := addr 30 i
def dif (i : Nat) := addr 31 i
def cand (s i : Nat) := 27073+66*s+i
def act (d i : Nat) := 27469+243*slot d+i%d
def phase (k j : Nat) := 32572+27*k+j

def divs (d b i : Nat) := [src (2*d) b (i+6*d), src (3*d) b (i+9*d)]

def disj : List Nat → Clause
  | [] => 0
  | x::xs => pos x ||| disj xs

def exclude (y : Nat) (xs : List Nat) (j : Nat) : Clause :=
  match xs[j-1]? with
  | none => top
  | some x => neg y ||| neg x

def norClause (y : Nat) (xs : List Nat) (j : Nat) : Clause :=
  if j = 0 then pos y ||| disj xs else exclude y xs j

def sub (d b i : Nat) : List Nat :=
  let xs := [src d b (i+d), src d b i]
  if b = 0 then xs else src d 0 (i+3*d) :: xs

def truth (k b i j : Nat) : Clause :=
  if i < 603 then
    let d := den k
    let y := src d b (i+3*d)
    if k < 10 then
      let xs := sub d b i ++ divs d b i
      if j = 0 then neg (act d i) ||| pos y ||| disj xs
      else exclude y xs j
    else
      if j = 0 then neg (act d i) ||| pos y ||| disj (sub d b i) |||
        pos (act (2*d) i) ||| pos (act (3*d) i)
      else exclude y (sub d b i) j
  else top

def alternative (i j : Nat) : Clause :=
  if i < 603 then
    norClause (alt (i+3))
      (src 1 0 (i+3) :: alt (i+1) :: alt i :: divs 1 1 i) j
  else top

def discrepancy (i j : Nat) : Clause :=
  if i < 603 then
    if j = 0 then neg (dif i) ||| pos (alt (i+3)) ||| pos (src 1 1 (i+3))
    else if j = 1 then neg (dif i) ||| neg (alt (i+3)) ||| neg (src 1 1 (i+3))
    else if 2 ≤ i then pos (dif i) ||| pos (dif (i-1)) ||| pos (dif (i-2))
    else top
  else top

def trial (s i j : Nat) : Clause :=
  if i < 3 then
    if (seed s).testBit (2-i) then pos (cand s i) else neg (cand s i)
  else if i < 66 then
    if j < 6 then
      norClause (cand s i) (cand s (i-2) :: cand s (i-3) :: divs 1 0 (267+i)) j
    else if 63 ≤ i then
      if j = 6 then neg (cand s i) ||| pos (src 1 0 (270+i))
      else pos (cand s i) ||| neg (src 1 0 (270+i))
    else top
  else top

def gate (k b i : Nat) : Clause :=
  if i < 846 then neg (src (den k) b i) ||| pos (act (den k) i)
  else top

def occupancy (k : Nat) : Clause :=
  if k < 7 then disj ((List.range (period k)).map (phase k)) else top

def timing (k i j : Nat) : Clause :=
  let d := den k
  let t := clockSlot k
  if i < d ∧ j < period t then
    neg (phase t j) ||| (if d ∣ 36*j+i then pos (act d i) else neg (act d i))
  else top

/-- Decode a certificate reference. Unused references denote valid clauses. -/
def input (r : Nat) : Clause :=
  let k := (r-1)/32768
  let i := (r-1)/32%1024
  let j := (r-1)%32
  if k < 30 then truth (k/2) (k%2) i j
  else if k = 30 then alternative i j
  else if k = 31 then discrepancy i j
  else if k < 38 then trial (k-32) i j
  else if k < 68 then gate ((k-38)/2) ((k-38)%2) i
  else if k = 68 then occupancy i
  else if k < 90 then timing (k-69) i j
  else top

end IMark.Long.Rank.Transfer.Local23
