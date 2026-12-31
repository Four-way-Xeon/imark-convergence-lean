import IMark.Research.Transfer14Check

/-!
# Counting disagreements before two outcome histories merge

Two rows contain arbitrary predictions with the same genuine division
inputs. Row d ≥ 2 is the true outcome near base/d. In column i we
look at offset i−4, allowing four older entries in every row. The
entry can use a division which is outside the diagram. In that case
the condition asserting a zero when all visible followers are
nonzero is omitted, unless divisibility rules out the missing move.

The error counter is a binary tree. Its leaves are mismatch bits in
the interval being counted. An internal flag means a dyadic block
contains at least r errors. Only the forward inequalities are needed.
-/

namespace IMark.Long.SplitCount

open Rank.Transfer.Check

structure Spec where
  u : Nat
  v : Nat
  width : Nat
  offset : Nat
  depth : Nat

def row14 : Spec := ⟨1,4,108,81,7⟩
def row23 : Spec := ⟨2,3,36,19,6⟩

def col (d i : Nat) := 1+256*d+i
def err (i : Nat) := 1+28*256+i
def ge (j q r : Nat) := 1+29*256+128*j+(q*2^j+r-1)
def den (d : Nat) := max d 1
def parent (d e : Nat) := den d*e
def before (i e : Nat) := 4+(i-4)/e

def someError (i : Nat) : Nat → Clause
  | 0 => 0
  | v+1 => someError i v ||| pos (err (i+v))

namespace Spec

variable (s : Spec)

def Valid : Prop :=
  ((s.u = 1 ∧ s.v = 4) ∨ (s.u = 2 ∧ s.v = 3)) ∧
  0 < s.width ∧ s.offset+s.width+s.v+4 ≤ 256 ∧
  s.depth ≤ 7 ∧ s.width ≤ 2^s.depth

def Active (d : Nat) : Prop := d ≤ 27 ∧ den d ∣ s.width

instance (d : Nat) : Decidable (s.Active d) := by unfold Active; infer_instance

def reads (d i e : Nat) : Prop := s.Active (parent d e) ∧ e ∣ i-4

instance (d i e : Nat) : Decidable (s.reads d i e) := by unfold reads; infer_instance

def known (d i e : Nat) : Prop :=
  s.Active (parent d e) ∨ (parent d e ∣ s.width ∧ ¬ e ∣ i-4)

instance (d i e : Nat) : Decidable (s.known d i e) := by unfold known; infer_instance

def play (d i j : Nat) : Clause :=
  if s.Active d ∧ 4 ≤ i ∧ i < 256 then
    if j = 0 ∧ s.known d i 2 ∧ s.known d i 3 then
      pos (col d i) ||| pos (col d (i-s.u)) ||| pos (col d (i-s.v)) |||
      (if s.reads d i 2 then pos (col (parent d 2) (before i 2)) else 0) |||
      (if s.reads d i 3 then pos (col (parent d 3) (before i 3)) else 0)
    else if j = 1 then neg (col d i) ||| neg (col d (i-s.u))
    else if j = 2 then neg (col d i) ||| neg (col d (i-s.v))
    else if j = 3 ∧ s.reads d i 2 then neg (col d i) ||| neg (col (parent d 2) (before i 2))
    else if j = 4 ∧ s.reads d i 3 then neg (col d i) ||| neg (col (parent d 3) (before i 3))
    else top
  else top

def compare (i j : Nat) : Clause :=
  if 4 ≤ i ∧ i < 256 then
    match j with
    | 0 => neg (col 0 i) ||| neg (col 1 i) ||| neg (err i)
    | 1 => neg (col 0 i) ||| pos (col 1 i) ||| pos (err i)
    | 2 => pos (col 0 i) ||| neg (col 1 i) ||| pos (err i)
    | 3 => pos (col 0 i) ||| pos (col 1 i) ||| neg (err i)
    | 4 => if i ≤ 4+s.offset+s.width then someError i s.v else top
    | _ => top
  else top

def leaf (i : Nat) : Clause :=
  if i < s.width then neg (err (4+s.offset+i)) ||| pos (ge 0 i 1) else top

def combine (j q l r : Nat) : Clause :=
  if j < 7 ∧ (q+1)*2^(j+1) ≤ 128 ∧ l ≤ 2^j ∧ r ≤ 2^j ∧ 0 < l+r then
    (if 0 < l then neg (ge j (2*q) l) else 0) |||
    (if 0 < r then neg (ge j (2*q+1) r) else 0) |||
    pos (ge (j+1) q (l+r))
  else top

def input (k : Nat) : Clause :=
  let t := k-1
  if t < 65536 then s.play (t/2048) (t/8%256) (t%8)
  else if t < 131072 then s.compare (t/8%256) (t%8)
  else if t < 196608 then s.leaf (t%65536)
  else if t < 262144 then neg (ge s.depth 0 (s.width/2+1))
  else
    let m := t-262144
    combine (m/1048576) (m/16384%64) (m/128%128) (m%128)

end Spec

end IMark.Long.SplitCount
