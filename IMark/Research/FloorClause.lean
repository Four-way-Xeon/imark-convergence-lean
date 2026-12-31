import IMark.Research.Transfer14Check
import IMark.Research.Density

/-!
# Local premises for the lower density bounds

At a cut N divisible by 72, each score uses ten bits at positions
N/d − j. The desired comparison is

    108 + score N ≤ 5 * count u v N 72 + score (N+72).

The finite calculations test the recurrence between N−72 and N+71.
A division leaving the displayed rows may block a zero whenever the
arithmetic permits it. The scores proposed in the two game files
are checked by the resolution proofs.
-/

namespace IMark.Long.Floor

structure Diagram where
  u : Nat
  v : Nat
  useRow : Nat → Bool
  denominator : Nat → Nat
  distance : Nat → Nat
  table : Nat → Nat

def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => pack f i + if f i then 2^i else 0

namespace Diagram

variable (g : Diagram)

def digit (n i : Nat) : Bool :=
  decide (value g.u g.v (n/g.denominator i-g.distance i) = 0)

def score (n : Nat) := g.table (pack (g.digit n) 10)

def Active (d : Nat) : Prop := d ≤ 18 ∧ d ∣ 72 ∧ (d = 1 ∨ g.useRow d = true)
instance (d : Nat) : Decidable (g.Active d) := by unfold Active; infer_instance

structure Valid : Prop where
  row : Density.Row g.u g.v
  small : ∀ z, g.table z < 10
  probes : ∀ e : Fin 2, ∀ i : Fin 10,
    g.Active (g.denominator i.val) ∧
    g.distance i.val ≤ (144+72*e.val)/g.denominator i.val ∧
    (144+72*e.val)/g.denominator i.val < 256

def need (d i e : Nat) : Prop := g.Active (d*e) ∧ e ∣ i
instance (d i e : Nat) : Decidable (g.need d i e) := by unfold need; infer_instance

def resolved (d i e : Nat) : Prop := g.Active (d*e) ∨ (d*e ∣ 72 ∧ ¬ e ∣ i)
instance (d i e : Nat) : Decidable (g.resolved d i e) := by unfold resolved; infer_instance

open Rank.Transfer.Check

def bit (d i : Nat) := 1+256*d+i
def state (e x : Nat) := 1+16*e+x
def ge (n r : Nat) := 1+19*256+32*n+r

def play (d i j : Nat) : Clause :=
  if g.Active d ∧ 4 ≤ i ∧ i < 216 then
    if j = 0 ∧ g.resolved d i 2 ∧ g.resolved d i 3 then
      pos (bit d i) ||| pos (bit d (i-g.u)) ||| pos (bit d (i-g.v)) |||
        (if g.need d i 2 then pos (bit (d*2) (i/2)) else 0) |||
        (if g.need d i 3 then pos (bit (d*3) (i/3)) else 0)
    else if j = 1 then neg (bit d i) ||| neg (bit d (i-g.u))
    else if j = 2 then neg (bit d i) ||| neg (bit d (i-g.v))
    else if j = 3 ∧ g.need d i 2 then neg (bit d i) ||| neg (bit (d*2) (i/2))
    else if j = 4 ∧ g.need d i 3 then neg (bit d i) ||| neg (bit (d*3) (i/3))
    else top
  else top

def probe (e i : Nat) := bit (g.denominator i) ((144+72*e)/g.denominator i-g.distance i)

def differs (e x : Nat) : Nat → Clause
  | 0 => 0
  | i+1 => differs e x i ||| (if x.testBit i then neg (g.probe e i) else pos (g.probe e i))

def record (e x : Nat) : Clause :=
  g.differs e x 10 ||| pos (state e (g.table x))

def accumulate (n r j : Nat) : Clause :=
  if n < 72 ∧ r < 25 then
    if j = 0 then neg (ge n r) ||| pos (ge (n+1) r)
    else if r = 1 then neg (bit 1 (144+n)) ||| pos (ge (n+1) r)
    else neg (bit 1 (144+n)) ||| neg (ge n (r-1)) ||| pos (ge (n+1) r)
  else top

def comparison (x y : Nat) : Clause :=
  neg (state 0 x) ||| neg (state 1 y) ||| neg (ge 72 ((108+x-y+4)/5))

def part (k n : Nat) : Clause :=
  if k = 0 then g.play (n/4096) (n/16%256) (n%16)
  else if k = 1 then g.record (n/1024%2) (n%1024)
  else if k = 2 then accumulate (n/64) (n/2%32) (n%2)
  else if n/16%16 < 10 ∧ n%16 < 10 then comparison (n/16%16) (n%16)
  else top

def input (x : Nat) := g.part ((x-1)/131072) ((x-1)%131072)

end Diagram
end IMark.Long.Floor
