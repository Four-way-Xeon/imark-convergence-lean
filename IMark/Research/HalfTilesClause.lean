import IMark.Research.TilesClause

/-!
# A local test of the half-scale projection

Let B be a multiple of 288. The premise consists of 62 consecutive
thirty-heap tiles starting at B+1260. The 48 middle tiles starting at
B+1440 project onto the 720 positions starting at B/2+720. A plan
lists disjoint pairs (allowing singleton pairs) in that projection.
Each pair must contain at least one zero. A compact inverse table
checks disjointness independently of the local proof.
-/

namespace IMark.Long.HalfTiles

open Rank.Transfer.Check Tiles

structure Plan where
  u : Nat
  v : Nat
  quota : Nat
  positions : Nat
  inverse : Nat

namespace Plan

variable (g : Plan)

def slot (i j : Nat) := (g.positions >>> (20*i+10*j)) % 1024
def owner (z : Nat) := (g.inverse >>> (10*z)) % 1024

structure Valid : Prop where
  row : Density.Row g.u g.v
  size : g.quota < 512
  check : ∀ i : Fin g.quota, ∀ j : Fin 2, g.slot i.val j.val < 720 ∧
    g.owner (g.slot i.val j.val) = i.val

def Active (d : Nat) : Prop := d ≤ 144 ∧ d ∣ 288
instance (d : Nat) : Decidable (Active d) := by unfold Active;infer_instance

def den (k : Nat) :=
  [3,4,6,8,9,12,16,18,24,32,36,48,72,96,144][k]?.getD 1

def tag (d : Nat) := [3,4,6,8,9,12,16,18,24,32,36,48,72,96,144].idxOf d

def loss (i : Nat) := 1+i

def bit (d i : Nat) :=
  if d = 1 then 1+512+i
  else if d = 2 then 1+4608+i
  else 1+6656+16*i+tag d

def capacity (d : Nat) := if d = 1 then 4096 else if d = 2 then 2048 else 1100

def need (d i e : Nat) : Prop := Active (d*e) ∧ e ∣ i
instance (d i e : Nat) : Decidable (need d i e) := by unfold need;infer_instance

def resolved (d i e : Nat) : Prop := Active (d*e) ∨ (d*e ∣ 288 ∧ ¬ e ∣ i)
instance (d i e : Nat) : Decidable (resolved d i e) := by unfold resolved;infer_instance

def play (d i j : Nat) : Clause :=
  if Active d ∧ 4 ≤ i ∧ i < capacity d then
    if j = 0 ∧ resolved d i 2 ∧ resolved d i 3 then
      pos (bit d i) ||| pos (bit d (i-g.u)) ||| pos (bit d (i-g.v)) |||
        (if need d i 2 then pos (bit (d*2) (i/2)) else 0) |||
        (if need d i 3 then pos (bit (d*3) (i/3)) else 0)
    else if j = 1 then neg (bit d i) ||| neg (bit d (i-g.u))
    else if j = 2 then neg (bit d i) ||| neg (bit d (i-g.v))
    else if j = 3 ∧ need d i 2 then neg (bit d i) ||| neg (bit (d*2) (i/2))
    else if j = 4 ∧ need d i 3 then neg (bit d i) ||| neg (bit (d*3) (i/3))
    else top
  else top

def expect (i : Nat) : Kind → Clause
  | .free => top
  | .present => pos (bit 1 i)
  | .absent => neg (bit 1 i)
  | .opposite d => pos (bit 1 i) ||| pos (bit 1 (i-d))

def miss (i j : Nat) := neg (loss i) ||| neg (bit 2 (720+g.slot i j))

def anyLoss : Nat → Clause
  | 0 => 0
  | i+1 => anyLoss i ||| pos (loss i)

def part (d n : Nat) : Clause :=
  if d < 145 then g.play d (n/8) (n%8)
  else if d = 145 ∧ n < 1860 then expect (1260+n) (kind g.u (n%30))
  else if d = 146 ∧ n/2 < g.quota then g.miss (n/2) (n%2)
  else anyLoss g.quota

def input (x : Nat) := g.part ((x-1)/32768) ((x-1)%32768)

end Plan
end IMark.Long.HalfTiles
