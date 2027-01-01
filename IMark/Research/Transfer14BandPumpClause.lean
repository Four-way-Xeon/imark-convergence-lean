import IMark.Research.Transfer14FrontClause

/-!
# Backward propagation from a sparse pattern at half scale

The frame starts at X = 108h, so that every row used by the
recurrence has its origin divisible by six. The top row may be
an arbitrary prediction following the genuine division values.
The other rows are true play. We test a rise at any one of 108
successive steps of five or an incorrect starting bit at X+10
for an all-positive initial prediction.
-/

namespace IMark.Long.Train.Pump

open Rank.Transfer.Check

def Slot (u i : Nat) : Prop :=
  if u = 1 then i%15 = 6 ∨ i%15 = 9
  else i%15 = 2 ∨ i%15 = 3 ∨ i%15 = 8 ∨ i%15 = 12

instance (u i : Nat) : Decidable (Slot u i) := by unfold Slot; split <;> infer_instance

def p (r t : Nat) := 1+640*r+t
def tag (i : Nat) := 8001+i
def blocked := 8191

def gate (r t d : Nat) :=
  if t%d = 0 then p (if d = 2 then r+4 else r+1) (60-60/d+t/d)
  else blocked

def someTag : Nat → Clause
  | 0 => 0
  | i+1 => pos (tag i) ||| someTag i

def control (v i j : Nat) : Clause :=
  if j = 0 then neg blocked
  else if j = 1 then someTag 109
  else if j = 2 ∧ i ≤ 108 then neg (tag i) ||| pos (p 0 (70+5*i))
  else if j = 3 ∧ 0 < i ∧ i ≤ 108 then neg (tag i) ||| neg (p 0 (65+5*i))
  else if j = 4 ∧ i < v then neg (tag 0) ||| neg (p 0 (60+i))
  else top

def part (u v r i j : Nat) : Clause :=
  if r = 12 then control v i j
  else if r = 13 then
    if 45 ≤ i ∧ i ≤ 360 ∧ Slot u i then pos (p 4 i) else top
  else if r/4 < 2 ∧ r%4 < 3 ∧
      ((r = 0 ∧ 60+v ≤ i ∧ i ≤ 610) ∨ (0 < r ∧ 45 ≤ i ∧ i ≤ 360)) then
    Front.Local.nor (p r i) (p r (i-u)) (p r (i-v)) (gate r i 2) (gate r i 3) j
  else top

def input (u v t : Nat) := part u v ((t-1)/32768) (((t-1)/32)%1024) ((t-1)%32)

end IMark.Long.Train.Pump
