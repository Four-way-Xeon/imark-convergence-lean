import IMark.Research.RankTwo

/-!
# Backward search for a one-bit implication in the first starred game

Each 16-bit mask lists four-bit windows, with the most recent bit in
the low position. The first mask pulls a false observation backwards.
The second pulls a true observation backwards while discarding every
history whose final bit already forces the true target on its own.
The last two masks check the division sources at the correct speeds.
-/

namespace IMark.Long.Rank.Turns14.Check

def pick (b : Bool) : Nat := if b then 0xAAAA else 0x5555

def tabulate (f : Nat → Bool) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * tabulate f (j+1) k + (f j).toNat

def pull (b : Bool) (x : Nat) :=
  tabulate (fun i => x.testBit (step 1 4 b i)) 0 16

theorem tabulate_bit (f : Nat → Bool) (j : Nat) {k i : Nat} (hi : i < k) :
    (tabulate f j k).testBit i = f (j+i) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [tabulate]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases f j <;> simp [Nat.add_mod]
    | succ i =>
      rw [Nat.testBit_succ,Nat.mul_add_div (by decide : 0 < 2),
        show (f j).toNat / 2 = 0 by cases f j <;> decide,Nat.add_zero,
        ih (j+1) (by omega : i < k),show j+1+i = j+i.succ by omega]

theorem pull_bit {i : Nat} (hi : i < 16) (b : Bool) (x : Nat) :
    (pull b x).testBit i = x.testBit (step 1 4 b i) := by
  rw [pull,tabulate_bit _ _ hi,Nat.zero_add]

theorem pick_bit {i : Nat} (hi : i < 16) (b : Bool) :
    (pick b).testBit i = true ↔ i.testBit 0 = b := by
  have h : ∀ i : Fin 16, ∀ b : Bool,
      (pick b).testBit i.val = true ↔ i.val.testBit 0 = b := by
    unfold pick
    decide +kernel
  exact h ⟨i,hi⟩ b

def before (d r x : Nat) (b : Bool) :=
  let u := x &&& pick b
  if r%(2*d) = 0 ∨ r%(3*d) = 0 then pull false u ||| pull true u
  else pull false u

def parent (d r x : Nat) : List (Bool × Nat) :=
  if r%d = 0 then [(false,before d r x false),(true,before d r x true)]
  else [(false,x)]

def keep (p q : Nat) :=
  if p &&& pick true = 0 then q &&& pick false else q

def done (p q y z : Nat) := decide (p = 0 ∨ q = 0 ∨ y = 0 ∨ z = 0)

def check : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, p, q, y, z => done p q y z
  | k+1, w, r, p, q, y, z =>
    done p q y z ||
      (parent 2 r y).all fun a =>
      (parent 3 r z).all fun b =>
        let h := a.1 || b.1
        let i := pull h p
        let j := if w = 0 then pull h q else keep i (pull h q)
        check k (w-1) (r-1) i j a.2 b.2

/-- The remaining checks after this distance constrain only the
history before the proposed implication. -/
def reach (r : Nat) := if r = 9 then 55 else if r = 35 then 45 else 41

def root (r : Nat) := check 57 (reach r) (72+r) (pick false) (pick true) 0xFFFF 0xFFFF

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem exhaustive : ∀ r : Fin 36, root r.val = true := by decide +kernel

end IMark.Long.Rank.Turns14.Check
