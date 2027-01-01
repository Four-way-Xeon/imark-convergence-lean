import IMark.Research.FifthStairRun

/-!
# Boundary maps for the exact staircase

The two ends of every plateau are tested separately. Upper bounds
apply to every raw memory. Lower bounds use explicit legal seeds.
-/

namespace IMark.Driven.Fifth.Stair

def raw (t : Kind) (z : Nat) : Raw t :=
  ⟨z%count t,Nat.mod_lt _ (game t 0).memories_pos⟩

def afterOne (t : Kind) (x : Raw t) := Nat.repeat (plain t) (d t 0-1) x

def six := [0,1,2,0,1,2]

def many (b c : Bool) := if b then [0,2,(if c then 2 else 1),1,0,0,2,1,3,0,0]
  else [0,1,1,2,0,3,1,1]

def mult (b : Bool) := if b then 11 else 8

def rise14 (t : Kind) (b : Bool) (x : Raw t) :=
  stop t b 4 (prior t six 6 0 (plain t (plain t x)))

def far14 (t : Kind) (b : Bool) (x : Raw t) :=
  stop t (!b) 0 (passage t b (prior t six 6 0 (plain t x)))

def early14 (t : Kind) (b : Bool) (x : Raw t) :=
  stop t (!b) 1 (passage t b (prior t six 6 1 x))

def late14 (t : Kind) (b : Bool) (x : Raw t) :=
  stop t (!b) 3 (passage t b (prior t six 6 2 (afterOne t x)))

def early23 (t : Kind) (b c : Bool) (x : Raw t) :=
  stop t (!b) 3 (passage t b (prior t (many b c) (mult b) 0 x))

def late23 (t : Kind) (b c : Bool) (x : Raw t) :=
  stop t (!(!b)) 2 (passage t (!b) (passage t b
    (prior t (many b c) (mult b) 1 (afterOne t x))))

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem periodic : ∀ t : Kind, small t=false → ∀ x : Raw t,
    Nat.repeat (plain t) 5 (afterOne t x)=afterOne t x := by decide +kernel

theorem after_ok (t : Kind) (k : Nat) (x : Raw t) :
    Nat.repeat (plain t) (d t k-1) x=afterOne t x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases h : small t with
    | true => rw [show d t (k+1)=d t k by simp [d,h],ih]
    | false =>
      rw [show d t (k+1)-1=d t k-1+5 by simp [d,h];omega]
      change Nat.repeat (plain t) 5 (Nat.repeat (plain t) (d t k-1) x)=_
      rw [ih,periodic t h]

theorem rise14_ok : ∀ t : Kind, u t=1 → ∀ b : Bool, ∀ x : Raw t,
    rise14 t b x=raw t 17 := by decide +kernel

theorem early14_ok : ∀ t : Kind, u t=1 → ∀ b : Bool, ∀ x : Raw t,
    early14 t b x=raw t 24 := by decide +kernel

theorem low14_ok : ∀ t : Kind, u t=1 → ∀ b : Bool,
    SmallSeed t (raw t 0) ∧ SmallSeed t (raw t 1) ∧ SmallSeed t (raw t 69) ∧
    far14 t b (raw t 0)≠far14 t b (raw t 1) ∧
    late14 t b (raw t 0)≠late14 t b (raw t 69) := by decide +kernel

theorem early23_ok : ∀ t : Kind, u t=2 → ∀ b c : Bool, ∀ x : Raw t,
    early23 t b c x=raw t (if b then 20 else 1) := by decide +kernel

theorem low23_ok : ∀ t : Kind, u t=2 → ∀ b c : Bool,
    SmallSeed t (raw t 0) ∧ SmallSeed t (raw t 1) ∧
    late23 t b c (raw t 0)≠late23 t b c (raw t 1) := by decide +kernel

end IMark.Driven.Fifth.Stair
