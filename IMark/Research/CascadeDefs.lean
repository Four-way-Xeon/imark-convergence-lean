import IMark.Research.TernaryWeight

/-!
# A quantitative choice between dyadic descent and many nearby centres

The index n in this file stands for the heap 5*n. Distances and
scale factors are measured before dividing by the factor d.
-/

namespace IMark.Long.Cascade

open Mantissa

def Near (a b r : Nat) : Prop := a ≤ b+r ∧ b ≤ a+r

def Back (P : Nat → Prop) (n B : Nat) : Prop :=
  ∃ i j y : Nat, 1 ≤ i ∧ 2^i*3^j ≤ B ∧ P y ∧ Near (2^i*3^j*y) n B

def Crowd (P : Nat → Prop) (n k B : Nat) : Prop :=
  ∃ a h : Nat, (a = 1 ∨ a = 2) ∧ 3^h ≤ B ∧ ∃ f : Nat → Nat,
    (∀ i, i < k → P (f i) ∧ Near (3^h*f i) (a*n) B) ∧
    (∀ i j, i < j → j < k → f i+100000000000000 ≤ f j)

def Branch (P : Nat → Prop) (C : Nat) : Prop :=
  ∀ n k : Nat, 1 ≤ k → 3^(C*k) ≤ n → P n →
    Back P n (3^(C*k)) ∨ Crowd P n k (3^(C*k))

end IMark.Long.Cascade
