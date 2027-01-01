import IMark.Research.CascadeDefs

/-!
# Separated visits on a multiplicative interval

A common exponent constant C must work for every desired count,
spacing and sufficiently late interval. No asymptotic convention
or rounding of real logarithms is needed.
-/

namespace IMark.Long.Cascade

def Packed (P : Nat → Prop) (N k H : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < k → N ≤ f i ∧ f i < 3457*N ∧ P (f i)) ∧
    (∀ i j, i < j → j < k → f i+H ≤ f j ∨ f j+H ≤ f i)

def LogPacked (P : Nat → Prop) : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ k H N : Nat, 1 ≤ k → 1 ≤ H →
    H*3^(C*k) ≤ N → Packed P N k H

end IMark.Long.Cascade
