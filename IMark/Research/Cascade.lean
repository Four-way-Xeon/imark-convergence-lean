import IMark.Research.CascadeBudget
import IMark.Research.CascadeShell
import IMark.Research.CascadeSquare
import IMark.Research.OutcomeSlope

/-!
# A log-square separation for both starred i-Mark games

Let L(N) = 2N + 7 - 5 times the number of losing heaps below N.
Pointwise convergence is equivalent to a fixed explicit lower
bound of order (log N)^2. In the other case L(N) has one of
the previously established integer slopes in the ternary scale.
No assumption on finite-state recognition is used.
-/

namespace IMark.Long.Cascade

open Mantissa OutcomeLoss Rank Density

variable {u v k H N : Nat}

def shellCost (u : Nat) := if u = 1 then 875 else 1721
def cost (u : Nat) := shellCost u + 28

theorem packed (g : Star u v) (p : Pointwise u v)
    (k H N : Nat) (hk : 1 ≤ k) (hh : 1 ≤ H) (hn : H*3^(shellCost u*k) ≤ N) :
    Packed (extra u v) N k H := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact shell (.inl ⟨rfl,rfl⟩) supply14 p k H N hk hh hn
  exact shell (.inr ⟨rfl,rfl⟩) supply23 p k H N hk hh hn

theorem pointwise_iff_packed (g : Star u v) :
    Pointwise u v ↔ LogPacked (extra u v) := by
  refine ⟨fun p => ⟨shellCost u,?_,packed g p⟩,pointwise_of_packed g⟩
  unfold shellCost
  split <;> omega

/-- This bound is valid for every prefix at or above the threshold,
including prefixes ending between successive powers of three. -/
theorem prefix_lower (g : Star u v) (p : Pointwise u v) (hk : 1 ≤ k)
    (hn : 3^(cost u*k) ≤ N) : k*k + 5*count u v 0 N ≤ 2*N+7 :=
  loss_with g _ (packed g p) k N hk hn

theorem prefix14 (p : Pointwise 1 4) (hk : 1 ≤ k) (hn : 3^(903*k) ≤ N) :
    k*k + 5*count 1 4 0 N ≤ 2*N+7 :=
  prefix_lower (.inl ⟨rfl,rfl⟩) p hk hn

theorem prefix23 (p : Pointwise 2 3) (hk : 1 ≤ k) (hn : 3^(1749*k) ≤ N) :
    k*k + 5*count 2 3 0 N ≤ 2*N+7 :=
  prefix_lower (.inr ⟨rfl,rfl⟩) p hk hn

/-- A much weaker lower bound along some sequence of prefixes
already rules out every finite logarithmic slope. -/
def Peaks (u v : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ ∀ K : Nat, ∃ k N : Nat, K ≤ k ∧ N ≤ 3^(d*k) ∧ k*k ≤ loss u v N

private theorem of_peaks (g : Star u v) (high : Peaks u v) : Pointwise u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,_,C,linear⟩ := linear_of_failure g no
  obtain ⟨d,_,arbitrarily⟩ := high
  obtain ⟨k,N,hk,le,h⟩ := arbitrarily (p*d+C+8)
  have order : 3^(d*k) < 3^(d*k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have up := (linear _ _ (Nat.le_refl _) order).1
  have budget := compare g le
  have t := Nat.mul_le_mul_right k (show p*d+1 ≤ k by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at t
  omega

theorem pointwise_iff_square (g : Star u v) :
    Pointwise u v ↔ ∀ k N : Nat, 1 ≤ k → 3^(cost u*k) ≤ N →
      k*k + 5*count u v 0 N ≤ 2*N+7 := by
  refine ⟨fun p _ _ => prefix_lower g p,fun h => of_peaks g ?_⟩
  refine ⟨cost u,by unfold cost;omega,?_⟩
  intro K
  refine ⟨K+1,3^(cost u*(K+1)),by omega,Nat.le_refl _,?_⟩
  have := h (K+1) _ (by omega) (Nat.le_refl _)
  unfold loss
  omega

theorem pointwise_iff_peaks (g : Star u v) : Pointwise u v ↔ Peaks u v := by
  refine ⟨fun p => ⟨cost u,by unfold cost;omega,?_⟩,of_peaks g⟩
  intro K
  have := prefix_lower (k := K+1) g p (by omega) (Nat.le_refl _)
  refine ⟨K+1,3^(cost u*(K+1)),by omega,Nat.le_refl _,?_⟩
  unfold loss
  omega

theorem dichotomy (g : Star u v) :
    ((∃ p, Allowed u p ∧ Linear u v p) ∧ ¬Pointwise u v) ∨
      (Pointwise u v ∧ ∀ k N : Nat, 1 ≤ k → 3^(cost u*k) ≤ N →
        k*k + 5*count u v 0 N ≤ 2*N+7) := by
  by_cases h : Pointwise u v
  · exact .inr ⟨h,(pointwise_iff_square g).mp h⟩
  exact .inl ⟨linear_of_failure g h,h⟩

end IMark.Long.Cascade
