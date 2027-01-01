import IMark.Research.PhaseRate
import IMark.Research.GrowthRoughLimits
import IMark.Research.OutcomeTail

/-!
# Polylogarithmic outcome bounds

The length gauge is (1 + floor(log₂ N))^k, including at zero.
Shifting the logarithm by 6k makes the discount uniform even on
small intervals, without changing the order of the estimate.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity OutcomeLoss

variable {u v k m A N C : Nat} {H G f : Nat → Nat}

def polylog (k n : Nat) := (n.log2+1)^k

def shiftedLog (k n : Nat) := (n.log2+1+6*k)^k

theorem polylog_pos (k n : Nat) : 0 < polylog k n := Nat.pow_pos (by omega)

/-- Discrete reverse Bernoulli inequality, with natural-number subtraction. -/
private theorem bernoulli (h : 2*k ≤ m) : (m-2*k)*(m+2)^k ≤ m*m^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (m-2*(k+1))*(m+2) ≤ (m-2*k)*m := by
      rw [show m-2*k=m-2*(k+1)+2 by omega, Nat.mul_add,Nat.add_mul]
      omega
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ step) ?_
    rw [Nat.mul_comm (m-2*k),Nat.mul_assoc]
    exact Nat.mul_le_mul_left m (ih (by omega))

private theorem half (h : 6*k+1 ≤ m) : 2*(m+2)^k ≤ 3*m^k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
  rw [← Nat.mul_assoc,Nat.mul_left_comm m 3]
  have cut : m*2 ≤ 3*(m-2*k) := by omega
  refine Nat.le_trans (Nat.mul_le_mul_right _ cut) ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (bernoulli (by omega))

theorem log_upper {a j : Nat} (h : a < 2^(j+1)) : a.log2 ≤ j := by
  by_cases ha : a = 0
  · subst a; simp
  apply Classical.byContradiction
  intro no
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ a.log2 by omega)
  exact (Nat.not_le_of_lt h) (Nat.le_trans le (Nat.log2_self_le ha))

theorem shiftedDiscount (k : Nat) : Discount (shiftedLog k) 3 := by
  refine ⟨by decide,?_⟩
  intro d hd n
  have m : (d*n).log2 ≤ n.log2+2 := by
    apply log_upper
    rw [show n.log2+2+1=n.log2+1+2 by omega,Nat.pow_add]
    have := Nat.lt_log2_self (n := n)
    rcases hd with rfl|rfl <;> omega
  have h := Nat.pow_le_pow_left (show (d*n).log2+1+6*k ≤ n.log2+1+6*k+2 by omega) k
  have b := half (show 6*k+1 ≤ n.log2+1+6*k by omega)
  unfold shiftedLog
  rcases hd with rfl|rfl <;> omega

theorem shiftedLower (k n : Nat) : polylog k n ≤ 1*shiftedLog k n := by
  rw [Nat.one_mul]
  exact Nat.pow_le_pow_left (by omega) _

theorem shiftedUpper (k n : Nat) : shiftedLog k n ≤ (6*k+1)^k*polylog k n := by
  unfold polylog shiftedLog
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.succ_mul (6*k)]
  have := Nat.le_mul_of_pos_right (6*k) (show 0 < n.log2+1 by omega)
  omega

theorem Prefix.mono (p : Prefix f H) (h : ∀ n, H n ≤ C*G n) : Prefix f G := by
  obtain ⟨c,b⟩ := p
  refine ⟨c*C,fun n => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (b n) (Nat.mul_le_mul_left _ (h n))

theorem Uniform.mono (p : Uniform f H) (h : ∀ n, H n ≤ C*G n) : Uniform f G := by
  obtain ⟨c,b⟩ := p
  refine ⟨c*C,fun a n => ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans (b a n) (Nat.mul_le_mul_left _ (h n))

theorem uniform_polylog (g : Star u v) (k : Nat) :
    Uniform (deficit u v) (polylog k) ↔ Uniform (mismatch u v) (polylog k) := by
  have e := uniform_iff g (shiftedDiscount k)
  exact ⟨fun h => (e.mp (h.mono (shiftedLower k))).mono (shiftedUpper k),
    fun h => (e.mpr (h.mono (shiftedLower k))).mono (shiftedUpper k)⟩

theorem prefix_polylog (g : Star u v) (k : Nat) :
    Prefix (deficit u v) (polylog k) ↔ Prefix (mismatch u v) (polylog k) := by
  have e := prefix_iff g (shiftedDiscount k) (fun n => Nat.pow_pos (by omega))
  exact ⟨fun h => (e.mp (h.mono (shiftedLower k))).mono (shiftedUpper k),
    fun h => (e.mpr (h.mono (shiftedLower k))).mono (shiftedUpper k)⟩

def LossBound (u v : Nat) (H : Nat → Nat) := ∃ C, ∀ n, loss u v n ≤ C*H n

theorem loss_prefix (g : Star u v) (positive : ∀ n, 0 < H n) :
    LossBound u v H ↔ Prefix (deficit u v) H := by
  constructor
  · rintro ⟨c,b⟩
    refine ⟨c,fun n => ?_⟩
    have := deficit_upper g 0 n
    have := loss_eq g n
    have := b n
    omega
  rintro ⟨c,b⟩
  refine ⟨c+22,fun n => ?_⟩
  have := GrowthRough.deficit_lower g 0 n
  have := loss_eq g n
  have := b n
  rw [Nat.add_mul]
  have := positive n
  omega

/-- One count per prefix suffices to bound the number of individual errors. -/
theorem loss_polylog (g : Star u v) (k : Nat) :
    LossBound u v (polylog k) ↔ Prefix (mismatch u v) (polylog k) :=
  (loss_prefix g (polylog_pos k)).trans (prefix_polylog g k)

end IMark.Long.PhaseAverage
