import IMark.Research.PhaseTwoScales

/-!
# Exact growth orders for prefix and shell statistics

All bounds use a constant independent of the heap. Neither direction
requires assuming a convergence answer or an upper growth bound in
advance. Upper and lower exponents may also be specified separately.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud OutcomeLoss

variable {u v k C : Nat} {f : Nat → Nat}

def Upper (f : Nat → Nat) (k : Nat) := ∃ C, ∀ n, f n ≤ C*polylog k n

def ExactOrder (f : Nat → Nat) (k : Nat) := Upper f k ∧ Lower f k

theorem wide_iff_shell (f : Nat → Nat) (k : Nat) :
    Upper (wide f) k ↔ Shell f (polylog k) := by
  constructor
  · rintro ⟨c,b⟩
    exact ⟨c,fun n => Nat.le_trans (within f (A := n) (N := 3456*n)
      (a := n) (n := 2*n) (by omega) (by omega)) (b n)⟩
  rintro ⟨c,b⟩
  refine ⟨8*(c*14^k),fun n => ?_⟩
  have cover (j : Nat) (hj : j ≤ 8) :
      total f n (3^j*n-n) ≤ j*(c*14^k*polylog k n) := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      let m := 3^j*n
      have start : n ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      have cost : polylog k m ≤ 14^k*polylog k n := by
        have cap : m < 2^(n.log2+13+1) := by
          rw [show n.log2+13+1=n.log2+1+13 by omega,Nat.pow_add,Nat.mul_comm]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul_right _ (Nat.le_trans
              (Nat.pow_le_pow_right (by decide) (by omega : j ≤ 8)) (by decide : 3^8 ≤ 2^13)))
            (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide)))
        have := log_upper cap
        unfold polylog
        rw [← Nat.mul_pow]
        apply Nat.pow_le_pow_left; omega
      have here := Nat.le_trans (b m) (Nat.mul_le_mul_left c cost)
      rw [Nat.pow_succ',Nat.mul_assoc,show 3*m-n=m-n+2*m by omega,total_add,
        Nat.add_sub_of_le start,Nat.succ_mul j]
      rw [← Nat.mul_assoc c] at here
      exact Nat.add_le_add (ih (by omega)) here
  rw [Nat.mul_assoc 8]
  exact Nat.le_trans (within f (Nat.le_refl _) (by omega)) (cover 8 (by decide))

theorem upper_loss_iff_wide (g : Star u v) (k : Nat) :
    Upper (loss u v) (k+1) ↔ Upper (wide (excess u v)) k :=
  (loss_iff_excess_shell g k).trans (wide_iff_shell _ _).symm

/-- Transfer two-sided bounds with possibly unequal log exponents. -/
theorem bounds_iff_wide (g : Star u v) (a b : Nat) :
    (Upper (loss u v) (a+1) ∧ Lower (loss u v) (b+1)) ↔
      (Upper (wide (excess u v)) a ∧ Lower (wide (excess u v)) b) := by
  have up := upper_loss_iff_wide g a
  constructor
  · rintro ⟨lim,h⟩
    exact ⟨up.mp lim,(lower_loss_iff_wide g (p := a+1) lim b).mp h⟩
  rintro ⟨lim,h⟩
  have back := up.mpr lim
  exact ⟨back,(lower_loss_iff_wide g (p := a+1) back b).mpr h⟩

/-- Prefix shortfall of order log^(k+1) is equivalent to order log^k
extra zeros on every sufficiently large [n,3457n). -/
theorem exact_iff_wide (g : Star u v) (k : Nat) :
    ExactOrder (loss u v) (k+1) ↔ ExactOrder (wide (excess u v)) k :=
  bounds_iff_wide g k k

theorem exact_iff_errors (g : Star u v) (k : Nat) :
    ExactOrder (loss u v) (k+1) ↔ ExactOrder (total (mismatch u v) 0) (k+1) := by
  have up := loss_polylog g (k+1)
  constructor
  · rintro ⟨lim,h⟩
    exact ⟨up.mp lim,lower_errors_of_loss g h⟩
  rintro ⟨lim,h⟩
  have back := up.mpr lim
  exact ⟨back,(lower_loss_iff g back k).mpr h⟩

theorem exact_iff_excess (g : Star u v) (k : Nat) :
    ExactOrder (loss u v) (k+1) ↔ ExactOrder (total (excess u v) 0) (k+1) := by
  rw [exact_iff_wide g k]
  exact and_congr ((wide_iff_shell _ _).trans
    ((shell_iff_excess g k).symm.trans (shell_iff_prefix g k)))
    (lower_excess_iff_wide g k).symm

theorem exact_iff_wide_errors (g : Star u v) (k : Nat) :
    ExactOrder (loss u v) (k+1) ↔ ExactOrder (wide (mismatch u v)) k := by
  rw [exact_iff_errors g k]
  exact and_congr ((loss_polylog g (k+1)).symm.trans
    ((loss_iff_shell g k).trans (wide_iff_shell _ _).symm)) (lower_iff_wide_mismatch g k)

end IMark.Long.PhaseAverage
