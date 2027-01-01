import IMark.Research.CascadeCollect
import IMark.Research.Cascade14
import IMark.Research.Cascade23Quadratic

/-!
# Converting the two polynomial local bounds to exponential budgets

We need k+1 points at the k-th threshold, so the smallest case
already has two points. The inequality k+1 ≤ 2·3^(k-1) absorbs
the polynomial cost in both games.
-/

namespace IMark.Long.Cascade

open Mantissa

private theorem room (k : Nat) : k+2 ≤ 2*3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem supply14 : Supply (center 1 4) 45 := by
  intro n k hk big hit
  apply branch14_linear (by omega) _ big hit
  cases k with
  | zero => omega
  | succ k =>
    have h := Nat.mul_le_mul_left 500000000000000000000 (room k)
    rw [← Nat.mul_assoc] at h
    refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _
      (by decide +kernel : 500000000000000000000*2 ≤ 3^45)) ?_)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem supply23 : Supply (center 2 3) 92 := by
  intro n k hk big hit
  apply branch23_quadratic (by omega) _ big hit
  cases k with
  | zero => omega
  | succ k =>
    have h := Nat.mul_le_mul_left (19683*200000000000000) (room k)
    rw [← Nat.mul_assoc] at h
    have b := Nat.mul_le_mul_left 1000000 (Nat.pow_le_pow_left h 2)
    rw [Nat.mul_pow (19683*200000000000000*2) (3^k),← Nat.mul_assoc 1000000] at b
    refine Nat.le_trans b (Nat.le_trans (Nat.mul_le_mul_right _
      (by decide +kernel : 1000000*(19683*200000000000000*2)^2 ≤ 3^92)) ?_)
    rw [← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end IMark.Long.Cascade
