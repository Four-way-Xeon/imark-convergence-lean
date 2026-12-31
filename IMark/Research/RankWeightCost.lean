import IMark.Research.RankSmooth
import IMark.Research.OffsetGrid

/-!
# Quantitative bounds on the weight of a projection tree

A true zero at m limits the weight at d·m + 5t. The cost of each
division is one, and each residual shift contributes linearly.
Doing some divisions by three at the end of the path gives a sharper
estimate, used when there is a last zero on the multiples of five.
-/

namespace IMark.Long.OffsetGrid

variable {u v m n k d t L : Nat}

private theorem upper_three (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hz : value u v m = 0) (he : 3^k*m + t*5 = n) :
    2*weight u v n + 1 ≤ 3^k + 2*t := by
  induction k generalizing n t with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul] at he
    rw [Nat.pow_zero]
    by_cases h : t < weight u v n
    · exact False.elim (excludes hu hv h5 n m t he h hz)
    omega
  | succ k ih =>
    by_cases h : 0 < weight u v n
    · rw [Nat.pow_succ, Nat.mul_comm (3^k), Nat.mul_assoc] at he
      obtain ⟨ha,hb⟩ := third_shift he (Nat.dvd_mul_right 3 _)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at ha
      have := ih ha
      rw [weight_eq (weight_pos.mp h), Nat.pow_succ]
      omega
    have := Nat.pow_pos (n := k+1) (by decide : 0 < 3)
    omega

/-- Follow the factors of d first, and then k more divisions by three. -/
theorem factor_cost (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hz : value u v m = 0) (hd : Factor d) (he : d*(3^k*m) + t*5 = n) :
    2*weight u v n + 2 ≤ d*(3^k+1) + 2*t := by
  induction hd generalizing n t with
  | one =>
    rw [Nat.one_mul] at he ⊢
    have := upper_three hu hv h5 hz he
    omega
  | @two d hd ih =>
    by_cases h : 0 < weight u v n
    · rw [Nat.mul_assoc] at he
      obtain ⟨ha,hb⟩ := half_shift he (Nat.dvd_mul_right 2 _)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at ha
      have := ih ha
      rw [weight_eq (weight_pos.mp h), Nat.mul_assoc]
      omega
    have := hd.pos
    rw [Nat.mul_succ]
    omega
  | @three d hd ih =>
    by_cases h : 0 < weight u v n
    · rw [Nat.mul_assoc] at he
      obtain ⟨ha,hb⟩ := third_shift he (Nat.dvd_mul_right 3 _)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at ha
      have := ih ha
      rw [weight_eq (weight_pos.mp h), Nat.mul_assoc]
      omega
    have := hd.pos
    rw [Nat.mul_succ]
    omega

theorem factor_bound (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hz : value u v m = 0) (hd : Factor d) (he : d*m + t*5 = n) :
    weight u v n + 1 ≤ d+t := by
  have h := factor_cost hu hv h5 hz hd (n := n) (t := t) (k := 0) (by simpa using he)
  rw [Nat.pow_zero] at h
  omega

private theorem lift_lower (hL : 5 ≤ L) (h : m ≤ (2*k+1)*L) (ht : d ≤ 3) :
    d*m+5*t ≤ (2*(1+d*k+t)+1)*L := by
  have a := Nat.mul_le_mul_left d h
  have b := Nat.mul_le_mul_right t hL
  rw [← Nat.mul_assoc, Nat.mul_succ, Nat.mul_left_comm d 2] at a
  calc
    _ ≤ (2*(d*k)+d)*L + L*t := Nat.add_le_add a b
    _ = (2*(d*k)+d+t)*L := by rw [Nat.add_mul (2*(d*k)+d), Nat.mul_comm t L]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- If all true zeros divisible by five are at most L, then the weight
at every multiple of five is bounded below by a linear function. -/
theorem tail_lower (hL : 5 ≤ L) (h : ∀ m, 5 ∣ m → value u v m = 0 → m ≤ L)
    (hn : 5 ∣ n) : n ≤ (2*weight u v n + 1)*L := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : value u v n = 0
    · exact Nat.le_trans (h n hn hz) (Nat.le_mul_of_pos_left L (by omega))
    by_cases hs : n ≤ 15
    · have := weight_pos.mpr hz
      have h' := Nat.mul_le_mul (show 3 ≤ 2*weight u v n + 1 by omega) hL
      omega
    rw [weight_eq hz, Nat.min_def]
    split
    · have ha := ih (half n) (half_lt (by omega)) (by unfold half; omega)
      have hl := lift_lower (d := 2) (t := n%2) hL ha (by decide)
      rwa [show 2*half n + 5*(n%2) = n by unfold half; omega, Nat.add_assoc] at hl
    · have ha := ih (third n) (third_lt (by omega)) (by unfold third; omega)
      have hl := lift_lower (d := 3) (t := (2*n)%3) hL ha (by decide)
      rwa [show 3*third n + 5*((2*n)%3) = n by unfold third; omega, Nat.add_assoc] at hl

end IMark.Long.OffsetGrid
