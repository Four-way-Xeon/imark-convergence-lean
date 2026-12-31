import IMark.Research.GrowthHigh

/-!
# Endpoints of dyadic chains in the parity comparison

At the odd starts, errors descend along powers of three only.
At the upper ends, a block no longer than its first index has
bounded local cost even after compression by an arbitrary divisor.
Each endpoint contribution has a quadratic logarithmic bound.
-/

namespace IMark.Long.GrowthEnds

open Density PhaseDensity GrowthCost GrowthCloud
open Rank (Star Pointwise)

variable {u v n a d A B C N k m : Nat} {f : Nat → Nat}

def oddError (u v n : Nat) := if 2 ∣ n then 0 else error u v n

private theorem odd_cost (g : Star u v) (k n : Nat) (hn : 0 < n) :
    oddError u v n ≤ lift (3^k) (fun _ => 1) n +
      total (fun j => lift (3^j) (cost u v) n) 0 k := by
  unfold oddError
  by_cases even : 2 ∣ n
  · rw [ite_eq_left even]; omega
  rw [ite_eq_right even]
  have le := error_le u v n
  by_cases high : 3^k ∣ n
  · rw [lift,ite_eq_left high]; omega
  by_cases he : error u v n = 1
  · obtain ⟨i,j,m,eq,pos⟩ := origin g n hn he
    cases i with
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (2^i),Nat.mul_assoc,Nat.mul_assoc] at eq
      exact False.elim (even ⟨_,eq⟩)
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at eq
      have lt : j < k := Nat.lt_of_not_ge fun h =>
        high (Nat.dvd_trans (Nat.pow_dvd_pow _ h) ⟨m,eq⟩)
      have price := item (fun r => lift (3^r) (cost u v) n)
        (A := 0) (a := j) (N := k) (by omega) (by omega)
      have pd : 0 < 3^j := Nat.pow_pos (by decide)
      change lift (3^j) (cost u v) n ≤ _ at price
      rw [lift,ite_eq_left (show 3^j ∣ n from ⟨m,eq⟩),
        show n/3^j = m by rw [eq,Nat.mul_div_cancel_left _ pd]] at price
      omega
  omega

theorem odd_bound (g : Star u v) (bound : ∀ a, total (cost u v) (a+1) N ≤ C)
    (size : N ≤ 2^k) (A : Nat) :
    total (oddError u v) (A+1) N ≤ 1+k*C := by
  apply Nat.le_trans (mono (A := A+1) (N := N) fun n hn _ => odd_cost g k n (by omega))
  rw [add,swap (fun j => lift (3^j) (cost u v))]
  apply Nat.add_le_add
  · exact high_power (Nat.le_trans size (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
      (Nat.pow_pos (by decide)) A
  · exact upper fun _ _ _ => lift_le bound (Nat.pow_pos (by decide)) _

private theorem short_price (h : Rare f B C) (cap : ∀ n, f n ≤ 1)
    (size : N ≤ A+6) : total f A N ≤ 2*B+C+12 := by
  by_cases enough : B ≤ A ∧ 6 ≤ A
  · have bound := within f (Nat.le_refl A) (show A+N ≤ A+2*A by omega)
    have := h _ enough.1
    omega
  have bound := upper (f := f) (A := A) (N := N) (C := 1) fun n _ _ => cap n
  omega


private theorem short_divide (h : Rare f B C) (cap : ∀ n, f n ≤ 1)
    (hd : d = 2 ∨ d = 3) (size : N ≤ A+5) :
    total (fun n => f (n/d)) A N ≤ d*(2*B+C+12) := by
  have lo := Nat.mul_div_le A d
  have hi : A+N ≤ d*(A/d)+d*(A/d+6) := by rcases hd with rfl|rfl <;> omega
  apply Nat.le_trans (within _ lo hi)
  rw [divide_group _ hd]
  exact Nat.mul_le_mul_left d (short_price h cap (Nat.le_refl _))

private theorem short_all (h : Rare (mismatch u v) B C) (size : N ≤ A+5) :
    total (price u v) A N ≤ 6*(2*B+C+12) := by
  have cap (n : Nat) : mismatch u v n ≤ 1 := by unfold mismatch; split <;> decide
  unfold price
  rw [add,add]
  have := short_divide h cap (d := 2) (.inl rfl) size
  have := short_divide h cap (d := 3) (.inr rfl) size
  have := short_price h cap (N := N) (A := A) (by omega)
  omega

theorem short_cost (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C, ∀ A N, N ≤ A+1 → total (cost u v) (A+1) N ≤ C := by
  obtain ⟨B,C,r⟩ := (Stars.failure_iff_rare g).mp fail
  refine ⟨12*(2*B+C+12),?_⟩
  intro A N size
  rw [grouped]
  have a := short_all r (N := 5*N) (A := 5*A) (by omega)
  have b := short_all r (N := 5*N) (A := 5*A+5) (by omega)
  omega

/-- The short-interval hypothesis is preserved when passing to
the indices of the multiples of d in (A,A+N]. -/
theorem short_lift (bound : ∀ a n, n ≤ a+1 → total f (a+1) n ≤ C)
    (size : N ≤ A+1) (hd : 0 < d) : total (lift d f) (A+1) N ≤ C := by
  rw [lift_interval]
  apply bound
  have lt := Nat.lt_mul_div_succ A hd
  have cutoff : (A+N)/d < 2*(A/d+1) := by
    rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_assoc,Nat.mul_comm (A/d+1)]
    omega
  omega

theorem terminal_bound (g : Star u v)
    (bound : ∀ a n, n ≤ a+1 → total (cost u v) (a+1) n ≤ C)
    (size : N ≤ 2^k) (late : N ≤ A+1) :
    total (error u v) (A+1) N ≤ 2+k*(k*C) := by
  apply Nat.le_trans (mono (A := A+1) (N := N)
    (fun n hn _ => image_cost (error_le _ _) (origin g) k n (by omega)))
  rw [add,add]
  apply Nat.add_le_add
  · have a := high_power size (Nat.pow_pos (by decide : 0 < 2)) A
    have b := high_power (Nat.le_trans size (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
      (Nat.pow_pos (by decide)) A
    omega
  · unfold images
    rw [swap (fun i m => total (fun j => lift (2^i*3^j) (cost u v) m) 0 k)]
    apply upper
    intro i _ _
    rw [swap (fun j => lift (2^i*3^j) (cost u v))]
    exact upper fun _ _ _ => short_lift bound late
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

end IMark.Long.GrowthEnds
