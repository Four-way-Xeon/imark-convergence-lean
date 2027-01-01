import IMark.Research.Edge23

/-!
# Arithmetic of a one-sided transition

For shortness W(n) denotes the weight at n−5. A pair of losing
left neighbours at n and n/2 propagates through exact thirds.
The two separate residue tests exclude both nonzero classes modulo
three. This gives an exponential cost for a transition at a heap
of limited ternary divisibility. Exact divisibility by four gives
an additional alternating sequence of actual outcomes.
-/

namespace IMark.Long.Edge23

open OffsetGrid

variable {n k i j : Nat}

theorem double_le (n : Nat) : W (2*n) ≤ 2*W n+2 := by
  unfold W
  by_cases h : 0 < weight 2 3 (2*n-5)
  · rw [weight_eq (weight_pos.mp h),show half (2*n-5) = n-5 by unfold half;omega]
    omega
  omega

theorem triple_le (n : Nat) : W (3*n) ≤ 3*W n+3 := by
  unfold W
  by_cases h : 0 < weight 2 3 (3*n-5)
  · rw [weight_eq (weight_pos.mp h),show third (3*n-5) = n-5 by unfold third;omega]
    omega
  omega

theorem smooth_le (n i j : Nat) :
    W (2^i*(3^j*n))+2 ≤ 2^i*(3^j*(W n+2)) := by
  induction i with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
      have := triple_le (3^j*n)
      omega
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    have := double_le (2^i*(3^j*n))
    omega

theorem half_weight (hw : 73 ≤ W n) (even : 2 ∣ n) : 36 ≤ W (n/2) := by
  have h := double_le (n/2)
  rw [Nat.mul_div_cancel' even] at h
  omega

theorem third_weight (m : 3 ∣ n) : 2*W n+1 ≤ 3*(2*W (n/3)+1)+4 := by
  have h := triple_le (n/3)
  rw [Nat.mul_div_cancel' m] at h
  omega

/-- After one exact third the same odd threshold suffices at
the next level. The rounding is used in the final inequality. -/
theorem descend (m : 3 ∣ n) (hw : 147*3^(k+1) ≤ 2*W n+1) :
    147*3^k ≤ 2*W (n/3)+1 := by
  have par : 3^k%2 = 1 := by rw [Nat.pow_mod];simp
  have := third_weight m
  rw [Nat.pow_succ] at hw
  omega

theorem enough (hw : 147*3^k ≤ 2*W n+1) : 73 ≤ W n := by
  have := Nat.pow_pos (n := k) (by decide : 0 < 3)
  omega

theorem Pair.step (p : Pair n) (hw : 73 ≤ W n) : 3 ∣ n ∧ Pair (n/3) := by
  have e := p.even
  have r₁ := residue (by omega : 36 ≤ W n) (by omega) p.first
  have w₂ := half_weight hw (by omega)
  have r₂ := residue w₂ (by omega) p.second
  have h : 12 ∣ n := by omega
  refine ⟨by omega,by omega,(left (by omega : 36 ≤ W n) (by omega)).mp p.first,?_⟩
  rw [show n/3/2 = n/2/3 by omega]
  exact (left w₂ (by omega)).mp p.second

theorem Pair.tower (p : Pair n) (hw : 147*3^k ≤ 2*W n+1) :
    3^(k+1) ∣ n ∧ Pair (n/3^(k+1)) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_one]
    exact p.step (enough hw)
  | succ k ih =>
    obtain ⟨m,q⟩ := p.step (enough hw)
    obtain ⟨d,h⟩ := ih q (descend m hw)
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
    exact ⟨by rw [← Nat.mul_div_cancel' m]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) d,h⟩

theorem tower (z : Z n) (hw : 147*3^k ≤ 2*W n+1) :
    4*3^(k+1) ∣ n ∧ Pair (n/3^(k+1)) := by
  have p := ((centre (Nat.le_trans (by decide : 36 ≤ 73) (enough hw))).mp z).1
  obtain ⟨d,h⟩ := p.tower hw
  exact ⟨((by decide : Nat.Coprime 4 3).pow_right _).mul_dvd_of_dvd_of_dvd p.even d,h⟩

theorem limit (z : Z n) (off : ¬ 3^(k+1) ∣ n) : W n+2 ≤ 75*3^k := by
  have small : 2*W n+1 < 147*3^k := by
    apply Nat.lt_of_not_ge
    intro e
    exact off (Nat.dvd_trans (Nat.dvd_mul_left _ 4) (tower z e).1)
  have := Nat.pow_pos (n := k) (by decide : 0 < 3)
  omega

/-- At the bottom of a pair of dyadic rows, the half cannot
be losing. The third consequently gives the opposite outcome. -/
theorem Pair.flip (p : Pair n) (hw : 73 ≤ W n) (off : ¬8 ∣ n) :
    Z n ↔ ¬ Z (n/3) := by
  have e := p.even
  have m := (p.step hw).1
  have h₂ : ¬ Z (n/2) := by
    intro z
    have := multiple (half_weight hw (by omega)) z
    omega
  rw [centre (by omega : 36 ≤ W n)]
  exact ⟨fun h => h.2.2.2,fun x => ⟨p,m,h₂,x⟩⟩

theorem Pair.alternate (p : Pair n) (hw : 147*3^k ≤ 2*W n+1)
    (off : ¬8 ∣ n) (hi : i ≤ k) : Z (n/3^i) ↔ ¬ Z (n/3^(i+1)) := by
  induction i generalizing n k with
  | zero => simpa using p.flip (enough hw) off
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨m,q⟩ := p.step (enough hw)
      have step := ih q (descend m hw) (by omega) (by omega)
      simpa only [Nat.div_div_eq_div_mul,← Nat.pow_succ'] using step

end IMark.Long.Edge23
