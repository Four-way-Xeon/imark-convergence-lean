import IMark.Research.Edge14
import IMark.Research.Multiples

/-!
# Alternation down exact thirds in the first game

Starting at a losing centre with weight W(n) = w(n−5) satisfying
125·3^k < W(n)+2, the weights at n, n/3, …, n/3^k are exactly
0, 1, 0, 1, … . All k+1 divisions by three are exact.
-/

namespace IMark.Long.Edge14

open OffsetGrid Multiples

variable {n i j k : Nat}

theorem double_le (n : Nat) : W (2*n) ≤ 2*W n+2 := by
  unfold W
  by_cases h : 0 < weight 1 4 (2*n-5)
  · rw [weight_eq (weight_pos.mp h),show half (2*n-5) = n-5 by unfold half;omega]
    omega
  omega

theorem triple_le (n : Nat) : W (3*n) ≤ 3*W n+3 := by
  unfold W
  by_cases h : 0 < weight 1 4 (3*n-5)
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

theorem enough (hw : 125*3^k < W n+2) : 124 ≤ W n := by
  have := Nat.pow_pos (n := k) (by decide : 0 < 3)
  omega

theorem descend (dv : 3 ∣ n) (hw : 125*3^(k+1) < W n+2) :
    125*3^k < W (n/3)+2 := by
  have le := triple_le (n/3)
  rw [Nat.mul_div_cancel' dv] at le
  rw [Nat.pow_succ] at hw
  omega

theorem Signal.tower (p : Signal n) (hw : 125*3^k < W n+2) :
    3^(k+1) ∣ n ∧ Signal (n/3^(k+1)) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_one]
    exact p.third (enough hw)
  | succ k ih =>
    obtain ⟨m,q⟩ := p.third (enough hw)
    obtain ⟨d,h⟩ := ih q (descend m hw)
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
    exact ⟨by rw [← Nat.mul_div_cancel' m]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) d,h⟩

theorem tower (z : Z n) (hw : 125*3^k < W n+2) :
    ¬8 ∣ n ∧ 3^(k+1) ∣ n ∧ Signal (n/3^(k+1)) := by
  have p := signal (enough hw) z
  exact ⟨p.off (enough hw),p.tower hw⟩

theorem limit (z : Z n) (off : ¬3^(k+1) ∣ n) : W n+2 ≤ 125*3^k :=
  Nat.le_of_not_gt fun h => off (tower z h).2.1

theorem Signal.rows (p : Signal n) (hw : 125*3^k < W n+2) (le : j ≤ k) :
    Signal (n/3^j) ∧ 124 ≤ W (n/3^j) := by
  induction j generalizing n k with
  | zero => simpa using And.intro p (enough hw)
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨m,q⟩ := p.third (enough hw)
      have step := ih q (descend m hw) (by omega)
      simpa only [Nat.div_div_eq_div_mul,← Nat.pow_succ'] using step

theorem alternating (z : Z n) (hw : 125*3^k < W n+2) (le : j ≤ k+1) :
    Z (n/3^j) ↔ j%2 = 0 := by
  induction j with
  | zero => simpa using z
  | succ j ih =>
    obtain ⟨q,h⟩ := (signal (enough hw) z).rows hw (by omega : j ≤ k)
    have old := ih (by omega)
    rw [q.flip h,Nat.div_div_eq_div_mul,← Nat.pow_succ] at old
    by_cases e : j%2 = 0
    · exact iff_of_false (old.mpr e) (by omega)
    exact iff_of_true (Classical.byContradiction fun no => e (old.mp no)) (by omega)

/-- The zero/nonzero alternation determines the exact weight. -/
theorem binary (z : Z n) (hw : 125*3^k < W n+2) (le : j ≤ k) :
    weight 1 4 (n/3^j) = j%2 := by
  by_cases even : j%2 = 0
  · have no : ¬0 < weight 1 4 (n/3^j) :=
      fun pos => weight_pos.mp pos ((alternating z hw (by omega : j ≤ k+1)).mpr even)
    omega
  have pos := weight_pos.mpr (fun hit => even ((alternating z hw (by omega : j ≤ k+1)).mp hit))
  obtain ⟨q,h⟩ := (signal (enough hw) z).rows hw le
  have div := (q.third h).1
  have hit := (alternating z hw (by omega : j+1 ≤ k+1)).mpr (by omega)
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at hit
  have up := entry_bound hit 0 1
  rw [Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.mul_div_cancel' div] at up
  omega

end IMark.Long.Edge14
