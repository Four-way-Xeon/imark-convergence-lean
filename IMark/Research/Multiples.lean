import IMark.Research.OffsetGrid

/-!
# Gaps in the multiplicative closure of the true zero set

Close the zero set under doubling and tripling, without imposing any
depth cutoff. This set has arbitrarily long gaps on step-five progressions
exactly when it misses a positive multiple of every power of six.

Both formulations are equivalent to the deep-grid condition. Neither
condition is asserted to hold for a particular game.
-/

namespace IMark.Long.Multiples

open OffsetGrid Tracks

variable {u v n m t k a b c x : Nat}

def Marked (u v n : Nat) : Prop :=
  ∃ a b x, n = 2^a * (3^b * x) ∧ value u v x = 0

/-- No power of six has all its positive multiples marked. -/
def Misses (u v : Nat) : Prop :=
  ∀ k, ∃ n, 0 < n ∧ 6^k ∣ n ∧ ¬ Marked u v n

/-- The end of each progression may depend on its length. -/
def Gaps (u v : Nat) : Prop :=
  ∀ L, ∃ n, 5*L < n ∧ ∀ t, t ≤ L → ¬ Marked u v (n - 5*t)

private theorem lifted (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hab : a+b ≤ k) (he : 2^a * (3^b * x) + t*5 = n)
    (hw : t + budget k < weight u v n) : value u v x ≠ 0 := by
  induction k generalizing n a b t with
  | zero =>
    simp only [show a = 0 by omega, show b = 0 by omega, Nat.pow_zero, Nat.one_mul] at he
    exact excludes hu hv h5 n x t he (by omega)
  | succ k ih =>
    have hn := weight_pos.mp (show 0 < weight u v n by omega)
    cases a with
    | succ a =>
      rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at he
      obtain ⟨he', ht⟩ := half_shift he (by omega)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he'
      rw [weight_eq hn, budget] at hw
      exact ih (by omega) he' (by omega)
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at he
      cases b with
      | zero =>
        rw [Nat.pow_zero, Nat.one_mul] at he
        exact excludes hu hv h5 n x t he (by omega)
      | succ b =>
        rw [Nat.pow_succ, Nat.mul_comm (3^b) 3, Nat.mul_assoc] at he
        obtain ⟨he', ht⟩ := third_shift he (by omega)
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at he'
        rw [weight_eq hn, budget] at hw
        apply ih (a := 0) (b := b) (t := t/3) (n := third n) (by omega)
        · simpa using he'
        · omega

private theorem large_at_multiple (h : Grid.Deep u v) (k b : Nat) :
    ∃ n, 0 < n ∧ 6^k ∣ n ∧ b < weight u v n := by
  obtain ⟨n, hn, hd, hg⟩ := h (k+b)
  have hr (j : Nat) : j ≤ Grid.radius j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [Grid.radius]; omega
  have hw := (Clear.of_exact hd hg).lower
  exact ⟨n, hn, Nat.dvd_trans (Nat.pow_dvd_pow 6 (by omega)) hd,
    Nat.lt_of_le_of_lt (Nat.le_trans (by omega) (hr (k+b))) hw⟩

private theorem small_exponent {d : Nat} (hd : 2 ≤ d) (hn : d^k ∣ n)
    (hm : d^a ∣ m) (he : m + t * 5 = n) (ht : 0 < t) (hk : t*5 < k) :
    a < k := by
  have hpow (j : Nat) : j+1 ≤ d^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left (d^j) hd
      omega
  apply Classical.byContradiction
  intro h
  have hm' := Nat.dvd_trans (Nat.pow_dvd_pow d (Nat.le_of_not_gt h)) hm
  have ht' : d^k ∣ t*5 := (Nat.dvd_add_right hm').mp (he.symm ▸ hn)
  have := Nat.le_of_dvd (by omega : 0 < t*5) ht'
  have := hpow k
  omega

/-- High powers of two and three cannot divide a short positive
displacement from a multiple of a still higher power of six. Hence
only finitely many exact ancestors need to be ruled out. -/
theorem gaps_of_deep (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (h : Grid.Deep u v) : Gaps u v := by
  intro L
  let k := (L+1)*5 + 1
  obtain ⟨n, hn, hd, hw⟩ := large_at_multiple h k (15*(L+1) + budget (k+k))
  have hn' := weight_le u v n
  refine ⟨n-5, by omega, ?_⟩
  intro t ht hm
  obtain ⟨a, b, x, hx, hz⟩ := hm
  have he : 2^a * (3^b * x) + (t+1)*5 = n := by omega
  rw [show 6^k = 2^k * 3^k from Nat.mul_pow 2 3 k] at hd
  have ha : a < k := by
    apply small_exponent (d := 2) (by decide) _ _ he (by omega) (by unfold k; omega)
    · exact Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    · exact Nat.dvd_mul_right _ _
  have hb : b < k := by
    apply small_exponent (d := 3) (by decide) _ _ he (by omega) (by unfold k; omega)
    · exact Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  exact lifted hu hv h5 (k := k+k) (by omega) he (by omega) hz

theorem misses_of_gaps (h : Gaps u v) : Misses u v := by
  intro k
  obtain ⟨n, hn, hg⟩ := h (6^k)
  obtain ⟨m, t, hm, hd, he, ht⟩ := OffsetGrid.round (n := n) (k := k) (by omega)
  exact ⟨m, hm, hd, by simpa [show n - 5*t = m by omega] using hg t (by omega)⟩

theorem deep_of_misses (h : Misses u v) : Grid.Deep u v := by
  intro k
  obtain ⟨n, hn, hd, hg⟩ := h k
  refine ⟨n, hn, hd, ?_⟩
  intro i j hij hz
  have hd' : 2^i * 3^j ∣ n := by
    have h6 : 6^k = 2^k * 3^k := Nat.mul_pow 2 3 k
    rw [h6] at hd
    exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega))
      (Nat.pow_dvd_pow 3 (by omega))) hd
  apply hg
  refine ⟨i, j, n / 2^i / 3^j, ?_, hz⟩
  rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_div_cancel' hd']

theorem deep_iff_misses (hu : 0 < u) (hv : u < v) (h5 : u+v = 5) :
    Grid.Deep u v ↔ Misses u v :=
  ⟨fun h => misses_of_gaps (gaps_of_deep hu hv h5 h), deep_of_misses⟩

theorem deep_iff_gaps (hu : 0 < u) (hv : u < v) (h5 : u+v = 5) :
    Grid.Deep u v ↔ Gaps u v :=
  ⟨gaps_of_deep hu hv h5, fun h => deep_of_misses (misses_of_gaps h)⟩

/-- A finite bound forces an entire principal ideal into the
multiplicative closure of the true zero set. -/
theorem cover (hu : 0 < u) (hv : u < v) (h5 : u+v = 5) (hc : PaperBound u v c) :
    ∃ k, ∀ n, 0 < n → 6^k ∣ n → Marked u v n := by
  apply Classical.byContradiction
  intro h
  apply Grid.no_bound hu hv (h5.symm ▸ Grid.good_five) _ ⟨c, hc⟩
  apply deep_of_misses
  intro k
  apply Classical.byContradiction
  intro hm
  apply h
  refine ⟨k, ?_⟩
  intro n hn hd
  exact Classical.byContradiction (fun hg => hm ⟨n, hn, hd, hg⟩)

/-! ## Exact weight changes along a progression -/

private theorem by_two (u v n : Nat) :
    weight u v n ≤ 1 + 2 * weight u v (half n) + n%2 := by
  by_cases h : 0 < weight u v n
  · rw [weight_eq (weight_pos.mp h)]
    omega
  · omega

private theorem by_three (u v n : Nat) :
    weight u v n ≤ 1 + 3 * weight u v (third n) + (2*n)%3 := by
  by_cases h : 0 < weight u v n
  · rw [weight_eq (weight_pos.mp h)]
    omega
  · omega

/-- An exact zero ancestor gives an upper bound on the weight.
The order of the operations in the proof is to triple first, then
double. Starting at the top, this means taking all halves first. -/
theorem entry_bound (hz : value u v x = 0) (a b : Nat) :
    2 * weight u v (2^a * (3^b * x)) + 2 ≤ 2^a + 2^a * 3^b := by
  induction a with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul]
    induction b with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul]
      have hw : ¬0 < weight u v x := fun h => weight_pos.mp h hz
      omega
    | succ b ih =>
      rw [Nat.pow_succ, Nat.mul_comm (3^b) 3, Nat.mul_assoc]
      have ht := by_three u v (3 * (3^b * x))
      rw [third_exact (Nat.dvd_mul_right 3 _), Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at ht
      omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, Nat.mul_assoc]
    have ht := by_two u v (2 * (2^a * (3^b * x)))
    rw [half_exact (Nat.dvd_mul_right 2 _), Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at ht
    omega

private theorem third_skip (hn : 5 ≤ n) (h : ¬3 ∣ n) :
    third (n-5) = third n ∧ (2*n)%3 = (2*(n-5))%3 + 1 := by
  have hm : (2*n)%3 = ((2*(n-5))%3 + 1)%3 := by
    rw [show 2*n = 2*(n-5)+10 by omega, Nat.add_mod]
  have hnz : (2*n)%3 ≠ 0 := by
    intro he
    obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero he
    exact h ⟨n-a, by omega⟩
  have hr : (2*n)%3 = (2*(n-5))%3 + 1 := by omega
  exact ⟨by unfold third; rw [hr]; omega, hr⟩

private theorem jump_aux (u v n : Nat)
    (hj : weight u v n = 0 ∨
      5 ≤ n ∧ weight u v n < weight u v (n-5) + 1) :
    ∃ a b x, n = 2^a * (3^b * x) ∧ value u v x = 0 ∧
      2 * weight u v n + 2 = 2^a + 2^a * 3^b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : 0 < weight u v n
    · have hn : 5 ≤ n := by omega
      have hw := weight_eq (weight_pos.mp hp)
      rcases Nat.le_total (2 * weight u v (half n) + n%2)
        (3 * weight u v (third n) + (2*n)%3) with h | h
      · rw [Nat.min_eq_left h] at hw
        have hs := by_two u v (n-5)
        have hr : 2 ∣ n := by
          by_cases he : 2 ∣ n
          · exact he
          have hq : half (n-5) = half n := by unfold half; omega
          rw [hq] at hs
          omega
        have he : half (n-5) = half n - 5 := by unfold half; omega
        have hz := weight_le u v 0
        have hc : weight u v (half n) = 0 ∨
            5 ≤ half n ∧ weight u v (half n) < weight u v (half n - 5) + 1 := by
          by_cases hq : 5 ≤ half n
          · rw [he] at hs
            omega
          · have : half (n-5) = 0 := by omega
            rw [this] at hs
            omega
        obtain ⟨a, b, x, hx, hxz, hxw⟩ := ih (half n) (half_lt (by omega)) hc
        refine ⟨a+1, b, x, ?_, hxz, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, ← hx, half_exact hr]
          omega
        · rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]
          omega
      · rw [Nat.min_eq_right h] at hw
        have hs := by_three u v (n-5)
        have hr : 3 ∣ n := by
          by_cases he : 3 ∣ n
          · exact he
          obtain ⟨hq, hr'⟩ := third_skip hn he
          rw [hq] at hs
          omega
        have he : third (n-5) = third n - 5 := by unfold third; omega
        have hz := weight_le u v 0
        have hc : weight u v (third n) = 0 ∨
            5 ≤ third n ∧ weight u v (third n) < weight u v (third n - 5) + 1 := by
          by_cases hq : 5 ≤ third n
          · rw [he] at hs
            omega
          · have : third (n-5) = 0 := by omega
            rw [this] at hs
            omega
        obtain ⟨a, b, x, hx, hxz, hxw⟩ := ih (third n) (third_lt (by omega)) hc
        have hn' : n = 2^a * (3^(b+1) * x) := by
          rw [Nat.pow_succ, Nat.mul_comm (3^b) 3, Nat.mul_assoc, Nat.mul_left_comm (2^a) 3,
            ← hx, third_exact hr]
          omega
        refine ⟨a, b+1, x, hn', hxz, ?_⟩
        have ht := entry_bound hxz a (b+1)
        rw [← hn'] at ht
        rw [Nat.pow_succ, ← Nat.mul_assoc] at ht ⊢
        have hpos : 0 < 2^a := Nat.pow_pos (by decide)
        omega
    · have hz : value u v n = 0 := Classical.byContradiction (fun h => hp (weight_pos.mpr h))
      exact ⟨0, 0, n, by simp, hz, by simp only [Nat.pow_zero]; omega⟩

/-- Whenever the weight grows by less than one, the current point
has an exact zero ancestor attaining the entry bound. -/
theorem jump (hn : 5 ≤ n) (hj : weight u v n < weight u v (n-5) + 1) :
    ∃ a b x, n = 2^a * (3^b * x) ∧ value u v x = 0 ∧
      2 * weight u v n + 2 = 2^a + 2^a * 3^b :=
  jump_aux u v n (Or.inr ⟨hn, hj⟩)

theorem jump_odd (hn : 5 ≤ n) (ho : ¬ 2 ∣ n)
    (hj : weight u v n < weight u v (n-5) + 1) :
    ∃ b x, n = 3^b * x ∧ value u v x = 0 ∧ 2 * weight u v n + 1 = 3^b := by
  obtain ⟨a, b, x, he, hz, hw⟩ := jump hn hj
  cases a with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at he hw
    exact ⟨b, x, he, hz, by omega⟩
  | succ a =>
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at he
    exact False.elim (ho ⟨_, he⟩)

set_option maxHeartbeats 2000000 in
private theorem initial (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hn : 5 ≤ n) (hs : n < 15) :
    weight u v n ≤ weight u v (n-5) + 1 := by
  have h : ∀ i : Fin 10, weight u v (i.val+5) ≤ weight u v i.val + 1 := by
    rcases (show u = 1 ∧ v = 4 ∨ u = 2 ∧ v = 3 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · decide +kernel
    · decide +kernel
  simpa [Nat.sub_add_cancel hn] using h ⟨n-5, by omega⟩

/-- Consecutive weights on the same progression increase by at most one. -/
theorem rise (hu : 0 < u) (hv : u < v) (h5 : u+v = 5) (hn : 5 ≤ n) :
    weight u v n ≤ weight u v (n-5) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < 15
    · exact initial hu hv h5 hn hs
    by_cases hc : value u v (n-5) = 0
    · by_cases hw : 1 < weight u v n
      · exact False.elim (excludes hu hv h5 n (n-5) 1 (by omega) hw hc)
      · omega
    have hs2 := by_two u v n
    have hs3 := by_three u v n
    rw [weight_eq hc]
    have h2 : weight u v n ≤ 2 * weight u v (half (n-5)) + (n-5)%2 + 2 := by
      by_cases hd : 2 ∣ n
      · have he : half (n-5) = half n - 5 := by unfold half; omega
        rw [he]
        have := ih _ (half_lt (by omega : 0 < n)) (by unfold half; omega)
        omega
      · have he : half (n-5) = half n := by unfold half; omega
        rw [he]
        omega
    have h3 : weight u v n ≤ 3 * weight u v (third (n-5)) + (2*(n-5))%3 + 2 := by
      by_cases hd : 3 ∣ n
      · have he : third (n-5) = third n - 5 := by unfold third; omega
        rw [he]
        have := ih _ (third_lt (by omega : 0 < n)) (by rw [third_exact hd]; omega)
        omega
      · obtain ⟨he, hr⟩ := third_skip hn hd
        rw [he]
        omega
    omega

/-- The weight increases by one on every unmarked step. -/
theorem rise_eq (hu : 0 < u) (hv : u < v) (h5 : u+v = 5) (hn : 5 ≤ n)
    (h : ¬ Marked u v n) : weight u v n = weight u v (n-5) + 1 := by
  have hr := rise hu hv h5 hn
  by_cases hj : weight u v n < weight u v (n-5) + 1
  · obtain ⟨a, b, x, he, hz, _⟩ := jump hn hj
    exact False.elim (h ⟨a, b, x, he, hz⟩)
  · omega

/-- The strict inequality detects exactly the case where some exact
zero ancestor gives a cheaper bound than taking one more step. -/
theorem jump_iff (hn : 5 ≤ n) :
    weight u v n < weight u v (n-5) + 1 ↔
      ∃ a b x, n = 2^a * (3^b * x) ∧ value u v x = 0 ∧
        2^a + 2^a * 3^b < 2 * weight u v (n-5) + 4 := by
  constructor
  · intro hj
    obtain ⟨a, b, x, he, hz, hw⟩ := jump hn hj
    exact ⟨a, b, x, he, hz, by omega⟩
  · rintro ⟨a, b, x, he, hz, hw⟩
    have ht := entry_bound hz a b
    rw [← he] at ht
    omega

end IMark.Long.Multiples
