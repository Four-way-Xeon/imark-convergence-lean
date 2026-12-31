import IMark.Research.PhaseScale

/-!
# Quantitative contraction on a finite interval

If an integer deviation is at least three, each division by three doubles
its excess above two. A bound on the initial segment therefore gives an
explicit time by which the deviation has fallen below three.
-/

namespace IMark.Long.PhaseScale

def twoTime (K : Nat) := K * 3^((10*K+100).log2 + 1)

theorem finite_two (y : Nat → Int) (K M : Nat)
    (ht : ∀ n, n ≤ K → -((10*K+100 : Nat) : Int) ≤ y n ∧ y n ≤ ((10*K+100 : Nat) : Int))
    (h : ∀ n, K ≤ n → n ≤ M →
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2) :
    ∀ n, twoTime K ≤ n → n ≤ M → -2 ≤ y n ∧ y n ≤ 2 := by
  let C := 10*K+100
  have boxBound (i : Nat) (hi : i ≤ M) : -(C : Int) ≤ y i ∧ y i ≤ (C : Int) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : i ≤ K
      · exact ht i e
      have := ih (i/3) (by omega) (by omega)
      have he := h i (by omega) hi
      unfold C at *
      omega
  intro n hn hn'
  have grows (r : Nat) (hr : K*3^r ≤ n) :
      (2 < y n → 2 + ((2^r : Nat) : Int) ≤ y (n/3^r)) ∧
      (y n < -2 → y (n/3^r) ≤ -2 - ((2^r : Nat) : Int)) := by
    induction r with
    | zero => simp only [Nat.pow_zero, Nat.div_one]; omega
    | succ r ih =>
      rw [Nat.pow_succ, ← Nat.mul_assoc] at hr
      have he := ih (by omega)
      have hl : K ≤ n/3^r := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega)
      have hh := h (n/3^r) hl (Nat.le_trans (Nat.div_le_self _ _) hn')
      rw [Nat.pow_succ, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      omega
  have he := grows (C.log2+1) hn
  have := boxBound (n/3^(C.log2+1)) (Nat.le_trans (Nat.div_le_self _ _) hn')
  have hl : C < 2^(C.log2+1) := Nat.lt_log2_self
  omega

end IMark.Long.PhaseScale
