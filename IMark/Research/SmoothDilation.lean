import IMark.Research.RankSmooth

/-!
# Covering an integer tail by powers of smooth factors

For any fixed positive exponent e the factors d^e, with d a product
of powers of two and three, have vanishing relative gaps. Consequently
every interval [M*x, M*(x+1)) with M,x positive covers an entire tail
when dilated by those factors. Only integer inequalities are used.
-/

namespace IMark.Long.OffsetGrid

variable {e x y d a : Nat}

private theorem raise_ratio (he : 0 < e) (hy : d ≤ y)
    (h : (e*x+e)*(y+1) ≤ (e*x+e+1)*d) : x*(y+1)^e ≤ (x+1)*d^e := by
  have grow (i) (hi : i ≤ e) : e*x*(y+1)^i ≤ (e*x+i)*d^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (e*x+i)*(y+1) ≤ (e*x+i+1)*d := by
        have smaller := Nat.mul_le_mul_right (y+1-d) (by omega : e*x+i ≤ e*x+e)
        rw [Nat.mul_sub,Nat.mul_sub] at smaller
        have low := Nat.mul_le_mul_left (e*x+e) (show d ≤ y+1 by omega)
        rw [Nat.succ_mul (e*x+e)] at h
        rw [Nat.succ_mul (e*x+i)]
        omega
      calc
        _ = e*x*(y+1)^i*(y+1) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (e*x+i)*d^i*(y+1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (e*x+i)*(y+1)*d^i := by ac_rfl
        _ ≤ (e*x+i+1)*d*d^i := Nat.mul_le_mul_right _ step
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  apply Nat.le_of_mul_le_mul_left _ he
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_succ e x]
  exact grow e (Nat.le_refl _)

private theorem bracket (ha : 0 < a) (he : 0 < e) (L n : Nat) (hn : a*L^e ≤ n) :
    ∃ y, L ≤ y ∧ a*y^e ≤ n ∧ n < a*(y+1)^e := by
  have wide : n < a*(n+1)^e := by
    have low : n+1 ≤ (n+1)^e := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ e by omega)
    exact Nat.le_trans low (Nat.le_mul_of_pos_left _ ha)
  suffices go : ∀ m, n < a*m^e → ∃ y, L ≤ y ∧ a*y^e ≤ n ∧ n < a*(y+1)^e from
    go _ wide
  intro m
  induction m with
  | zero => simp [Nat.zero_pow he]
  | succ m ih =>
    intro hi
    by_cases past : n < a*m^e
    · exact ih past
    refine ⟨m,?_,by omega,hi⟩
    apply Nat.le_of_not_gt
    intro bad
    have low := Nat.mul_le_mul_left a (Nat.pow_le_pow_left bad e)
    exact Nat.not_le_of_gt hi (Nat.le_trans low hn)

theorem cover_powers (he : 0 < e) (hx : 0 < x) {M : Nat} (hm : 0 < M) :
    ∃ L, ∀ n, L ≤ n → ∃ d, Factor d ∧
      M*d^e*x ≤ n ∧ n < M*d^e*(x+1) := by
  obtain ⟨T,hit⟩ := dense (e*x+e) 1 (by omega) (by decide)
  refine ⟨M*x*T^e,?_⟩
  intro n hn
  obtain ⟨y,le,lo,hi⟩ := bracket (Nat.mul_pos hm hx) he _ n hn
  obtain ⟨d,hd,dy,near⟩ := hit y le
  rw [Nat.mul_one] at dy near
  refine ⟨d,hd.factor,?_,?_⟩
  · rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dy _)) lo
  · rw [Nat.mul_right_comm]
    rw [Nat.mul_assoc] at hi ⊢
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (raise_ratio he dy near))

end IMark.Long.OffsetGrid
