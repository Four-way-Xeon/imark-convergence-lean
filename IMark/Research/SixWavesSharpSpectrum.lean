import IMark.Research.SixWavesSharpDelay

/-!
# Sharp asymptotics and a continuum of limiting ratios

All statements use integer inequalities. Arbitrarily late points
approach every positive rational p/q at most 1/2 with a one-step
rounding error, at the same starts for both delay functions. Other
late points have bounded delay. A strict upper cut excludes every
larger limiting ratio.
-/

namespace IMark.Long.SixWaves.Sharp
variable {a p q : Nat}

private theorem large_scale (A : Nat) : ∃ k, A < scale k := by
  have big : A < 6^A := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
  exact ⟨A,by unfold scale; omega⟩

/-- Both ratios have liminf zero, on one common sequence of starts. -/
theorem small (A : Nat) : ∃ a, A < a ∧ F a = 63 ∧ T a = 63 := by
  obtain ⟨k,big⟩ := large_scale A
  have := (band k).large
  let a := 36*scale k-92
  have h := plateau (a := a) k (by unfold start a; omega) (by unfold a; omega)
  exact ⟨a,by unfold a; omega,by unfold a at *; omega⟩

/-- Upper cuts at all rational slopes strictly greater than 1/2. -/
theorem cut (h : q < 2*p) :
    ∃ A, ∀ a, A ≤ a → q*F a < p*a ∧ q*T a < p*a := by
  refine ⟨7685+380*q,?_⟩
  intro a ha
  have b := Nat.mul_le_mul_left q (sharp (a := a) (by omega)).1
  rw [Nat.mul_left_comm q 2,Nat.mul_add,Nat.mul_comm q 380] at b
  have l := Nat.mul_le_mul_right a h
  rw [Nat.succ_mul,Nat.mul_assoc] at l
  have := Nat.mul_le_mul_left q (outcome_le a)
  omega

/-- Exact integer form of limsup F(a)/a = limsup T(a)/a = 1/2.
The upper half is the strict cut. The lower half also covers p/q = 1/2. -/
theorem limsup_half (p q : Nat) (pos : 0 < q) :
    (q < 2*p → ∃ A, ∀ a, A ≤ a → q*F a < p*a ∧ q*T a < p*a) ∧
    (2*p ≤ q → ∀ A, ∃ a, A < a ∧ p*a < q*F a ∧ p*a < q*T a) := by
  refine ⟨cut,?_⟩
  intro h A
  obtain ⟨k,big⟩ := large_scale A
  have := (band k).large
  let a := start (scale k)
  refine ⟨a,by unfold a start; omega,?_⟩
  have l := Nat.mul_le_mul_right a h
  rw [Nat.mul_assoc] at l
  have e : 2*F a = a+380 ∧ F a = T a := by
    unfold a
    rw [(peak k).1,(peak k).2]
    unfold start
    omega
  have b := Nat.mul_lt_mul_of_pos_left (show a < 2*F a by omega) pos
  rw [Nat.mul_left_comm q 2] at b
  rw [← e.2]
  omega

private theorem rounding (lo : 0 < p) (hi : 2*p ≤ q) (z : Nat)
    (large : 63*q < z) (size : 216 ≤ z) :
    let t := 36*z-29
    let a := q*t/(p+q)
    start z ≤ a ∧ a+92 ≤ 36*z ∧ p*a ≤ q*(t-a) ∧ q*(t-a) < p*a+(p+q) := by
  let t := 36*z-29
  let a := q*t/(p+q)
  change start z ≤ a ∧ a+92 ≤ 36*z ∧ p*a ≤ q*(t-a) ∧ q*(t-a) < p*a+(p+q)
  have pos : 0 < p+q := by omega
  have r : (p+q)*a ≤ q*t ∧ q*t < (p+q)*a+(p+q) := by
    have eq := Nat.div_add_mod (q*t) (p+q)
    have lt := Nat.mod_lt (q*t) pos
    unfold a
    omega
  have left : start z ≤ a := by
    have s := Nat.mul_le_mul_right (start z) (show 2*(p+q) ≤ 3*q by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at s
    have v := Nat.mul_le_mul_left q
      (show 3*start z ≤ 2*t by unfold start t; omega)
    rw [Nat.mul_left_comm q 3,Nat.mul_left_comm q 2] at v
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  rw [Nat.add_mul] at r
  have right : a+92 ≤ 36*z := by
    apply Nat.le_of_not_gt
    intro fail
    have b := Nat.mul_le_mul_left q (show t ≤ a+63 by unfold t; omega)
    rw [Nat.mul_add,Nat.mul_comm q 63] at b
    have l : a ≤ p*a := by simpa using Nat.mul_le_mul_right a lo
    omega
  have diff : q*(t-a)+q*a = q*t := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by unfold t; omega)]
  exact ⟨left,right,by omega,by omega⟩

/-- Every rational 0 < p/q ≤ 1/2 occurs with simultaneous error
less than (p+q)/(q*a) at arbitrarily large starts. -/
theorem spectrum (lo : 0 < p) (hi : 2*p ≤ q) (A : Nat) :
    ∃ a, A < a ∧ F a = T a ∧ p*a ≤ q*F a ∧ q*F a < p*a+(p+q) := by
  obtain ⟨k,big⟩ := large_scale (A+63*q)
  have := (band k).large
  obtain ⟨l,r,s,t⟩ := rounding lo hi (scale k) (by omega) this
  have ⟨u,v⟩ := plateau k l r
  refine ⟨_,?_,u.trans v.symm,?_,?_⟩
  · unfold start at l
    omega
  · rwa [u]
  rwa [u]

end IMark.Long.SixWaves.Sharp
