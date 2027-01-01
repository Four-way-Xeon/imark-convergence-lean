import IMark.Research.OddOrderDensityCount

/-!
# One fifteenth of the equal positive orders converge uniformly

All comparisons use counts inside the same triangle 0 < u < v < N.
Two strict inequalities for arbitrary rational tests express each
limit without an appeal to real analysis.
-/

namespace IMark.Long.OddOrder.Density

/-- The denominator eventually stays positive, and the quotient is
eventually above every smaller rational and below every larger one. -/
def Ratio (P Q : Nat → Nat → Prop) (a b : Nat) : Prop :=
  (∃ M, ∀ N, M≤N → 0<count Q N) ∧
  (∀ r s, r*b<s*a → ∃ M, ∀ N, M≤N → r*count Q N < s*count P N) ∧
  (∀ r s, s*a<r*b → ∃ M, ∀ N, M≤N → s*count P N < r*count Q N)

variable {P Q : Nat → Nat → Prop} {a b d r s : Nat}

private theorem compare (p : Proportion P a d) (q : Proportion Q b d)
    (hb : b<d) (lt : r*b<s*a) :
    ∃ M, ∀ N, M≤N → r*count Q N < s*count P N := by
  let z := r*b+s*a
  have hd : 0<d := by omega
  have l : (2*d*r)*b<z*d := by
    rw [show (2*d*r)*b=(2*(r*b))*d by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (by unfold z;omega) hd
  have h : z*d<(2*d*s)*a := by
    rw [show (2*d*s)*a=(2*(s*a))*d by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (by unfold z;omega) hd
  obtain ⟨M,f⟩ := count_upper q hb l
  obtain ⟨K,g⟩ := count_lower_iff.mp p.1 _ _ h
  refine ⟨M+K,?_⟩
  intro N hn
  have both := Nat.lt_trans (f N (by omega)) (g N (by omega))
  rw [Nat.mul_assoc (2*d) r,Nat.mul_assoc (2*d) s,
    Nat.mul_left_comm r 2,Nat.mul_left_comm s 2] at both
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left both)

/-- Ratios can be formed directly when the two proportions have
a common denominator and both are strictly below one. -/
theorem ratio (p : Proportion P a d) (q : Proportion Q b d)
    (ha : a<d) (hb : b<d) (pos : 0<b) : Ratio P Q a b := by
  refine ⟨?_,fun _ _ lt => compare p q hb lt,fun _ _ lt => compare q p ha lt⟩
  obtain ⟨M,f⟩ := count_lower_iff.mp q.1 0 1 (by omega)
  refine ⟨M,?_⟩
  intro N hn
  have := f N hn
  omega

theorem conditional : Ratio Pass Same 1 15 ∧ Ratio Fail Same 14 15 :=
  ⟨ratio pass same (by decide) (by decide) (by decide),
    ratio fail same (by decide) (by decide) (by decide)⟩

end IMark.Long.OddOrder.Density
