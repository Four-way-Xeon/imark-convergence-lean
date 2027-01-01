import IMark.Research.WaitSlopeRays

/-!
# Rational slopes for synchronized functions

The algorithm returns a lower and an upper slope. With n states,
both coordinates of each fraction are below b^n. Each fraction p/q
works with absolute error budget (p+q)*b^(n-1), globally on one side
and at arbitrarily large inputs on the other. An independent Boolean
test decides existence of a one-sided additive bound at any given slope.
-/

namespace IMark.Driven.Joint

variable {b : Nat} {Q : Type} {F : Nat → Nat}

namespace Slope

private theorem compare_at {p q x y dx dy B k : Nat}
    (cap : q*(y+k*dy) ≤ p*(x+k*dx)+B) (large : p*x+B < k) : q*dy ≤ p*dx := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm q k,Nat.mul_left_comm p k] at cap
  apply Nat.le_of_not_gt
  intro gt
  have step := Nat.mul_le_mul_left k (show p*dx+1 ≤ q*dy from gt)
  rw [Nat.mul_succ] at step
  omega

variable (A : Reader b Q) [DecidableEq Q]

/-- No search for the constant or for sample points is needed. -/
def test (hi : Bool) (r : Rate) : Bool :=
  (rates A).all fun s => decide (Beats hi r s)

theorem test_iff (hb : 1 < b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) (r : Rate) :
    test A hi r = true ↔ ∃ B, ∀ a, Fits hi r B a (F a) := by
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun best => ⟨_,bound A hb read best⟩
  rintro ⟨B,cap⟩ s mem
  have pos : 0 < b := by omega
  obtain ⟨a,c,d,e,_,_,_,_,_,_,eq⟩ := ray A pos read mem
  let k := r.1*a+r.2*c+B+1
  have le := scale_le pos d e k
  have h := cap (a+scale b d e k*s.2)
  rw [eq] at h
  unfold k at le
  cases hi with
  | true =>
    change r.2*(c+scale b d e k*s.1) ≤ r.1*(a+scale b d e k*s.2)+B at h
    exact compare_at h (by unfold k;omega)
  | false =>
    change r.1*(a+scale b d e k*s.2) ≤ r.2*(c+scale b d e k*s.1)+B at h
    exact compare_at h (by unfold k;omega)

theorem upper (hb : 1 < b) (read : A.Reads (fun a c => F a=c)) :
    Upper F (endpoint A true).1 (endpoint A true).2 (budget A (endpoint A true)) := by
  obtain ⟨mem,best⟩ := endpoint_spec A hb read true
  exact ⟨rates_pos A _ mem,bound A hb read best,frequent A (by omega) read mem false⟩

theorem lower (hb : 1 < b) (read : A.Reads (fun a c => F a=c)) :
    Lower F (endpoint A false).1 (endpoint A false).2 (budget A (endpoint A false)) := by
  obtain ⟨mem,best⟩ := endpoint_spec A hb read false
  exact ⟨rates_pos A _ mem,bound A hb read best,frequent A (by omega) read mem true⟩

/-- The first returned pair is the lower slope and the second the upper. -/
theorem endpoints_correct (hb : 1 < b) (read : A.Reads (fun a c => F a=c)) :
    Lower F (endpoints A).1.1 (endpoints A).1.2 (budget A (endpoints A).1) ∧
    Upper F (endpoints A).2.1 (endpoints A).2.2 (budget A (endpoints A).2) :=
  ⟨lower A hb read,upper A hb read⟩

theorem endpoint_size (hb : 1 < b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    (endpoint A hi).1 < b^A.states.length ∧ 0 < (endpoint A hi).2 ∧
      (endpoint A hi).2 < b^A.states.length := by
  have mem := (endpoint_spec A hb read hi).1
  have size := rates_small A (by omega) _ mem
  exact ⟨size.1,rates_pos A _ mem,size.2⟩

end Slope

/-- A total synchronized function has sharp rational upper and lower
slopes. No monotonicity or restart hypothesis on F is needed. -/
theorem rational_slopes (hb : 1 < b) (h : Synchronized b F) :
    (∃ p q B, Upper F p q B) ∧ ∃ p q B, Lower F p q B := by
  obtain ⟨Q,inst,A,read⟩ := h
  exact ⟨⟨_,_,_,Slope.upper A hb read⟩,⟨_,_,_,Slope.lower A hb read⟩⟩

end IMark.Driven.Joint
