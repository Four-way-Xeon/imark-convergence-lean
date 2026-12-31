import IMark.Research.SparseAligned

/-!
# Exact projections on a rectangular quotient table

The admissible depth in each direction can be chosen separately.
At an aligned heap the resulting test is exact up to its cost cutoff.
For a fixed progression, an eventual absence of zeros then forces
projection weights of at least square-root order along an explicit
family of balanced products.
-/

namespace IMark.Long.Aligned

open OffsetGrid

variable {u v a b n m r k i j T N : Nat}

/-- The cost inequality itself excludes all exponent pairs outside
the rectangle. -/
theorem inside (ha : r+2 ≤ 2^(a+1)) (hb : 2*r+3 ≤ 3^(b+1))
    (hc : 2^i*(3^j+1) ≤ 2*r+2) : i ≤ a ∧ j ≤ b := by
  have sz := size hc
  constructor
  · by_cases hi : i ≤ a
    · exact hi
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ i+j by omega)
    omega
  by_cases hj : j ≤ b
  · exact hj
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ j by omega)
  have := Nat.le_mul_of_pos_left (3^j) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  omega

private theorem split (hd : 2^(a+1)*3^(b+1) ∣ n) :
    6 ∣ n ∧ 2^a*3^(b+1) ∣ n/2 ∧ 2^(a+1)*3^b ∣ n/3 := by
  obtain ⟨x,hx⟩ := hd
  have eq : n = 6*(2^a*3^b*x) := by
    rw [hx,Nat.pow_succ,Nat.pow_succ,show 6 = 2*3 by decide]
    ac_rfl
  refine ⟨⟨_,eq⟩,⟨x,?_⟩,⟨x,?_⟩⟩
  · rw [Nat.pow_succ,show 2^a*(3^b*3)*x = 3*(2^a*3^b*x) by ac_rfl]
    omega
  rw [Nat.pow_succ,show 2^a*2*3^b*x = 2*(2^a*3^b*x) by ac_rfl]
  omega

/-- An exact, offset-free test, without the requirement 5 ∣ n. -/
theorem box_iff (hd : 2^a*3^b ∣ n) (ha : r+2 ≤ 2^(a+1)) (hb : 2*r+3 ≤ 3^(b+1)) :
    weight u v n ≤ r ↔ Hit u v n (a+b) r := by
  refine ⟨?_,Hit.bound⟩
  intro hw
  induction r using Nat.strongRecOn generalizing a b n with
  | ind r ih =>
    by_cases hz : value u v n = 0
    · exact Hit.self hz
    have hp := weight_pos.mpr hz
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        obtain ⟨h₆,h₂,h₃⟩ := split hd
        rw [weight_eq hz,half_exact (by omega),third_exact (by omega),
          show n%2 = 0 by omega,show (2*n)%3 = 0 by omega] at hw
        by_cases le : 2*weight u v (n/2) ≤ 3*weight u v (n/3)
        · rw [Nat.succ_add]
          apply Hit.half (s := weight u v (n/2)) _ (by omega) (by omega)
          rw [Nat.pow_succ 2 (a+1)] at ha
          exact ih _ (by omega) h₂ (by omega) (by omega) (Nat.le_refl _)
        apply Hit.third (s := weight u v (n/3)) _ (by omega) (by omega)
        rw [Nat.pow_succ 3 (b+1)] at hb
        have odd : 3^(b+1)%2 = 1 := by rw [Nat.pow_mod]; simp
        exact ih _ (by omega) h₃ (by omega) (by omega) (Nat.le_refl _)

/-- The zero is on the same progression as the original multiplier x. -/
theorem box_multiple {x : Nat} (ha : r+2 ≤ 2^(a+1)) (hb : 2*r+3 ≤ 3^(b+1))
    (hw : weight u v (2^a*3^b*x) ≤ r) :
    ∃ i j, i ≤ a ∧ j ≤ b ∧ value u v (x*(2^i*3^j)) = 0 := by
  obtain ⟨s,t,y,_,hc,eq,hz⟩ := (box_iff (Nat.dvd_mul_right _ x) ha hb).mp hw
  obtain ⟨hs,ht⟩ := inside ha hb hc
  have e : y = x*(2^(a-s)*3^(b-t)) := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.pow_pos (n := s) (by decide : 0 < 2))
        (Nat.pow_pos (n := t) (by decide : 0 < 3)))
    rw [Nat.mul_assoc (2^s) (3^t) y,← eq]
    calc
      _ = (2^s*2^(a-s))*(3^t*3^(b-t))*x := by
        rw [← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le hs,Nat.add_sub_of_le ht]
      _ = _ := by ac_rfl
  exact ⟨a-s,b-t,by omega,by omega,e ▸ hz⟩

private theorem below {d t : Nat} (hd : 1 < d) (ht : 0 < t) :
    ∃ a, d^a ≤ t ∧ t < d^(a+1) := by
  suffices ∀ k, t < d^k → ∃ a, d^a ≤ t ∧ t < d^(a+1) from
    this t (Nat.lt_pow_self hd)
  intro k
  induction k with
  | zero => intro h; rw [Nat.pow_zero] at h; omega
  | succ k ih =>
    intro h
    by_cases he : t < d^k
    · exact ih he
    exact ⟨k,by omega,h⟩

/-- Choose the two powers separately to keep the total multiplier
between R²/3 and 2R². -/
theorem balanced {R : Nat} (hr : 0 < R) :
    ∃ a b, R+1 ≤ 2^(a+1) ∧ 2*R+1 ≤ 3^(b+1) ∧
      R*R < 3*(2^a*3^b) ∧ 2^a*3^b ≤ 2*(R*R) := by
  obtain ⟨a,ha,ha'⟩ := below (by decide : 1 < 2) hr
  obtain ⟨b,hb,hb'⟩ := below (by decide : 1 < 3) (show 0 < 2*R by omega)
  refine ⟨a,b,ha',hb',?_,?_⟩
  · have hi : R*(2*R) < 2^(a+1)*3^(b+1) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha' (by omega))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hb'))
    rw [Nat.mul_left_comm R 2,
      show 2^(a+1)*3^(b+1) = 6*(2^a*3^b) by
        rw [Nat.pow_succ,Nat.pow_succ,show 6 = 2*3 by decide]
        ac_rfl] at hi
    omega
  rw [Nat.mul_left_comm 2 R]
  exact Nat.mul_le_mul ha hb

private theorem recover {x R : Nat} (hr : 0 < R)
    (ha : R+1 ≤ 2^(a+1)) (hb : 2*R+1 ≤ 3^(b+1))
    (lo : R*R < 3*(2^a*3^b)) (hi : 2^a*3^b ≤ 2*(R*R))
    (hw : weight u v (2^a*3^b*x) < R) :
    ∃ i j, R < 6*(2^i*3^j) ∧ 2^i*3^j ≤ 2*(R*R) ∧ value u v (x*(2^i*3^j)) = 0 := by
  obtain ⟨s,t,y,_,hc,eq,hz⟩ := (box_iff (Nat.dvd_mul_right _ x)
    (show R-1+2 ≤ 2^(a+1) by omega) (by omega : 2*(R-1)+3 ≤ 3^(b+1))).mp
    (show weight u v (2^a*3^b*x) ≤ R-1 by omega)
  obtain ⟨hs,ht⟩ := inside (a := a) (b := b) (by omega) (by omega) hc
  let q := 2^(a-s)*3^(b-t)
  have prod : 2^a*3^b = 2^s*3^t*q := by
    unfold q
    calc
      _ = (2^s*2^(a-s))*(3^t*3^(b-t)) := by
        rw [← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le hs,Nat.add_sub_of_le ht]
      _ = _ := by ac_rfl
  have pos : 0 < 2^s*3^t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have same : y = x*q := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.mul_assoc (2^s) (3^t) y,← eq,prod]
    ac_rfl
  refine ⟨a-s,b-t,?_,?_,same ▸ hz⟩
  · have upper := Nat.mul_le_mul_right q (show 2^s*3^t ≤ 2*R by have := (size hc).1; omega)
    rw [← prod,Nat.mul_assoc] at upper
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    change R*R < R*(6*q)
    rw [Nat.mul_left_comm R 6]
    omega
  change q ≤ _
  rw [prod] at hi
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos) hi

/-- Square-root peaks on an explicit sequence of scales, unless the
same smooth orbit has a true zero in the displayed interval. -/
theorem peak_or_hit (u v x : Nat) {R : Nat} (hr : 0 < R) :
    (∃ a b, R*R < 3*(2^a*3^b) ∧ 2^a*3^b ≤ 2*(R*R) ∧
      R ≤ weight u v (2^a*3^b*x)) ∨
    (∃ i j, R < 6*(2^i*3^j) ∧ 2^i*3^j ≤ 2*(R*R) ∧ value u v (x*(2^i*3^j)) = 0) := by
  obtain ⟨a,b,ha,hb,lo,hi⟩ := balanced hr
  by_cases he : R ≤ weight u v (2^a*3^b*x)
  · exact .inl ⟨a,b,lo,hi,he⟩
  exact .inr (recover hr ha hb lo hi (by omega))

/-- An orbit with no zeros forces a peak at each prescribed height.
The heap supporting the peak is itself in that same orbit. -/
theorem orbit_peaks {x R : Nat} (hx : 0 < x) (hr : 0 < R)
    (miss : ∀ i j, value u v (x*(2^i*3^j)) ≠ 0) :
    ∃ a b, x*(R*R) < 3*(x*(2^a*3^b)) ∧ x*(2^a*3^b) ≤ 2*x*(R*R) ∧
      R ≤ weight u v (x*(2^a*3^b)) := by
  rcases peak_or_hit u v x hr with ⟨a,b,lo,hi,peak⟩|⟨i,j,_,_,hit⟩
  · refine ⟨a,b,?_,?_,?_⟩
    · rw [Nat.mul_left_comm 3 x]
      exact Nat.mul_lt_mul_of_pos_left lo hx
    · rw [Nat.mul_assoc 2 x,Nat.mul_left_comm 2 x]
      exact Nat.mul_le_mul_left x hi
    rwa [Nat.mul_comm x]
  exact False.elim (miss i j hit)

/-- Integer form of w(n) = o(√n). No convergence bound is assumed. -/
def Subroot (u v : Nat) : Prop :=
  ∀ K, ∃ A, ∀ n, A ≤ n → K*(weight u v n*weight u v n) < n

/-- One fixed ray, with no rate assumption on any other ray. -/
theorem orbit_of_rate {x A : Nat} (hx : 0 < x)
    (rate : ∀ a b, A ≤ 2^a*3^b*x →
      2*x*(weight u v (2^a*3^b*x)*weight u v (2^a*3^b*x)) < 2^a*3^b*x)
    {R : Nat} (hr : 3*A < R) :
    ∃ i j, R < 6*(2^i*3^j) ∧ 2^i*3^j ≤ 2*(R*R) ∧ value u v (x*(2^i*3^j)) = 0 := by
  rcases peak_or_hit u v x (show 0 < R by omega) with ⟨a,b,lo,hi,peak⟩|h
  · have small := Nat.le_mul_of_pos_left R (show 0 < R by omega)
    have level := Nat.le_mul_of_pos_right (2^a*3^b) hx
    have bound := rate a b (by omega)
    have top := Nat.mul_le_mul_right x hi
    rw [show 2*(R*R)*x = 2*x*(R*R) by ac_rfl] at top
    have bottom := Nat.mul_le_mul_left (2*x) (Nat.mul_le_mul peak peak)
    omega
  exact h

theorem Subroot.orbit (h : Subroot u v) {x : Nat} (hx : 0 < x) :
    ∃ A, ∀ R, A ≤ R → ∃ i j,
      R < 6*(2^i*3^j) ∧ 2^i*3^j ≤ 2*(R*R) ∧ value u v (x*(2^i*3^j)) = 0 := by
  obtain ⟨B,rate⟩ := h (2*x)
  exact ⟨3*B+1,fun _ hr => orbit_of_rate (A := B) hx (fun _ _ => rate _) hr⟩

/-- Every positive arithmetic step has arbitrarily late hits, even if
the allowed multipliers are restricted to powers of two times powers
of three, each containing an arbitrary fixed power of six. -/
theorem Subroot.multiples (h : Subroot u v) (ht : 0 < T) (k N : Nat) :
    ∃ i j, k ≤ i ∧ k ≤ j ∧ N ≤ 2^i*3^j ∧ value u v (T*(2^i*3^j)) = 0 := by
  obtain ⟨A,run⟩ := h.orbit (Nat.mul_pos ht (Nat.pow_pos (n := k) (by decide : 0 < 6)))
  obtain ⟨i,j,lo,_,hit⟩ := run (A+6*N) (by omega)
  have eq : 2^(k+i)*3^(k+j) = 6^k*(2^i*3^j) := by
    rw [Nat.pow_add,Nat.pow_add,show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
    ac_rfl
  refine ⟨k+i,k+j,by omega,by omega,?_,?_⟩
  · rw [eq]
    exact Nat.le_trans (show N ≤ 2^i*3^j by omega)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  rwa [eq,← Nat.mul_assoc]

end IMark.Long.Aligned
