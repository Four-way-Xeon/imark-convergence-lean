import IMark.Research.PhaseExactOrder

/-!
# Integer gauges for rational power growth

For 0 < p < q the gauge is two plus the smallest integer whose
q-th power, multiplied by r, dominates (n+1)^p.  The additive two
absorbs rounding, so the same strict discount applies for all r > 0.
-/

namespace IMark.Long.PhaseAverage.Power

variable {p q r d n x y C s : Nat} {f : Nat → Nat}

private theorem minimum {P : Nat → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨x,hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases smaller : ∃ y, y < x ∧ P y
    · obtain ⟨y,hy,e⟩ := smaller
      exact ih y hy e
    exact ⟨x,hx,fun y e => Nat.le_of_not_gt fun lt => smaller ⟨y,lt,e⟩⟩

theorem base_le_pow (x : Nat) (hq : 0 < q) : x ≤ x^q := by
  cases q with
  | zero => omega
  | succ q =>
    by_cases e : x = 0
    · omega
    rw [Nat.pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

private theorem least (p n : Nat) (hq : 0 < q) (hr : 0 < r) :
    ∃ x, (n+1)^p ≤ r*x^q ∧ ∀ y, (n+1)^p ≤ r*y^q → x ≤ y := by
  apply minimum
  exact ⟨(n+1)^p,Nat.le_trans (base_le_pow _ hq) (Nat.le_mul_of_pos_left _ hr)⟩

noncomputable def root (p q r n : Nat) :=
  if h : 0 < q ∧ 0 < r then Classical.choose (least p n h.1 h.2) else 0

noncomputable def scale (p q r n : Nat) := root p q r n + 2

theorem cover (p n : Nat) (hq : 0 < q) (hr : 0 < r) :
    (n+1)^p ≤ r * (root p q r n)^q := by
  rw [root,dite_eq_left (And.intro hq hr)]
  exact (Classical.choose_spec (least p n hq hr)).1

theorem least_root (hq : 0 < q) (hr : 0 < r) (h : (n+1)^p ≤ r*x^q) :
    root p q r n ≤ x := by
  rw [root,dite_eq_left (And.intro hq hr)]
  exact (Classical.choose_spec (least p n hq hr)).2 x h

theorem floor (p n : Nat) (hq : 0 < q) (hr : 0 < r) :
    r*(root p q r n-1)^q ≤ (n+1)^p := by
  by_cases e : root p q r n = 0
  · simp [e,Nat.zero_pow hq]
  apply Nat.le_of_not_gt
  intro no
  have := least_root hq hr (Nat.le_of_lt no)
  omega

theorem scale_up (p n : Nat) (hq : 0 < q) : scale p q 1 n ^ q ≤ 4^q*(n+1)^p := by
  by_cases small : root p q 1 n ≤ 1
  · refine Nat.le_trans (Nat.pow_le_pow_left (by unfold scale;omega : scale p q 1 n ≤ 4) q)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have h := floor p n hq (Nat.le_refl 1)
  rw [Nat.one_mul] at h
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  unfold scale
  omega

theorem scale_down (p n : Nat) (hq : 0 < q) : (n+1)^p ≤ scale p q 1 n ^ q := by
  have h := cover p n hq (Nat.le_refl 1)
  rw [Nat.one_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_add_right _ _) q)

private theorem bernoulli (h : q ≤ s) : (s-q)*(s+1)^q ≤ s*s^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have step : (s-(q+1))*(s+1) ≤ (s-q)*s := by
      rw [show s-q=s-(q+1)+1 by omega,Nat.mul_add,Nat.add_mul]
      omega
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_right _ step) ?_
    rw [Nat.mul_comm (s-q),Nat.mul_assoc]
    exact Nat.mul_le_mul_left s (ih (by omega))

def factor (q : Nat) := 2*q+1

private theorem margin (hq : p < q) (hd : 2 ≤ d) :
    (factor q+1)^q * d^p ≤ (factor q*d)^q := by
  let t := factor q
  have gap : (t+1)^q ≤ 2*t^q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by unfold t factor;omega)
    have a := Nat.mul_le_mul_right ((t+1)^q) (show t ≤ 2*(t-q) by unfold t factor;omega)
    refine Nat.le_trans a ?_
    rw [Nat.mul_assoc,Nat.mul_left_comm t 2]
    exact Nat.mul_le_mul_left _ (bernoulli (by unfold t factor; omega))
  rw [Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ gap)
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine Nat.le_trans (Nat.mul_le_mul_right _ hd) ?_
  rw [← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by omega) hq

theorem discount (hq : p < q) (hr : 0 < r) : Discount (scale p q r) (factor q) := by
  refine ⟨by unfold factor;omega,?_⟩
  intro d hd n
  let s := factor q
  have pos : 0 < q := by omega
  have a : (s+1)*(root p q r (d*n)-1) ≤ s*d*root p q r n := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pos)).mp
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [Nat.mul_pow (s+1),Nat.mul_pow (s*d),Nat.mul_left_comm r,
      Nat.mul_left_comm r ((s*d)^q)]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (floor p (d*n) pos hr)) ?_
    have b := Nat.pow_le_pow_left (show d*n+1 ≤ d*(n+1) by rw [Nat.mul_succ]; omega) p
    rw [Nat.mul_pow] at b
    apply Nat.le_trans (Nat.mul_le_mul_left _ b)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (margin hq (by omega)) (cover p n pos hr)
  have big : 3 ≤ s := by unfold s factor;omega
  change (s+1)*(root p q r (d*n)+2) ≤ s*(d*(root p q r n+2))
  rw [Nat.mul_add (s+1),← Nat.mul_assoc s d,Nat.mul_add (s*d)]
  rw [Nat.mul_sub,Nat.mul_one] at a
  rcases hd with rfl|rfl <;> omega

/-- These formulations use only integer coefficients and powers. -/
def Below (f : Nat → Nat) (p q : Nat) := ∃ c, ∀ n, f n ^ q ≤ c*(n+1)^p

def Above (f : Nat → Nat) (p q : Nat) := ∃ c, ∀ n, (n+1)^p ≤ c*(f n+1)^q

def Order (f : Nat → Nat) (p q : Nat) := Below f p q ∧ Above f p q

theorem unpack (hq : 0 < q) (h : x^q ≤ C*y^q) : x ≤ C*y := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq)).mp
  rw [Nat.mul_pow]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (base_le_pow _ hq))

theorem below (hq : 0 < q) :
    Below f p q ↔ ∃ c, ∀ n, f n ≤ c*scale p q 1 n := by
  constructor
  · rintro ⟨c,b⟩
    exact ⟨c,fun n => unpack hq (Nat.le_trans (b n) (Nat.mul_le_mul_left _
      (scale_down p n hq)))⟩
  rintro ⟨c,b⟩
  refine ⟨c^q*4^q,fun n => ?_⟩
  have h := Nat.pow_le_pow_left (b n) q
  rw [Nat.mul_pow] at h
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (scale_up p n hq))

theorem above (hq : 0 < q) :
    Above f p q ↔ ∃ c, ∀ n, scale p q 1 n ≤ c*(f n+1) := by
  constructor
  · rintro ⟨c,b⟩
    refine ⟨4^q*c,fun n => unpack hq ?_⟩
    rw [Nat.mul_assoc]
    exact Nat.le_trans (scale_up p n hq) (Nat.mul_le_mul_left _ (b n))
  rintro ⟨c,b⟩
  refine ⟨c^q,fun n => ?_⟩
  have h := Nat.pow_le_pow_left (b n) q
  rw [Nat.mul_pow] at h
  exact Nat.le_trans (scale_down p n hq) h

end IMark.Long.PhaseAverage.Power
