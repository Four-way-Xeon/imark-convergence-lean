import IMark.Research.OffsetGrid

/-!
# Exact quotient projections at multiples of powers of six

A truncated weight at a 6^k-aligned heap can be computed using exact
quotients only. The reachable part is cut out by the inequality
2^i (3^j+1) ≤ 2*r+2. This can be smaller than the depth-k triangle.
The argument about the weight uses no restriction on the two moves.
The corridor application requires the step u+v to be coprime to six.
-/

namespace IMark.Long.Aligned

open OffsetGrid

variable {u v n m k r s i j : Nat}

/-- A genuine zero at an exact quotient in the indicated cost range. -/
def Hit (u v n k r : Nat) : Prop :=
  ∃ i j y, i+j ≤ k ∧ 2^i*(3^j+1) ≤ 2*r+2 ∧
    n = 2^i*(3^j*y) ∧ value u v y = 0

theorem Hit.self (hz : value u v n = 0) : Hit u v n k r :=
  ⟨0,0,n,by omega,by simp,by simp,hz⟩

theorem Hit.half (h : Hit u v (n/2) k s) (hd : 2 ∣ n) (hs : 2*s+1 ≤ r) :
    Hit u v n (k+1) r := by
  obtain ⟨i,j,y,hi,hc,he,hz⟩ := h
  refine ⟨i+1,j,y,by omega,?_,?_,hz⟩
  · rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    omega
  rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← he]
  omega

theorem Hit.third (h : Hit u v (n/3) k s) (hd : 3 ∣ n) (hs : 3*s+1 ≤ r) :
    Hit u v n (k+1) r := by
  obtain ⟨i,j,y,hi,hc,he,hz⟩ := h
  refine ⟨i,j+1,y,by omega,?_,?_,hz⟩
  · have hp : 0 < 2^i := Nat.pow_pos (by decide)
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
    rw [Nat.mul_succ] at hc
    omega
  rw [Nat.pow_succ,Nat.mul_comm (3^j),Nat.mul_assoc,Nat.mul_left_comm (2^i) 3,← he]
  omega

private theorem twice (u v n : Nat) : weight u v (2*n)+1 ≤ 2*(weight u v n+1) := by
  by_cases hz : value u v (2*n) = 0
  · have := mt weight_pos.mp (not_not_intro hz)
    omega
  rw [weight_eq hz,half_exact (Nat.dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

private theorem thrice (u v n : Nat) : 2*weight u v (3*n)+1 ≤ 3*(2*weight u v n+1) := by
  by_cases hz : value u v (3*n) = 0
  · have := mt weight_pos.mp (not_not_intro hz)
    omega
  rw [weight_eq hz,third_exact (Nat.dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  omega

/-- Divide by all twos before the threes. This costs at most the
displayed amount, even when the original step is not five. -/
theorem cost (hz : value u v m = 0) (i j : Nat) :
    2*weight u v (2^i*(3^j*m))+2 ≤ 2^i*(3^j+1) := by
  have lo (t : Nat) : 2*weight u v (3^t*m)+1 ≤ 3^t := by
    induction t with
    | zero =>
      have := mt weight_pos.mp (not_not_intro hz)
      simp only [Nat.pow_zero,Nat.one_mul]
      omega
    | succ t ih =>
      have := thrice u v (3^t*m)
      rw [Nat.pow_succ,Nat.mul_comm (3^t),Nat.mul_assoc]
      omega
  induction i with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    have := lo j
    omega
  | succ i ih =>
    have := twice u v (2^i*(3^j*m))
    rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,Nat.mul_assoc]
    omega

theorem Hit.bound (h : Hit u v n k r) : weight u v n ≤ r := by
  obtain ⟨i,j,y,_,hc,rfl,hz⟩ := h
  have := cost hz i j
  omega

private theorem split_weight (hd : 6 ∣ n) (hz : value u v n ≠ 0) :
    weight u v n = 1 + min (2*weight u v (n/2)) (3*weight u v (n/3)) := by
  rw [weight_eq hz,half_exact (by omega),third_exact (by omega),
    show n%2 = 0 by omega,show (2*n)%3 = 0 by omega,Nat.add_zero,Nat.add_zero]

/-- In the indicated range of costs there is no rounding term at all. -/
theorem weight_iff (hd : 6^k ∣ n) (hr : r+2 ≤ 2^(k+1)) :
    weight u v n ≤ r ↔ Hit u v n k r := by
  refine ⟨?_,Hit.bound⟩
  intro hw
  induction k generalizing n r with
  | zero =>
    apply Hit.self
    by_cases hz : value u v n = 0
    · exact hz
    have := weight_pos.mpr hz
    simp at hr
    omega
  | succ k ih =>
    by_cases hz : value u v n = 0
    · exact Hit.self hz
    obtain ⟨h₆,h₂,h₃⟩ := Grid.divisibility hd
    rw [split_weight h₆ hz] at hw
    rw [Nat.pow_succ 2 (k+1)] at hr
    by_cases le : 2*weight u v (n/2) ≤ 3*weight u v (n/3)
    · apply Hit.half (s := weight u v (n/2)) _ (by omega) (by omega)
      exact ih h₂ (by omega) (Nat.le_refl _)
    apply Hit.third (s := weight u v (n/3)) _ (by omega) (by omega)
    exact ih h₃ (by omega) (Nat.le_refl _)

theorem minimum (hd : 6^k ∣ n) (hr : weight u v n+2 ≤ 2^(k+1)) :
    ∃ i j y, i+j ≤ k ∧ 2^i*(3^j+1) = 2*weight u v n+2 ∧
      n = 2^i*(3^j*y) ∧ value u v y = 0 := by
  obtain ⟨i,j,y,hi,hc,eq,hz⟩ := (weight_iff hd hr).mp (Nat.le_refl _)
  exact ⟨i,j,y,hi,Nat.le_antisymm hc (by rw [eq]; exact cost hz _ _),eq,hz⟩

/-- If dividing by three first is optimal, an optimal zero is reached
by divisions by three alone. A later halving would make it cheaper
to move that halving before the first division by three. -/
theorem third_only (hd : 6^(k+1) ∣ n) (hr : weight u v n+2 ≤ 2^(k+2))
    (hz : value u v n ≠ 0) (le : 3*weight u v (n/3) ≤ 2*weight u v (n/2)) :
    ∃ j y, j ≤ k ∧ 2*weight u v n+1 = 3^(j+1) ∧
      n = 3^(j+1)*y ∧ value u v y = 0 := by
  obtain ⟨h₆,_,h₃⟩ := Grid.divisibility hd
  have hw := split_weight h₆ hz
  rw [Nat.min_eq_right le] at hw
  rw [Nat.pow_succ 2 (k+1)] at hr
  obtain ⟨i,j,y,hij,hc,he,hy⟩ :=
    minimum h₃ (show weight u v (n/3)+2 ≤ 2^(k+1) by omega)
  have eq : n = 2^i*(3^(j+1)*y) := by
    rw [Nat.pow_succ,Nat.mul_comm (3^j),Nat.mul_assoc,Nat.mul_left_comm (2^i) 3,← he]
    omega
  have lower := cost hy i (j+1)
  rw [← eq,Nat.pow_succ,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at lower
  rw [Nat.mul_succ] at hc
  have small : 2^i ≤ 1 := by omega
  have iz : i = 0 := by
    cases i with
    | zero => rfl
    | succ a =>
      have hp : 0 < 2^a := Nat.pow_pos (by decide)
      rw [Nat.pow_succ] at small
      omega
  subst i
  simp only [Nat.pow_zero,Nat.one_mul] at hc eq
  exact ⟨j,y,by omega,by rw [Nat.pow_succ]; omega,eq,hy⟩

private theorem collision {a : Nat} (eq : 2^(i+1)*(3^a+1) = 3^(j+1)+1) : j = 0 := by
  have rem (b : Nat) : 3^b%8 = 1 ∨ 3^b%8 = 3 := by
    induction b with
    | zero => decide
    | succ b ih => rw [Nat.pow_succ]; omega
  have ha := rem a
  have hj := rem (j+1)
  cases i with
  | zero =>
    have h : a = 0 := by
      cases a with
      | zero => rfl
      | succ t =>
        rw [Nat.pow_succ 3 t,Nat.pow_succ 3 j] at eq
        omega
    subst a
    rw [Nat.pow_succ 3 j] at eq
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    omega
  | succ i =>
    have div : 2 ∣ 3^a+1 := by omega
    obtain ⟨b,hb⟩ := div
    have he : 8 ∣ 3^(j+1)+1 := by
      rw [← eq,hb,Nat.pow_succ,Nat.pow_succ]
      exact ⟨2^i*b,by rw [show 8 = 2*2*2 by decide]; ac_rfl⟩
    omega

/-- Except at weight one, a nonzero current heap has a unique cheaper
first division throughout the aligned range. -/
theorem tie_iff (hd : 6^(k+1) ∣ n) (hr : weight u v n+2 ≤ 2^(k+2))
    (hz : value u v n ≠ 0) :
    2*weight u v (n/2) = 3*weight u v (n/3) ↔
      value u v (n/2) = 0 ∧ value u v (n/3) = 0 := by
  constructor
  · intro he
    obtain ⟨j,_,_,hj,_⟩ := third_only hd hr hz (by omega)
    obtain ⟨h₆,h₂,_⟩ := Grid.divisibility hd
    have hw := split_weight h₆ hz
    rw [Nat.pow_succ 2 (k+1)] at hr
    obtain ⟨i,a,_,_,hc,_⟩ :=
      minimum h₂ (show weight u v (n/2)+2 ≤ 2^(k+1) by omega)
    have eq : 2^(i+1)*(3^a+1) = 3^(j+1)+1 := by
      rw [Nat.pow_succ 2 i,Nat.mul_comm (2^i),Nat.mul_assoc,hc]
      omega
    have hj₀ := collision eq
    rw [hj₀] at hj
    have h₃ := weight_pos (u := u) (v := v) (n := n/3)
    have h₂ := weight_pos (u := u) (v := v) (n := n/2)
    omega
  rintro ⟨left,right⟩
  have := mt weight_pos.mp (not_not_intro left)
  have := mt weight_pos.mp (not_not_intro right)
  omega

private theorem equal_cost_lt {a b : Nat} (hlt : i < a)
    (eq : 2^i*(3^j+1) = 2^a*(3^b+1)) : a = i+1 ∧ j = 1 ∧ b = 0 := by
  let t := a-i-1
  rw [show a = i+(t+1) by unfold t; omega,Nat.pow_add,Nat.mul_assoc] at eq
  have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) (by decide : 0 < 2)) eq
  have p₂ : 0 < 2^t := Nat.pow_pos (by decide)
  have p₃ : 0 < 3^b := Nat.pow_pos (by decide)
  have large := Nat.mul_le_mul_left (2^(t+1)) (show 2 ≤ 3^b+1 by omega)
  rw [Nat.pow_succ] at large
  rw [Nat.pow_succ 2 t] at he
  have hj : j = 1 := by
    cases j with
    | zero => omega
    | succ s =>
      have h : 2^(t+1)*(3^b+1) = 3^(s+1)+1 := by rw [Nat.pow_succ 2 t,← he]
      rw [collision h]
  rw [hj] at he
  have := Nat.lt_pow_self (n := t) (by decide : 1 < 2)
  have ht : t = 0 := by
    by_cases e : t = 0
    · exact e
    omega
  rw [ht] at he
  have := Nat.lt_pow_self (n := b) (by decide : 1 < 3)
  unfold t at ht
  omega

/-- Complete classification of collisions in the integer cost.
All ties are between the two children of one pure binary quotient. -/
theorem equal_cost {a b : Nat} (eq : 2^i*(3^j+1) = 2^a*(3^b+1)) :
    (i = a ∧ j = b) ∨ (a = i+1 ∧ j = 1 ∧ b = 0) ∨
    (i = a+1 ∧ b = 1 ∧ j = 0) := by
  rcases Nat.lt_trichotomy i a with lt|same|gt
  · exact .inr (.inl (equal_cost_lt lt eq))
  · subst a
    have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := i) (by decide : 0 < 2)) eq
    refine .inl ⟨rfl,?_⟩
    rcases Nat.lt_trichotomy j b with lt|same|gt
    · have := Nat.pow_lt_pow_right (by decide : 1 < 3) lt
      omega
    · exact same
    have := Nat.pow_lt_pow_right (by decide : 1 < 3) gt
    omega
  exact .inr (.inr (equal_cost_lt gt eq.symm))

/-- Both coordinates fit the cost estimate. In particular the total
divisor is at most 2*r+1, independently of the depth k. -/
theorem size (hc : 2^i*(3^j+1) ≤ 2*r+2) :
    2^i*3^j ≤ 2*r+1 ∧ 2^(i+j) ≤ r+1 := by
  have pp : 0 < 2^i := Nat.pow_pos (by decide)
  have power (j : Nat) : 2*2^j ≤ 3^j+1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      have : 0 < 3^j := Nat.pow_pos (by decide)
      omega
  have ht := Nat.mul_le_mul_left (2^i) (power j)
  rw [Nat.mul_left_comm (2^i) 2,← Nat.pow_add] at ht
  refine ⟨?_,by omega⟩
  rw [Nat.mul_succ] at hc
  omega

/-- A failed cost test gives a whole corridor, including the absence
of zero-valued division followers at the later positions. -/
theorem corridor (hu : 0 < u) (hv : u < v) (hp : Grid.GoodStep (u+v))
    (hd : 6^k ∣ n) (hr : r+2 ≤ 2^(k+1)) (miss : ¬ Hit u v n k r) :
    Grid.Corridor u v n r := by
  induction k generalizing n r with
  | zero =>
    have eq : r = 0 := by omega
    subst r
    refine ⟨fun _ _ _ lt => False.elim (by omega),?_⟩
    intro m t he ht hz
    rw [show t = 0 by omega,Nat.zero_mul,Nat.add_zero] at he
    exact miss (Hit.self (he ▸ hz))
  | succ k ih =>
    obtain ⟨h₆,h₂,h₃⟩ := Grid.divisibility hd
    rw [Nat.pow_succ 2 (k+1)] at hr
    have gates (m t : Nat) (he : m+t*(u+v) = n) (ht : t < r) :
        0 ∉ divValues u v m := by
      intro gate
      rcases Tracks.gate_cases gate with ⟨hm,hz⟩|⟨hm,hz⟩
      · obtain ⟨s,rfl⟩ := hp.1 t (by omega)
        rw [Nat.mul_assoc] at he
        have child : ¬Hit u v (n/2) k s := fun h => miss (h.half (by omega) (by omega))
        exact (ih h₂ (by omega) child).2 (m/2) s (by omega) (by omega) hz
      · obtain ⟨s,rfl⟩ := hp.2 t (by omega)
        rw [Nat.mul_assoc] at he
        have child : ¬Hit u v (n/3) k s := fun h => miss (h.third (by omega) (by omega))
        exact (ih h₃ (by omega) child).2 (m/3) s (by omega) (by omega) hz
    refine ⟨gates,?_⟩
    intro m t
    induction t generalizing m with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      rintro rfl _ hz
      exact miss (Hit.self hz)
    | succ t step =>
      intro he ht hz
      rw [Nat.succ_mul] at he
      have eq : m+(u+v)+t*(u+v) = n := by omega
      exact step _ eq (by omega)
        ((Tracks.real_step hu hv hz).2.2.mpr (gates _ _ eq (by omega)))

/-- A true zero anywhere in the short progression suffices. -/
theorem project (hu : 0 < u) (hv : u < v) (hp : Grid.GoodStep (u+v))
    (hd : 6^k ∣ n) (hr : r+2 ≤ 2^(k+1)) (he : m+r*(u+v) = n)
    (hz : value u v m = 0) : Hit u v n k r :=
  Classical.byContradiction fun miss =>
    (corridor hu hv hp hd hr miss).2 m r he (Nat.le_refl _) hz

/-- The same cost test is necessary under uniform convergence. -/
theorem cover {c : Nat} (hu : 0 < u) (hv : u < v) (hp : Grid.GoodStep (u+v))
    (hc : PaperBound u v c) (hd : 6^k ∣ n) (hr : r+2 ≤ 2^(k+1))
    (lo : r*(u+v)+v ≤ n+1) (hi : c < r*(u+v)+v) : Hit u v n k r := by
  apply Classical.byContradiction
  intro miss
  have a := corridor hu hv hp hd hr miss
  let b := n-r*(u+v)
  have he : b+r*(u+v) = n := by unfold b; omega
  apply Nat.not_le.mpr hi
  apply Tracks.track_bound hu hv hc (n := b) (by omega) _
    (by rw [he]; exact fun hz => miss (Hit.self hz))
  intro j hj hj'
  refine a.1 _ (r-j) ?_ (by omega)
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hj']
  exact he

/-- Retain an arbitrary common factor T while descending to a genuine
zero. The bound on d is linear in the horizontal displacement. -/
theorem Hit.retain {T : Nat} (h : Hit u v n k r) (hd : 6^k*T ∣ n) :
    ∃ d y, 0 < d ∧ d ∣ 6^k ∧ d ≤ 2*r+1 ∧
      n = d*y ∧ T ∣ y ∧ value u v y = 0 := by
  obtain ⟨i,j,y,hi,hc,eq,hz⟩ := h
  rw [← Nat.mul_assoc] at eq
  have p : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have d : 2^i*3^j ∣ 6^k := by
    rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  refine ⟨_,y,p,d,(size hc).1,eq,?_,hz⟩
  obtain ⟨z,he⟩ := Nat.dvd_trans (Nat.mul_dvd_mul d (Nat.dvd_refl T)) hd
  rw [eq,Nat.mul_assoc (2^i*3^j)] at he
  exact ⟨z,Nat.eq_of_mul_eq_mul_left p he⟩

/-- A zero r blocks to the left of a highly aligned centre forces a
zero at an exact smooth quotient, retaining k arbitrary powers of six. -/
theorem centre_power {h : Nat} (hu : 0 < u) (hv : u < v) (sum : u+v = 5)
    (hd : 6^(k+h) ∣ n) (hr : r+2 ≤ 2^(h+1)) (he : m+r = n)
    (hz : value u v (5*m) = 0) :
    ∃ d y, 0 < d ∧ d ∣ 6^h ∧ d ≤ 2*r+1 ∧ n = d*y ∧
      6^k ∣ y ∧ value u v (5*y) = 0 := by
  obtain ⟨w,hw⟩ := hd
  have mult : 6^h*(5*6^k) ∣ 5*n := by
    refine ⟨w,?_⟩
    rw [hw,Nat.pow_add]
    ac_rfl
  have fact := project hu hv (by rw [sum]; exact Grid.good_five)
    (Nat.dvd_trans (Nat.dvd_mul_right _ _) mult) hr (by rw [sum]; omega) hz
  obtain ⟨d,_,pd,dd,bd,eq,⟨z,rfl⟩,hit⟩ := fact.retain mult
  rw [Nat.mul_assoc 5] at eq hit
  rw [Nat.mul_left_comm d 5] at eq
  exact ⟨d,6^k*z,pd,dd,bd,by omega,Nat.dvd_mul_right _ _,hit⟩

/-- The extreme permitted divisor 2*r+1 can only be a power of three. -/
theorem extreme (hc : 2^i*(3^j+1) ≤ 2*r+2) (he : 2^i*3^j = 2*r+1) :
    i = 0 ∧ 3^j = 2*r+1 := by
  rw [Nat.mul_succ] at hc
  have := Nat.lt_pow_self (n := i) (by decide : 1 < 2)
  have hi : i = 0 := by omega
  rw [hi,Nat.pow_zero,Nat.one_mul] at he
  exact ⟨hi,he⟩

end IMark.Long.Aligned
