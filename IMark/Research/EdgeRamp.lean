import IMark.Research.RankCuts
import IMark.Research.Edge14Joint

/-!
# Two exact linear stretches around a smooth multiple

Let n be divisible by two powers, one of two and one of three,
both strictly greater than t. At distance 5t in either direction
every exact smooth denominator divides t. A marked heap there
would have low weight, and the one-sided edge bounds also limit
its preceding weight. This yields a stretch of unit growth on
each side of n. The value at n may itself have dropped.

The argument applies to both games, on every residue modulo five.
There is no hypothesis about the existence of a last losing heap.
-/

namespace IMark.Long.EdgeRamp

open OffsetGrid Multiples

variable {u v n y m t k p a b i j : Nat}

abbrev W (u v n : Nat) := weight u v (n-5)

/-- Threshold for forward growth. -/
def K (u : Nat) := if u=1 then 124 else 36

private theorem cap (off : ¬p^k ∣ n) : ∃ i, i < k ∧ p^i ∣ n ∧ ¬p^(i+1) ∣ n := by
  induction k with
  | zero => exact False.elim (off (by simp))
  | succ k ih =>
    by_cases h : p^k ∣ n
    · exact ⟨k,by omega,h,off⟩
    obtain ⟨i,lo,dv,no⟩ := ih h
    exact ⟨i,by omega,dv,no⟩

private theorem exponent {x : Nat} (off : ¬p^(i+1) ∣ p^a*x) : a ≤ i :=
  Nat.le_of_not_gt fun hi => off (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow p hi) _)

/-- A losing quotient bounds both the new price and the
preceding weight using only the available exponents. -/
theorem marked_bounds (g : Rank.Star u v) (two : ¬2^(i+1) ∣ n) (three : ¬3^(j+1) ∣ n)
    (hit : Marked u v n) :
    weight u v n+1 ≤ 2^i*3^j ∧ W u v n+2 ≤ (K u+1)*(2^i*3^j) := by
  have hh := hit
  obtain ⟨a,b,x,e,z⟩ := hit
  have da : ¬2^(i+1) ∣ 2^a*(3^b*x) := e ▸ two
  have db : ¬3^(j+1) ∣ 3^b*x := fun h => three (by rw [e];exact Nat.dvd_mul_left_of_dvd h _)
  have la := exponent da
  have lb := exponent db
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) la
  constructor
  · have up := entry_bound z a b
    rw [← e] at up
    have long := Nat.le_mul_of_pos_right (2^a) (Nat.pow_pos (n := b) (by decide : 0 < 3))
    have more := Nat.mul_le_mul pow (Nat.pow_le_pow_right (by decide : 0 < 3) lb)
    omega
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have off : ¬3^(j-b+1) ∣ x := by
      intro h
      apply db
      rw [show j+1=b+(j-b+1) by omega,Nat.pow_add]
      exact Nat.mul_dvd_mul_left _ h
    have cost := Nat.mul_le_mul_left (2^a) (Nat.mul_le_mul_left (3^b) (Edge14.limit z off))
    rw [Nat.mul_left_comm (3^b) 125,← Nat.pow_add,Nat.add_sub_of_le lb,
      Nat.mul_left_comm (2^a) 125] at cost
    rw [e]
    exact Nat.le_trans (Edge14.smooth_le x a b)
      (Nat.le_trans cost (Nat.mul_le_mul_left 125 (Nat.mul_le_mul_right _ pow)))
  exact Edge23.marked_le two three hh

/-- The two powers used for alignment may have different exponents. -/
structure Aligned (n t : Nat) : Prop where
  two : ∃ a, t < 2^a ∧ 2^a ∣ n
  three : ∃ b, t < 3^b ∧ 3^b ∣ n

theorem Aligned.trim (h : Aligned n t) (lo : k ≤ t) : Aligned n k := by
  obtain ⟨⟨a,s,d⟩,⟨b,r,e⟩⟩ := h
  exact ⟨⟨a,by omega,d⟩,⟨b,by omega,e⟩⟩

theorem Aligned.six (dv : 6^k ∣ n) (small : t < 2^k) : Aligned n t := by
  rw [show 6^k=2^k*3^k from Nat.mul_pow 2 3 k] at dv
  exact ⟨⟨k,small,Nat.dvd_trans (Nat.dvd_mul_right _ _) dv⟩,
    ⟨k,Nat.lt_of_lt_of_le small (Nat.pow_le_pow_left (by decide) _),
      Nat.dvd_trans (Nat.dvd_mul_left _ _) dv⟩⟩

private theorem difference (rel : y=n+5*t ∨ n=y+5*t) (co : Nat.Coprime p 5)
    (dn : p ∣ n) (dy : p ∣ y) : p ∣ t := by
  apply co.dvd_of_dvd_mul_left
  rcases rel with h|h
  · exact (Nat.dvd_add_right dn).mp (h ▸ dy)
  exact (Nat.dvd_add_right dy).mp (h ▸ dn)

/-- Even the entire smooth part of the displaced heap divides
the displacement measured in steps of five. -/
theorem Aligned.factor (h : Aligned n t) (pos : 0 < t) (rel : y=n+5*t ∨ n=y+5*t) :
    ∃ i j, 2^i*3^j ∣ t ∧ ¬2^(i+1) ∣ y ∧ ¬3^(j+1) ∣ y := by
  obtain ⟨⟨a,small,even⟩,⟨b,short,third⟩⟩ := h
  have cp (i) := (by decide : Nat.Coprime 2 5).pow_left i
  have cq (j) := (by decide : Nat.Coprime 3 5).pow_left j
  have two : ¬2^a ∣ y := fun hy =>
    Nat.not_le_of_lt small (Nat.le_of_dvd pos (difference rel (cp a) even hy))
  have three : ¬3^b ∣ y := fun hy =>
    Nat.not_le_of_lt short (Nat.le_of_dvd pos (difference rel (cq b) third hy))
  obtain ⟨i,lo,di,hi⟩ := cap two
  obtain ⟨j,lt,dj,hj⟩ := cap three
  have t₂ := difference rel (cp i) (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) even) di
  have t₃ := difference rel (cq j) (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) third) dj
  exact ⟨i,j,(((by decide : Nat.Coprime 2 3).pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    t₂ t₃,hi,hj⟩

theorem Aligned.bounds (h : Aligned n t) (g : Rank.Star u v) (pos : 0 < t)
    (rel : y=n+5*t ∨ n=y+5*t) (hit : Marked u v y) :
    weight u v y+1 ≤ t ∧ W u v y+2 ≤ (K u+1)*t := by
  obtain ⟨i,j,dv,off,miss⟩ := h.factor pos rel
  obtain ⟨a,b⟩ := marked_bounds g off miss hit
  have le := Nat.le_of_dvd pos dv
  exact ⟨Nat.le_trans a le,Nat.le_trans b (Nat.mul_le_mul_left _ le)⟩

/-- There are no marked heaps in the indicated right interval.
The initial position n itself is unrestricted. -/
theorem right (g : Rank.Star u v) (h : Aligned n t) (high : K u*t ≤ weight u v n) :
    weight u v (n+5*t)=weight u v n+t ∧ (0<t → ¬Marked u v (n+5*t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ] at high
    have old := (ih (h.trim (by omega)) (by omega)).1
    have prior : W u v (n+5*(t+1))=weight u v n+t := by
      unfold W
      rwa [show n+5*(t+1)-5=n+5*t by omega]
    have miss : ¬Marked u v (n+5*(t+1)) := by
      intro hit
      have low := (h.bounds g (by omega) (.inl rfl) hit).2
      rw [prior,Nat.add_mul,Nat.mul_succ] at low
      omega
    have step := rise_eq g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) (by omega) miss
    exact ⟨step.trans (congrArg (·+1) prior),fun _ => miss⟩

/-- Unit growth also holds strictly to the left of n. Anchor
this stretch at n−5 so that it need not cross the central drop. -/
theorem left (g : Rank.Star u v) (h : Aligned n t) (pos : 0 < t) (room : 5*t ≤ n)
    (high : 2*t ≤ W u v n+1) :
    weight u v (n-5*t)+t=W u v n+1 ∧ ¬Marked u v (n-5*t) := by
  have result : weight u v (n-5*t)+t=W u v n+1 := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases z : t=0
      · subst t;simp [W]
      have prev := ih (h.trim (by omega)) (by omega) (by omega) (by omega)
      have miss : ¬Marked u v (n-5*t) := by
        intro hit
        have low := ((h.trim (show t ≤ t+1 by omega)).bounds g (by omega) (.inr (by omega)) hit).1
        omega
      have step := rise_eq g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) (by omega) miss
      rw [show n-5*t-5=n-5*(t+1) by omega] at step
      omega
  refine ⟨result,fun hit => ?_⟩
  have low := (h.bounds g pos (.inr (by omega)) hit).1
  omega

/-- A uniform elementary size bound also handles small heaps and
the truncations in the two projections. -/
theorem size (g : Rank.Star u v) (n : Nat) : 5*weight u v n ≤ n+11 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 5
    · have small : ∀ i : Fin 5, 5*weight u v i.val ≤ i.val+11 := by
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
      exact small ⟨n,h⟩
    have := ih (n-5) (by omega)
    have := rise g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) (by omega : 5 ≤ n)
    omega

theorem left_room (g : Rank.Star u v) (align : Aligned n t) (pos : 0<t)
    (high : 2*t ≤ W u v n+1) : 5*t ≤ n := by
  obtain ⟨a,lt,dv⟩ := align.two
  have even : 2 ∣ n := by
    cases a with
    | zero => rw [Nat.pow_zero] at lt;omega
    | succ a => exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ a+1)) dv
  have low : 5<n := by
    have := weight_le u v (n-5)
    unfold W at high
    omega
  have := size g (n-5)
  unfold W at high
  omega

/-- A finite ceiling for all weights is strictly stronger on the
multiples of a sufficiently large power of six. -/
theorem contraction (g : Rank.Star u v) {M : Nat} (bound : ∀ m, weight u v m ≤ M)
    (dv : 6^k ∣ n) (large : M < K u*2^k) :
    (K u+1)*weight u v n < K u*(M+1) := by
  have pos : 0 < K u := by unfold K;split <;> decide
  have step : weight u v n / K u < 2^k :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt (bound n) large)
  have h := (right g (Aligned.six dv step) (Nat.mul_div_le _ _)).1
  have up := bound (n+5*(weight u v n/K u))
  rw [h] at up
  have low := Nat.lt_mul_div_succ (weight u v n) pos
  have le := Nat.mul_le_mul_left (K u) up
  rw [Nat.mul_add] at le
  rw [Nat.mul_succ] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]
  omega

/-- Exact formulas on both sides, leaving the central jump free. -/
theorem both (g : Rank.Star u v) (h : Aligned n t) (pos : 0<t)
    (high : K u*t ≤ weight u v n) :
    weight u v (n-5*t)+t=W u v n+1 ∧ weight u v (n+5*t)=weight u v n+t ∧
    ¬Marked u v (n-5*t) ∧ ¬Marked u v (n+5*t) := by
  have lo : 2 ≤ K u := by unfold K;split <;> decide
  have big := Nat.le_trans (Nat.mul_le_mul_right t lo) high
  have room : 5 ≤ n := by
    by_cases small : n < 5
    · have := size g n
      have enough : 36 ≤ K u := by unfold K;split <;> decide
      have := Nat.le_mul_of_pos_right (K u) pos
      omega
    omega
  have prev := rise g.pos.1 g.pos.2 (by unfold Rank.Star at g;omega) room
  have old : 2*t ≤ W u v n+1 := Nat.le_trans big prev
  obtain ⟨a,b⟩ := left g h pos (left_room g h pos old) old
  obtain ⟨c,d⟩ := right g h high
  exact ⟨a,c,b,d pos⟩

end IMark.Long.EdgeRamp
