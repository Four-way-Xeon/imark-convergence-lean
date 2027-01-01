import IMark.Research.PhasePowerGauge

/-!
# Transferring both sides of a rational power estimate

A global upper estimate with exponent p/q gives a two-scale comparison
using the slightly larger exponent (2p+1)/(2q). This still has a
discount. The denominator N+1 in its gauge makes the error affordable
at any fixed sufficiently small fraction of N.
-/

namespace IMark.Long.PhaseAverage.Power

open Rank Density PhaseDensity OutcomeLoss

variable {u v p q r d n N m C s K : Nat} {f : Nat → Nat}

theorem below_loss_iff (g : Star u v) (h : p < q) :
    Below (loss u v) p q ↔ Below (total (mismatch u v) 0) p q := by
  have hq : 0 < q := by omega
  have pos (n : Nat) : 0 < scale p q 1 n := by unfold scale;omega
  rw [below hq,below hq]
  exact (loss_prefix g pos).trans (prefix_iff g (discount h (Nat.le_refl 1)) pos)

theorem uniform (g : Star u v) (h : p < q) :
    (∃ c, ∀ a n, total (deficit u v) a n ^ q ≤ c*(n+1)^p) ↔
      (∃ c, ∀ a n, total (mismatch u v) a n ^ q ≤ c*(n+1)^p) := by
  have hq : 0 < q := by omega
  have eq (f : Nat → Nat) :
      (∃ c, ∀ a n, total f a n ^ q ≤ c*(n+1)^p) ↔ Uniform f (scale p q 1) := by
    constructor
    · rintro ⟨c,b⟩
      exact ⟨c,fun a n => unpack hq (Nat.le_trans (b a n)
        (Nat.mul_le_mul_left _ (scale_down p n hq)))⟩
    rintro ⟨c,b⟩
    refine ⟨c^q*4^q,fun a n => ?_⟩
    have bound := Nat.pow_le_pow_left (b a n) q
    rw [Nat.mul_pow] at bound
    rw [Nat.mul_assoc]
    exact Nat.le_trans bound (Nat.mul_le_mul_left _ (scale_up p n hq))
  rw [eq,eq]
  exact uniform_iff g (discount h (Nat.le_refl 1))

private theorem offset {H : Nat → Nat} (h : Discount H s) (a c : Nat) :
    Discount (fun n => a+c*H n) s := by
  refine ⟨h.1,?_⟩
  intro d hd t
  rw [Nat.mul_add,Nat.mul_add d,Nat.mul_add s,Nat.mul_left_comm (s+1) c,
    Nat.mul_left_comm d c,Nat.mul_left_comm s c]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (h.2 d hd t))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right a (by have := h.1;rcases hd with rfl|rfl <;> omega)

noncomputable def localScale (p q N n : Nat) := scale (2*p+1) (2*q) (N+1) n

private theorem later (p : Nat) (hq : 0 < q) (hn : N ≤ n) :
    (n+1)^p ≤ (localScale p q N n)^q := by
  have pos : 0 < 2*q := by omega
  have base := cover (2*p+1) n pos (Nat.succ_pos N)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos N)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm p,Nat.mul_comm q]
  rw [Nat.pow_succ'] at base
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : N+1 ≤ n+1))
    (Nat.le_trans base (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show root (2*p+1) (2*q) (N+1) n ≤ localScale p q N n by unfold localScale scale;omega) _)))

theorem earlier (p : Nat) (hq : 0 < q) (hn : K^(2*q)*(m+1) ≤ N+1) :
    K*(localScale p q N m - 3) ≤ scale p q 1 m := by
  have base := floor (2*p+1) m (show 0 < 2*q by omega) (Nat.succ_pos N)
  let y := localScale p q N m - 3
  have cut : (N+1)*y^(2*q) ≤ (m+1)*((m+1)^p)^2 := by
    rw [← Nat.pow_mul,Nat.mul_comm p,← Nat.pow_succ']
    have eq : y = root (2*p+1) (2*q) (N+1) m - 1 := by unfold y localScale scale;omega
    rwa [eq]
  have use := Nat.le_trans (Nat.mul_le_mul_right (y^(2*q)) hn) cut
  rw [Nat.mul_comm _ (m+1),Nat.mul_assoc,← Nat.mul_pow] at use
  have paid := Nat.le_of_mul_le_mul_left use (Nat.succ_pos m)
  apply (Nat.pow_le_pow_iff_left (by omega : 2*q ≠ 0)).mp
  have max := Nat.pow_le_pow_left (scale_down p m hq) 2
  rw [← Nat.pow_mul (scale p q 1 m),Nat.mul_comm q] at max
  exact Nat.le_trans paid max

def fee (q : Nat) := (6*factor (2*q)+4)*12*25

theorem local_bound (g : Star u v) (h : p < q)
    (b : ∀ t, loss u v t ^ q ≤ C*(t+1)^p) (N m : Nat) :
    total (mismatch u v) 0 m ≤ fee q*(loss u v N+7+C*localScale p q N m) := by
  let H t := loss u v N+7+C*localScale p q N t
  have cap (t : Nat) : total (deficit u v) 0 t ≤ 1*H t := by
    rw [Nat.one_mul]
    have pay : total (deficit u v) 0 t ≤ loss u v t := by
      have := deficit_upper g 0 t
      have := loss_eq g t
      omega
    apply Nat.le_trans pay
    unfold H
    rcases Nat.le_total t N with e|e
    · exact Nat.le_trans (compare g e) (Nat.le_add_right _ _)
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    exact unpack (by omega : 0 < q) (Nat.le_trans (b t)
      (Nat.mul_le_mul_left _ (later p (by omega) e)))
  have disc : Discount H (factor (2*q)) :=
    offset (discount (by omega : 2*p+1 < 2*q) (Nat.succ_pos N)) _ _
  exact prefix_bound g disc (fun t => by unfold H;omega) cap m

private theorem absorb {X E L Y B T : Nat}
    (large : X ≤ B*(E+1)) (low : E ≤ T*(L+7+C*Y))
    (small : (2*(B*T*C)+1)*(Y-3) ≤ X) :
    X ≤ (2*(B*T)*(7+C*3)+2*B)*(L+1) := by
  have a := Nat.le_trans large (Nat.mul_le_mul_left B (Nat.add_le_add_right low 1))
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_add,← Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_right (Y-3)
    (show 2*(B*T*C) ≤ 2*(B*T*C)+1 by omega)
  rw [Nat.mul_sub,Nat.mul_assoc 2,Nat.mul_assoc 2] at b
  have t := Nat.le_trans b small
  have c := Nat.mul_le_mul_left (2*(B*T)) (show L+(7+C*3) ≤ (7+C*3)*(L+1) by
    rw [Nat.mul_succ (7+C*3) L]
    have := Nat.le_mul_of_pos_left L (show 0 < 7+C*3 by omega)
    omega)
  rw [Nat.mul_add (2*(B*T)),Nat.mul_add (2*(B*T)),Nat.mul_assoc 2,
    Nat.mul_assoc 2,Nat.mul_assoc 2,← Nat.mul_assoc (B*T) C] at c
  rw [Nat.add_mul,Nat.mul_assoc (2*(B*T))]
  have := Nat.le_mul_of_pos_right (2*B) (show 0 < L+1 by omega)
  rw [Nat.mul_add (B*T) L] at a
  omega


/-- A low discrepancy count forces a low shortfall without any
prior upper bound. -/
theorem above_errors_of_loss (g : Star u v) (hq : 0 < q)
    (a : Above (loss u v) p q) : Above (total (mismatch u v) 0) p q := by
  obtain ⟨c,h⟩ := (above hq).mp a
  apply (above hq).mpr
  refine ⟨c*43,fun n => Nat.le_trans (h n) ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := loss_le_errors g n
  omega

private theorem at_fraction (g : Star u v) (h : p < q)
    (b : ∀ t, loss u v t ^ q ≤ C*(t+1)^p)
    (lo : ∀ n, scale p q 1 n ≤ K*(total (mismatch u v) 0 n + 1)) (N : Nat) :
    ∃ m, N+1 ≤ (2*(2*(K*fee q*C)+1)^(2*q))*(m+1) ∧
      scale p q 1 m ≤ (2*(K*fee q)*(7+C*3)+2*K)*(loss u v N+1) := by
  let H := 2*(K*fee q*C)+1
  let D := H^(2*q)
  let m := (N+1)/D-1
  have pos : 0 < D := Nat.pow_pos (by unfold H;omega)
  have large : N+1 ≤ (2*D)*(m+1) := by
    have reach : N+1 < ((N+1)/D+1)*D := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have cap := Nat.mul_le_mul_right D (show (N+1)/D+1 ≤ 2*(m+1) by unfold m;omega)
    rw [Nat.mul_right_comm 2 D]
    exact Nat.le_trans (Nat.le_of_lt reach) cap
  refine ⟨m,large,?_⟩
  by_cases e : m = 0
  · rw [e]
    have z := lo 0
    simp only [total,Nat.zero_add,Nat.mul_one] at z
    exact Nat.le_trans (by omega : scale p q 1 0 ≤ 2*(K*fee q)*(7+C*3)+2*K)
      (Nat.le_mul_of_pos_right _ (by omega))
  have paid : D*(m+1) ≤ N+1 := by
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le pos).mp
    unfold m at *
    omega
  exact absorb (lo m) (local_bound g h b N m) (earlier p (by omega) paid)

/-- At any strict rational power upper bound, its corresponding
lower bound transfers from errors back to the aggregate count. -/
theorem above_loss_iff (g : Star u v) (h : p < q) (bound : Below (loss u v) p q) :
    Above (loss u v) p q ↔ Above (total (mismatch u v) 0) p q := by
  have hq : 0 < q := by omega
  refine ⟨above_errors_of_loss g hq,?_⟩
  obtain ⟨C,b⟩ := bound
  intro a
  obtain ⟨K,lo⟩ := (above hq).mp a
  let D := 2*(2*(K*fee q*C)+1)^(2*q)
  let A := 2*(K*fee q)*(7+C*3)+2*K
  refine ⟨D^p*A^q,fun n => ?_⟩
  obtain ⟨m,hi,cap⟩ := at_fraction g h b lo n
  have lim := Nat.pow_le_pow_left hi p
  have pay := Nat.pow_le_pow_left cap q
  rw [Nat.mul_pow] at lim pay
  rw [Nat.mul_assoc]
  exact Nat.le_trans lim (Nat.mul_le_mul_left _ (Nat.le_trans (scale_down p m hq) pay))

theorem order_loss_iff (g : Star u v) (h : p < q) :
    Order (loss u v) p q ↔ Order (total (mismatch u v) 0) p q := by
  have up := below_loss_iff g h
  constructor
  · rintro ⟨b,a⟩
    exact ⟨up.mp b,above_errors_of_loss g (by omega) a⟩
  rintro ⟨b,a⟩
  exact ⟨up.mpr b,(above_loss_iff g h (up.mpr b)).mpr a⟩

end IMark.Long.PhaseAverage.Power
