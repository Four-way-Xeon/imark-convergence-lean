import IMark.Research.PhaseLower

/-!
# A local comparison at two scales

Under any fixed polylogarithmic upper bound, the number of individual
errors below m is controlled by a single count at any N ≥ m². In the
averaging proof use the logarithm of 1 + floor(t/m) as the length gauge.
It is bounded at m and dominates the ordinary logarithm beyond m².
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud OutcomeLoss

variable {u v k p m n N C : Nat}

private def gauge (p m t : Nat) := shiftedLog p (t/m+1)

private theorem valid (p : Nat) (hm : 0 < m) : Discount (gauge p m) 3 := by
  refine ⟨by decide,?_⟩
  intro d hd t
  have hi : d*t/m+1 ≤ d*(t/m+1) := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul hm).mp
      (Nat.lt_succ_self _)) (by omega)
  have log : (d*t/m+1).log2 ≤ (d*(t/m+1)).log2 :=
    log_upper (Nat.lt_of_le_of_lt hi Nat.lt_log2_self)
  have same : shiftedLog p (d*t/m+1) ≤ shiftedLog p (d*(t/m+1)) := by
    apply Nat.pow_le_pow_left; omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ same) ((shiftedDiscount p).2 _ hd _)

private theorem past (p : Nat) (hm : 0 < m) (large : m*m ≤ n) :
    polylog p n ≤ 2^p * gauge p m n := by
  let q := n/m+1
  have h : m ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr large
  have less : n < q*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have size : n < 2^(q.log2+(q.log2+1)+1) := by
    rw [show q.log2+(q.log2+1)+1 = (q.log2+1)+(q.log2+1) by omega,Nat.pow_add]
    apply Nat.lt_of_lt_of_le less
    apply Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self)
    exact Nat.le_trans (by unfold q;omega : m ≤ q) (Nat.le_of_lt Nat.lt_log2_self)
  have log := log_upper size
  change (n.log2+1)^p ≤ 2^p * (q.log2+1+6*p)^p
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  omega

/-- The same large-scale count is valid for all m in [1,sqrt N]. -/
theorem two_scales (g : Star u v) (hm : 0 < m) (large : m*m ≤ N)
    (b : ∀ t, loss u v t ≤ C*polylog p t) :
    total (mismatch u v) 0 m ≤
      264*shiftedLog p 2 * (loss u v N + (31+C*2^p)) := by
  have cap (t : Nat) :
      total (deficit u v) 0 t ≤ (loss u v N+7+C*2^p)*gauge p m t := by
    have a : total (deficit u v) 0 t ≤ loss u v t := by
      have := deficit_upper g 0 t
      have := loss_eq g t
      omega
    refine Nat.le_trans a ?_
    rw [Nat.add_mul]
    by_cases early : t ≤ N
    · have pos : 0 < gauge p m t := Nat.pow_pos (by omega)
      exact Nat.le_trans (compare g early) (Nat.le_trans
        (Nat.le_mul_of_pos_right _ pos) (Nat.le_add_right _ _))
    apply Nat.le_trans (b t)
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (past p hm (by omega))
  have h := prefix_bound g (valid p hm) (fun _ => Nat.pow_pos (by omega)) cap m
  rw [gauge,Nat.div_self hm] at h
  rw [show loss u v N + (31+C*2^p) = loss u v N+7+C*2^p+24 by omega,
    Nat.mul_right_comm 264]
  exact h

theorem loss_le_errors (g : Star u v) (n : Nat) :
    loss u v n ≤ 5*total (mismatch u v) 0 n+42 := by
  let f := mismatch u v
  have shift (i a n : Nat) : total (fun x => f (x+i)) a n = total f (a+i) n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [total,ih,total.eq_2 f,show a+1+i=a+i+1 by omega]
  have pay : total (deficit u v) 0 n ≤ 5*total (mismatch u v) 0 (n+4) := by
    refine Nat.le_trans (mono (fun i _ _ => reverse g i)) ?_
    rw [show (fun i => total (mismatch u v) i 5) = fun i => total (fun x => f (i+x)) 0 5
      by rfl,swap (fun i t => f (t+i))]
    apply upper
    intro i _ hi
    rw [shift]
    exact within f (by omega) (by omega)
  rw [total_add] at pay
  have tail := upper (f := mismatch u v) (A := 0+n) (N := 4) (C := 1)
    (fun i _ _ => by unfold mismatch;split <;> omega)
  have := GrowthRough.deficit_lower g 0 n
  have := loss_eq g n
  omega

private theorem absorb {f : Nat → Nat} {A B : Nat}
    (h : ∀ n, B ≤ n → polylog (k+1) n ≤ C*f n+A) : Lower f (k+1) := by
  refine ⟨B+2^(2*A),2*C,fun n hn => ?_⟩
  have big := log_lower (show 2^(2*A) ≤ n by omega)
  have large : n.log2+1 ≤ polylog (k+1) n := by
    rw [polylog,Nat.pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have := h n (Nat.le_trans (Nat.le_add_right _ _) hn)
  rw [Nat.mul_assoc]
  omega

theorem lower_errors_of_loss (g : Star u v) (h : Lower (loss u v) (k+1)) :
    Lower (total (mismatch u v) 0) (k+1) := by
  obtain ⟨b,c,a⟩ := h
  apply absorb (B := b) (C := c*5) (A := c*42)
  intro n hn
  have bound := Nat.le_trans (a n hn) (Nat.mul_le_mul_left c (loss_le_errors g n))
  rwa [Nat.mul_add,← Nat.mul_assoc] at bound

/-- p and k are independent. Only a coarse polylogarithmic upper
bound is needed to convert a lower bound of any fixed degree. -/
theorem lower_loss_iff (g : Star u v) (lim : LossBound u v (polylog p)) (k : Nat) :
    Lower (loss u v) (k+1) ↔ Lower (total (mismatch u v) 0) (k+1) := by
  refine ⟨lower_errors_of_loss g,?_⟩
  obtain ⟨C,b⟩ := lim
  rintro ⟨B,c,h⟩
  let K := 2^(k+1)*c*(264*shiftedLog p 2)
  apply absorb (B := 2^(2*B)) (C := K) (A := K*(31+C*2^p))
  intro n hn
  let j := n.log2/2
  let m := 2^j
  have hi := log_lower hn
  have tall : B ≤ m := Nat.le_trans (by unfold j;omega : B ≤ j)
    (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have large : m*m ≤ n := by
    unfold m
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold j;omega : j+j ≤ n.log2))
      (Nat.log2_self_le (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)))
  have cmp : polylog (k+1) n ≤ 2^(k+1)*polylog (k+1) m := by
    have lo : j ≤ m.log2 := log_lower (Nat.le_refl m)
    unfold polylog
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    unfold j at lo
    omega
  have cost := two_scales g (Nat.pow_pos (by decide)) large b
  rw [← Nat.mul_add]
  unfold K
  rw [Nat.mul_assoc (2^(k+1)*c),Nat.mul_assoc (2^(k+1))]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _
    (Nat.le_trans (h m tall) (Nat.mul_le_mul_left _ cost)))

theorem lower_loss_iff_wide (g : Star u v) (lim : LossBound u v (polylog p)) (k : Nat) :
    Lower (loss u v) (k+1) ↔ Lower (wide (excess u v)) k :=
  (lower_loss_iff g lim k).trans (lower_iff_wide g k)

end IMark.Long.PhaseAverage
