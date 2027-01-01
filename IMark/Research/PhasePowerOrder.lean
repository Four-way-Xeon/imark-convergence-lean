import IMark.Research.PhasePowerShell

/-!
# Exact rational power growth on wide intervals

A positive power lower bound cannot be supplied entirely by the
earliest fraction of a prefix when the matching upper bound holds.
The remaining bounded number of ternary shells can all be transported
to the same target. The constants depend on p, q and the two growth
coefficients, independently of the position.
-/

namespace IMark.Long.PhaseAverage.Power

open Rank Density PhaseDensity GrowthCloud OutcomeLoss

variable {u v p q m n N j A B : Nat} {f : Nat → Nat}

theorem above_prefix (a : Above (wide f) p q) : Above (total f 0) p q := by
  obtain ⟨c,b⟩ := a
  refine ⟨3457^p*c,fun n => ?_⟩
  let k := n/3457
  have small : wide f k ≤ total f 0 n :=
    within f (by omega) (by unfold k;omega)
  have h := Nat.pow_le_pow_left (show n+1 ≤ 3457*(k+1) by unfold k;omega) p
  rw [Nat.mul_pow] at h
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_trans (b _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ small) _))))

private theorem later_shell (g : Star u v) (hm : 200000000000000000 ≤ m)
    (high : 3^j*m ≤ N) :
    total (mismatch u v) 0 (3^j*m) ≤
      total (mismatch u v) 0 m + j*(7800000000000000*wide (excess u v) N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at high
    have lo := Nat.le_mul_of_pos_left m (Nat.pow_pos (n := j) (by decide : 0 < 3))
    have next := shell_transport g (Nat.le_trans hm lo) high
    rw [Nat.pow_succ',Nat.mul_assoc,show 3*(3^j*m)=3^j*m+2*(3^j*m) by omega,
      total_add,Nat.zero_add,Nat.succ_mul j,← Nat.add_assoc]
    exact Nat.add_le_add (ih (by omega)) next

private theorem shrink (hp : 0 < p) (hq : 0 < q)
    (low : ∀ t, (t+1)^p ≤ A*(f t+1)^q)
    (high : ∀ t, f t ^ q ≤ B*(t+1)^p)
    (gap : 2*(A*2^q*B) ≤ 3^j) (hm : 1 ≤ m) :
    2*f m ≤ f (3^j*m)+1 := by
  have big : A*2^q*B*(m+1) ≤ 3^j*m+1 := by
    have e := Nat.mul_le_mul_right m gap
    rw [Nat.mul_assoc 2] at e
    have := Nat.le_mul_of_pos_right (A*2^q*B) hm
    rw [Nat.mul_succ]
    omega
  have pos : 0 < A := by
    have start := low 0
    by_cases zero : A = 0
    · simp [zero] at start
    omega
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq)).mp
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_pow,← Nat.mul_assoc]
  have bound := Nat.mul_le_mul_left (A*2^q) (high m)
  rw [← Nat.mul_assoc (A*2^q)] at bound
  have cost := Nat.pow_le_pow_left big p
  rw [Nat.mul_pow] at cost
  exact Nat.le_trans bound (Nat.le_trans
    (Nat.mul_le_mul_right _ (base_le_pow _ hp)) (Nat.le_trans cost (low _)))

theorem above_wide (g : Star u v) (hp : 0 < p) (hq : 0 < q)
    (o : Order (total (mismatch u v) 0) p q) : Above (wide (excess u v)) p q := by
  obtain ⟨⟨B,high⟩,⟨A,low⟩⟩ := o
  let j := 2*(A*2^q*B)
  let D := 3^j
  let F := 2*(j*7800000000000000)+2
  let L := 200000000000000000
  have pos : 0 < D := Nat.pow_pos (by decide)
  refine ⟨(L*D)^p + 2^p*A*F^q,fun n => ?_⟩
  rw [Nat.add_mul]
  by_cases small : n < L*D
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.pow_le_pow_left small p)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  let m := n/D
  have hm : L ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hi : D*m ≤ n := Nat.mul_div_le _ _
  have a := shrink hp hq low high
    (Nat.le_of_lt (Nat.lt_pow_self (a := 3) (n := j) (by decide))) (by unfold L at hm; omega : 1 ≤ m)
  have b := later_shell g hm (j := j) hi
  have cap : total (mismatch u v) 0 (D*m)+1 ≤ F*(wide (excess u v) n+1) := by
    unfold F D
    rw [Nat.mul_succ (2*(j*7800000000000000)+2),Nat.add_mul,
      Nat.mul_assoc 2,Nat.mul_assoc j]
    omega
  have span : n+1 ≤ 2*(D*m+1) := by
    have lt : n < (m+1)*D := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have := Nat.le_mul_of_pos_right D (show 0 < m by unfold L at hm;omega)
    rw [Nat.succ_mul,Nat.mul_comm m] at lt
    omega
  have bound := Nat.pow_le_pow_left span p
  have use := Nat.pow_le_pow_left cap q
  rw [Nat.mul_pow] at bound use
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans bound (Nat.mul_le_mul_left _
    (Nat.le_trans (low _) (Nat.mul_le_mul_left _ use)))

/-- Sharp exponent preservation, including lower estimates on all wide shells. -/
theorem order_iff_wide (g : Star u v) (hp : 0 < p) (h : p < q) :
    Order (loss u v) p q ↔ Order (wide (excess u v)) p q := by
  have hq : 0 < q := by omega
  have up := below_loss_iff_wide g hp h
  constructor
  · intro o
    exact ⟨up.mp o.1,above_wide g hp hq ((order_loss_iff g h).mp o)⟩
  rintro ⟨b,a⟩
  have back := up.mpr b
  exact ⟨back,(above_loss_iff g h back).mpr
    ((above_prefix a).mono (fun n => mono (fun i _ _ => excess_le u v i)))⟩

theorem order_iff_excess (g : Star u v) (hp : 0 < p) (h : p < q) :
    Order (loss u v) p q ↔ Order (total (excess u v) 0) p q := by
  have hq : 0 < q := by omega
  constructor
  · intro o
    have w := (order_iff_wide g hp h).mp o
    exact ⟨(below_wide_iff hp hq).mpr w.1,above_prefix w.2⟩
  rintro ⟨b,a⟩
  have back := (below_loss_iff_wide g hp h).mpr (below_wide b)
  exact ⟨back,(above_loss_iff g h back).mpr
    (a.mono (fun n => mono (fun i _ _ => excess_le u v i)))⟩

theorem order_iff_wide_errors (g : Star u v) (hp : 0 < p) (h : p < q) :
    Order (loss u v) p q ↔ Order (wide (mismatch u v)) p q := by
  have hq : 0 < q := by omega
  rw [order_loss_iff g h]
  constructor
  · intro o
    exact ⟨below_wide o.1,(above_wide g hp hq o).mono
      (fun _ => mono (fun i _ _ => excess_le u v i))⟩
  rintro ⟨b,a⟩
  exact ⟨(below_wide_iff hp hq).mpr b,above_prefix a⟩

theorem below_loss_iff_narrow (g : Star u v) (hp : 0 < p) (h : p < q) :
    Below (loss u v) p q ↔ Below (narrow (excess u v)) p q :=
  (below_loss_iff_wide g hp h).trans ((below_wide_iff hp (by omega : 0 < q)).symm.trans
    (below_narrow_iff hp (by omega)))

end IMark.Long.PhaseAverage.Power
