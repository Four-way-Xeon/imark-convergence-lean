import IMark.Research.PhasePowerLocal

/-!
# Powers on prefixes and on individual multiplicative intervals

Positive powers have the same exponent on shells as on prefixes.
The elementary summation uses a fixed large ratio to halve the
integer gauge before deducting the cost of all intermediate shells.
-/

namespace IMark.Long.PhaseAverage.Power

open Rank Density PhaseDensity GrowthCloud OutcomeLoss

variable {u v p q n m N C d j : Nat} {f h : Nat → Nat}

def narrow (f : Nat → Nat) (n : Nat) := total f n (2*n)

theorem Below.mono (b : Below f p q) (le : ∀ n, h n ≤ f n) : Below h p q := by
  obtain ⟨c,a⟩ := b
  exact ⟨c,fun n => Nat.le_trans (Nat.pow_le_pow_left (le n) q) (a n)⟩

theorem Above.mono (b : Above f p q) (le : ∀ n, f n ≤ h n) : Above h p q := by
  obtain ⟨c,a⟩ := b
  exact ⟨c,fun n => Nat.le_trans (a n) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (le n)) _))⟩

theorem below_wide (b : Below (total f 0) p q) : Below (wide f) p q := by
  obtain ⟨c,a⟩ := b
  refine ⟨c*3457^p,fun n => ?_⟩
  have le : wide f n ≤ total f 0 (3457*n) := within f (by omega) (by omega)
  have h := Nat.le_trans (Nat.pow_le_pow_left le q) (a _)
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

private theorem half (hp : 0 < p) (hq : 0 < q) (size : 8^q*(m+1) ≤ n+1) :
    2*scale p q 1 m ≤ scale p q 1 n := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq)).mp
  rw [Nat.mul_pow]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (scale_up p m hq)) ?_
  rw [← Nat.mul_assoc,← Nat.mul_pow]
  have cap := Nat.pow_le_pow_left size p
  rw [Nat.mul_pow] at cap
  exact Nat.le_trans (Nat.mul_le_mul_right _ (base_le_pow (8^q) hp))
    (Nat.le_trans cap (scale_down p n hq))

private theorem cover_pieces (hq : 0 < q)
    (b : ∀ n, narrow f n ^ q ≤ C*(n+1)^p)
    {A : Nat} (ha : m ≤ A) (len : N ≤ j*m) (endpt : A+N ≤ n) :
    total f A N ≤ j*(C*scale p q 1 n) := by
  induction j generalizing A N with
  | zero =>
    rw [Nat.zero_mul] at len
    simp [show N = 0 by omega,total]
  | succ j ih =>
    have cap : narrow f A ≤ C*scale p q 1 n := by
      apply unpack hq
      exact Nat.le_trans (b A) (Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.pow_le_pow_left (by omega : A+1 ≤ n+1) _) (scale_down p n hq)))
    rw [Nat.succ_mul j,Nat.add_comm]
    by_cases small : N ≤ m
    · exact Nat.le_trans (within f (A := A) (N := 2*A) (by omega) (by omega))
        (Nat.le_trans cap (Nat.le_add_right _ _))
    rw [Nat.succ_mul] at len
    rw [show N = m+(N-m) by omega,total_add]
    exact Nat.add_le_add (Nat.le_trans
      (within f (A := A) (N := 2*A) (by omega) (by omega)) cap)
      (ih (by omega) (by omega) (by omega))

theorem below_prefix (hp : 0 < p) (hq : 0 < q)
    (b : Below (narrow f) p q) : Below (total f 0) p q := by
  obtain ⟨c,lim⟩ := b
  let D := 8^q
  let K := total f 0 (2*D)+8*D*c
  have pos : 0 < D := Nat.pow_pos (by decide)
  apply (below hq).mpr
  refine ⟨K,fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 2*D
    · exact Nat.le_trans (within f (A := 0) (N := 2*D) (by omega) (by omega))
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_mul_of_pos_right K (by unfold scale;omega)))
    let m := n/(2*D)
    have lo : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have a : m*(2*D) ≤ n := Nat.div_mul_le_self _ _
    have mD := Nat.le_mul_of_pos_right D lo
    rw [Nat.mul_left_comm m 2,Nat.mul_comm m] at a
    have shrink : 2*scale p q 1 m ≤ scale p q 1 n :=
      half hp hq (by rw [Nat.mul_succ];unfold D at *;omega)
    have endpt : n < (m+1)*(2*D) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul,Nat.mul_left_comm m 2,Nat.mul_comm m] at endpt
    have short : m < n := by have := Nat.le_mul_of_pos_left m pos;omega
    have cover : n-m ≤ 4*D*m := by rw [Nat.mul_assoc];omega
    have pay := cover_pieces hq lim (A := m) (n := n) (Nat.le_refl _) cover (by omega)
    have prior := Nat.le_trans (Nat.mul_le_mul_left 2 (ih m short))
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left K shrink :
        2*(K*scale p q 1 m) ≤ K*scale p q 1 n)
    have rest := Nat.mul_le_mul_left 2 pay
    rw [← Nat.mul_assoc 2,← Nat.mul_assoc 2,show 2*4*D = 8*D by rw [Nat.mul_assoc],
      ← Nat.mul_assoc] at rest
    have budget : 8*D*c ≤ K := Nat.le_add_left _ _
    have cost := Nat.le_trans rest (Nat.mul_le_mul_right _ budget)
    have sum := total_add f 0 m (n-m)
    rw [Nat.add_sub_of_le (Nat.le_of_lt short),Nat.zero_add] at sum
    omega

theorem below_wide_iff (hp : 0 < p) (hq : 0 < q) :
    Below (total f 0) p q ↔ Below (wide f) p q :=
  ⟨below_wide,fun b => below_prefix hp hq
    (b.mono (fun n => within f (by omega) (by omega)))⟩

theorem below_narrow_iff (hp : 0 < p) (hq : 0 < q) :
    Below (total f 0) p q ↔ Below (narrow f) p q :=
  ⟨fun b => (below_wide b).mono (fun n => within f (by omega) (by omega)), below_prefix hp hq⟩

theorem below_errors (g : Star u v) (b : Below (wide (excess u v)) p q) :
    Below (narrow (mismatch u v)) p q := by
  obtain ⟨c,a⟩ := b
  let K := 7800000000000000
  refine ⟨400000000000000000^q + K^q*c*3^p,fun n => ?_⟩
  rw [Nat.add_mul]
  by_cases tall : 200000000000000000 ≤ n
  · apply Nat.le_trans _ (Nat.le_add_left _ _)
    have step := Nat.pow_le_pow_left (shell_transport g tall (Nat.le_refl (3*n))) q
    rw [Nat.mul_pow] at step
    rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_pow]
    refine Nat.le_trans step (Nat.mul_le_mul_left _ (Nat.le_trans (a _) ?_))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  have h := upper (f := mismatch u v) (A := n) (N := 2*n) (C := 1)
    (fun t _ _ => by unfold mismatch;split <;> omega)
  exact Nat.le_trans (Nat.pow_le_pow_left (by unfold narrow;omega : narrow (mismatch u v) n ≤
    400000000000000000) q) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem below_loss_iff_wide (g : Star u v) (hp : 0 < p) (h : p < q) :
    Below (loss u v) p q ↔ Below (wide (excess u v)) p q := by
  rw [below_loss_iff g h]
  exact ⟨fun b => below_wide (b.mono
    (fun _ => mono (fun i _ _ => excess_le u v i))),
    fun b => below_prefix hp (by omega) (below_errors g b)⟩

end IMark.Long.PhaseAverage.Power
