import IMark.Research.CascadeBandWalk
import IMark.Research.Cascade

/-!
# Logarithmic loss in every sufficiently late fixed-ratio interval

The prefix result alone allows all the loss to be concentrated in a
sparse collection of shells. Here a fixed multiplicative window must
itself lose at least k units once its left endpoint is exponentially
large in k. Conversely even unbounded loss on a sequence of windows
of bounded multiplicative ratio implies pointwise convergence.
-/

namespace IMark.Long.Cascade

open Rank Density PhaseDensity Change OutcomeLoss

variable {u v M k w C : Nat}

namespace Band

private theorem triple (hk : 1 ≤ k) : 3*k ≤ 3^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k; decide
    have := ih (by omega)
    rw [Nat.pow_succ]
    omega

private theorem height (hk : 1 ≤ k) : width k+12 ≤ 3^(4*k) := by
  have sq := Nat.mul_le_mul (triple hk) (triple hk)
  have positive := Nat.mul_pos hk hk
  have size : step k+12 ≤ 3^(3*k) := by
    have t := Nat.mul_le_mul sq (show 3 ≤ 3^k by have := triple hk; omega)
    rw [← Nat.pow_add,← Nat.pow_add,show k+k+k = 3*k by omega] at t
    rw [show 3*k*(3*k)*3 = 27*(k*k) by
      rw [show 27 = 3*3*3 by decide]; ac_rfl] at t
    unfold step
    rw [← Nat.mul_assoc]
    omega
  have t := Nat.mul_le_mul_left (3^k) size
  rw [Nat.mul_add,← Nat.pow_add,show k+3*k=4*k by omega] at t
  have p := Nat.le_mul_of_pos_left 12 (Nat.pow_pos (n := k) (by decide : 0 < 3))
  unfold width
  omega

private theorem far (hk : 1 ≤ k) : 3^k*(6*width k+12) ≤ 3^(7*k) := by
  have t : 6*width k+12 ≤ 3^(6*k) := by
    have nine : 9 ≤ 3^(2*k) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ 2*k by omega)
    have e := Nat.mul_le_mul nine (height hk)
    rw [← Nat.pow_add,show 2*k+4*k = 6*k by omega] at e
    omega
  rw [show 7*k = k+6*k by omega,Nat.pow_add]
  exact Nat.mul_le_mul_left _ t

/-- The only input about the supply of extra zeros is the packing
predicate in the original shell [M,3457 M). -/
theorem loss (g : Star u v) (hk : 1 ≤ k) (hm : 3^k*(6*width k+12) ≤ M)
    (hw : 41484*M ≤ w) (pk : Packed (extra u v) M k (width k+12)) :
    k ≤ total (deficit u v) M w := by
  obtain ⟨L,cost,cov⟩ := list_of_interval g M w
  obtain ⟨f,inside,apart⟩ := pk
  have room := Nat.le_mul_of_pos_left (6*width k+12) (Nat.pow_pos (n := k) (by decide : 0 < 3))
  apply Nat.le_trans _ cost
  by_cases enough : k ≤ L.length
  · exact enough
  apply charge (P := fun i x => f i ≤ x ∧ x < f i+(width k+12))
  · intro i hi
    obtain ⟨lo,up,bad,z⟩ := inside i hi
    apply Classical.byContradiction
    intro no
    exact enough (Band.amplify g cov hk lo hm (by omega) bad z
      (fun y l h mem => no ⟨y,mem,l,h⟩))
  intro i j ij hj x a b
  have := apart i j ij hj
  omega

theorem of_packing (g : Star u v)
    (pack : ∀ k H N : Nat, 1 ≤ k → 1 ≤ H → H*3^(C*k) ≤ N → Packed (extra u v) N k H)
    (hc : 3 ≤ C) (hk : 1 ≤ k) (hm : 3^((C+4)*k) ≤ M) (hw : 41484*M ≤ w) :
    k ≤ total (deficit u v) M w := by
  have high := Nat.mul_le_mul_right (3^(C*k)) (height hk)
  rw [← Nat.pow_add,show 4*k+C*k = (C+4)*k by rw [Nat.add_mul]; omega] at high
  have base := Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.mul_le_mul_right k (show 7 ≤ C+4 by omega))
  exact loss g hk (Nat.le_trans (far hk) (Nat.le_trans base hm)) hw
    (pack _ _ _ hk (by omega) (Nat.le_trans high hm))

end Band

def windowCost (u : Nat) := shellCost u + 4

/-- Every window above the given relative width works, with no
alignment restriction on its start or end. -/
theorem window_lower (g : Star u v) (p : Pointwise u v) (hk : 1 ≤ k)
    (hm : 3^(windowCost u*k) ≤ M) (hw : 41484*M ≤ w) :
    k + 5*count u v M w ≤ 2*w+7 := by
  have c : 3 ≤ shellCost u := by unfold shellCost; split <;> omega
  have lo := Band.of_packing g (packed g p) c hk hm hw
  have := deficit_upper g M w
  omega

theorem window14 (p : Pointwise 1 4) (hk : 1 ≤ k)
    (hm : 3^(879*k) ≤ M) (hw : 41484*M ≤ w) :
    k + 5*count 1 4 M w ≤ 2*w+7 :=
  window_lower (.inl ⟨rfl,rfl⟩) p hk hm hw

theorem window23 (p : Pointwise 2 3) (hk : 1 ≤ k)
    (hm : 3^(1725*k) ≤ M) (hw : 41484*M ≤ w) :
    k + 5*count 2 3 M w ≤ 2*w+7 :=
  window_lower (.inr ⟨rfl,rfl⟩) p hk hm hw

/-- Failure implies a common upper bound on the shortfall, valid for
all late windows of any prescribed bounded multiplicative ratio. -/
theorem window_upper (g : Star u v) (no : ¬ Pointwise u v) :
    ∃ B C, ∀ d M w : Nat, B ≤ M → M+w ≤ 3^d*M →
      2*w ≤ 5*count u v M w + d*C + 7 := by
  obtain ⟨B,C,near⟩ := near_of_failure g no
  refine ⟨B,C,?_⟩
  intro d M w mb hw
  have all (p : Nat) : 2*(3^p*M-M) ≤ 5*count u v M (3^p*M-M) + p*C := by
    induction p with
    | zero => simp
    | succ p ih =>
      have big := Nat.le_mul_of_pos_left M (Nat.pow_pos (n := p) (by decide : 0 < 3))
      have late := near (3^p*M) (by omega)
      rw [Nat.pow_succ',Nat.mul_assoc,show 3*(3^p*M)-M=3^p*M-M+2*(3^p*M) by omega,
        Nat.succ_mul p C]
      unfold count at *
      rw [total_add,show M+(3^p*M-M)=3^p*M by omega]
      omega
  have lower := all d
  have tail := count_le g (M+w) (3^d*M-M-w)
  unfold count at lower tail ⊢
  rw [show 3^d*M-M=w+(3^d*M-M-w) by omega,total_add] at lower
  omega

def WindowPeaks (u v : Nat) : Prop :=
  ∃ d : Nat, ∀ B C : Nat, ∃ M w : Nat, B ≤ M ∧ M+w ≤ 3^d*M ∧
    5*count u v M w + C < 2*w

theorem pointwise_iff_window (g : Star u v) :
    Pointwise u v ↔ ∀ k M : Nat, 1 ≤ k → 3^(windowCost u*k) ≤ M →
      k + 5*count u v M (41484*M) ≤ 2*(41484*M)+7 := by
  refine ⟨fun p _ _ hk hm => window_lower g p hk hm (Nat.le_refl _),?_⟩
  intro bound
  apply Classical.byContradiction
  intro no
  obtain ⟨B,C,small⟩ := window_upper g no
  let k := 10*C+15
  let M := B+3^(windowCost u*k)
  have low := bound k M (by unfold k; omega) (by unfold M; omega)
  have high := small 10 M (41484*M) (Nat.le_add_right _ _) (by rw [show 3^10 = 59049 by decide]; omega)
  unfold k at low
  omega

theorem pointwise_iff_window_peaks (g : Star u v) : Pointwise u v ↔ WindowPeaks u v := by
  constructor
  · intro p
    refine ⟨10,?_⟩
    intro B C
    let M := B+3^(windowCost u*(C+8))
    have low := (pointwise_iff_window g).mp p (C+8) M (by omega) (by unfold M; omega)
    exact ⟨M,41484*M,Nat.le_add_right _ _,by rw [show 3^10 = 59049 by decide]; omega,by omega⟩
  rintro ⟨d,peaks⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨B,C,small⟩ := window_upper g no
  obtain ⟨M,w,mb,hw,hi⟩ := peaks B (d*C+7)
  have := small d M w mb hw
  omega

end IMark.Long.Cascade
