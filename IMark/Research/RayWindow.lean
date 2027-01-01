import IMark.Research.RayPacking
import IMark.Research.RayCheckpoints

/-!
# Explicit unconditional loss in both games

The largest guaranteed separation test grows by five every ten
ternary exponents, up to the full set of one hundred samples.
Adding these losses on disjoint intervals yields an explicit
lower bound for every prefix, without a convergence assumption.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density Cascade PhaseDensity

variable {u v M w k j N : Nat}

private theorem space (hk : k ≤ 100) : Band.width k+12 ≤ 3^k*120012 := by
  have h : Band.step k ≤ 120000 := Nat.mul_le_mul hk (Nat.mul_le_mul_right 12 hk)
  have cap := Nat.mul_le_mul_left (3^k) h
  have extra := Nat.le_mul_of_pos_left 12 (Nat.pow_pos (n := k) (by decide : 0 < 3))
  unfold Band.width
  omega

private theorem room (hk : k ≤ 100) : 3^k*(6*Band.width k+12) ≤ 3^(2*k+13) := by
  have t := space hk
  rw [show 2*k+13 = k+(k+13) by omega,Nat.pow_add,Nat.pow_add]
  apply Nat.mul_le_mul_left
  rw [show 3^13 = 1594323 by decide]
  omega

private theorem spacing (hk : k ≤ 100) (hm : 3^36 ≤ M) (high : 3^(2*k+13) ≤ M) :
    140000*(Band.width k+12) ≤ M := by
  have low : 3^(k+22) ≤ M := by
    rcases Nat.le_total (k+22) 36 with le|le
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) le) hm
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) high
  apply Nat.le_trans _ low
  have b := Nat.mul_le_mul_left 140000 (space hk)
  rw [Nat.mul_left_comm] at b
  rw [Nat.pow_add]
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (by decide))

private theorem trim {P : Nat → Prop} {H : Nat} (p : Packed P M 100 H)
    (hk : k ≤ 100) : Packed P M k H := by
  obtain ⟨f,ok,apart⟩ := p
  exact ⟨f,fun i hi => ok _ (by omega),fun i j ij hj => apart i j ij (by omega)⟩

theorem window_deficit (g : Star u v) (pos : 1 ≤ k) (hk : k ≤ 100)
    (hm : 3^36 ≤ M) (high : 3^(2*k+13) ≤ M) (hw : 41484*M ≤ w) :
    k ≤ total (deficit u v) M w :=
  Band.loss g pos (Nat.le_trans (room hk) high) hw
    (trim (hundred_packed g (Nat.le_trans (by decide) hm) (spacing hk hm high)) hk)

/-- For k = 11 the height requirement is already met at 3^36.
For k = 100 it suffices to start at 3^213. -/
theorem window (g : Star u v) (pos : 1 ≤ k) (hk : k ≤ 100)
    (hm : 3^36 ≤ M) (high : 3^(2*k+13) ≤ M) (hw : 41484*M ≤ w) :
    k + 5*count u v M w ≤ 2*w+7 := by
  have low := window_deficit g pos hk hm high hw
  have := deficit_upper g M w
  omega

theorem hundred_window (g : Star u v) (hm : 3^213 ≤ M) (hw : 41484*M ≤ w) :
    100 + 5*count u v M w ≤ 2*w+7 :=
  window g (by decide) (Nat.le_refl _) (Nat.le_trans (by decide) hm) hm hw

private def base (i : Nat) := 3^(36+10*i)

private def gain (i : Nat) := min 100 (11+5*i)

private def budget : Nat → Nat
  | 0 => 0
  | i+1 => budget i + gain i

private theorem loss_at (g : Star u v) (j : Nat) :
    1300 + budget j ≤ total (deficit u v) 0 (base j) := by
  induction j with
  | zero =>
    have big : 5000 ≤ base 0 := by decide
    have decomp := total_add (deficit u v) 0 5000 (base 0-5000)
    rw [Nat.add_sub_of_le big] at decomp
    have := (checkpoints g).2.2
    rw [budget]
    omega
  | succ j ih =>
    have low : 3^36 ≤ base j := Nat.pow_le_pow_right (by decide) (by omega)
    have high : 3^(2*gain j+13) ≤ base j :=
      Nat.pow_le_pow_right (by decide) (by unfold gain; omega)
    have next := window_deficit g (k := gain j) (by unfold gain; omega)
      (by unfold gain; omega) low high (show 41484*base j ≤ 59048*base j by omega)
    have eq : base (j+1) = base j + 59048*base j := by
      unfold base
      rw [show 36+10*(j+1) = 36+10*j+10 by omega,Nat.pow_add,show 3^10=59049 by decide]
      omega
    rw [budget,← Nat.add_assoc,eq,total_add,Nat.zero_add]
    exact Nat.add_le_add ih next

private theorem paid (j : Nat) : 100*j ≤ budget j + 837 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    by_cases hi : 18 ≤ j
    · rw [budget,show gain j = 100 by unfold gain; omega]
      omega
    have small : ∀ i : Fin 19, 100*i.val ≤ budget i.val+837 := by decide +kernel
    exact small ⟨j+1,by omega⟩

private theorem extend {a : Nat} (ha : a ≤ N) :
    total (deficit u v) 0 a ≤ total (deficit u v) 0 N := by
  have e := total_add (deficit u v) 0 a (N-a)
  rw [Nat.add_sub_of_le ha] at e
  omega

/-- No unknown threshold or additive error. For every N at least
243 one can take j to be the integer part of log base three of N. -/
theorem explicit_prefix (g : Star u v) (large : 243 ≤ N) (hn : 3^j ≤ N) :
    10*j + 5*count u v 0 N ≤ 2*N := by
  have bound := deficit_upper g 0 N
  have ⟨first,second,third⟩ := checkpoints g
  by_cases e : j ≤ 6
  · have := Nat.le_trans first (extend large)
    omega
  by_cases e' : j = 7
  · subst j
    have := Nat.le_trans second (extend (Nat.le_trans (by decide) hn))
    omega
  by_cases initial : j < 36
  · have big := Nat.pow_le_pow_right (by decide : 0 < 3) (show 8 ≤ j by omega)
    have := Nat.le_trans third (extend (Nat.le_trans (by decide) (Nat.le_trans big hn)))
    omega
  let i := (j-36)/10
  have hi : base i ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold i; omega)) hn
  have h := Nat.le_trans (loss_at g i) (extend hi)
  have t := paid i
  have : j ≤ 45 + 10*i := by unfold i; omega
  omega

theorem hundred_prefix (g : Star u v) (hj : 1 ≤ j) (hn : 3^(10*j) ≤ N) :
    100*j + 5*count u v 0 N ≤ 2*N := by
  have large : 243 ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ 10*j by omega)) hn
  have := explicit_prefix g large hn
  omega

end IMark.Long.OutcomeLoss.Direction
