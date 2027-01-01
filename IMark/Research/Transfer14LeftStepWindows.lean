import IMark.Research.Transfer14LeftStepFinite
import IMark.Research.Neighbours23Located

/-!
# Combining the two certified gaps at a common scale

Put H = T/24, with T the centre of the first gap. At the new scale,
the eligible sites are the residues 0 and 1 modulo 3 in two windows
about H and 3H. Six nearby multiples of D suffice to meet this union
for every step in the three ranges below. The covering calculation is
symbolic and works for any common centre divisible by three.
-/

namespace IMark.Long.Neighbours23.Reverse.Early

open OffsetGrid (weight Unbounded)
open GrowthSquare (place)
open Sparse

variable {H D x n a c R : Nat}

def Window (H x : Nat) : Prop :=
  x%3 ≠ 2 ∧ ((H ≤ x+91851 ∧ x ≤ H+39377) ∨ (3*H ≤ x+95872 ∧ x ≤ 3*H+67714))

def InRange (D : Nat) : Prop :=
  (D%3 = 0 ∧ D ≤ 163587) ∨ (D%3 = 1 ∧ D ≤ 107002) ∨ (D%3 = 2 ∧ D ≤ 81797)

/-- With b the last multiple at or before H, only b, b+D and the
four consecutive multiples from 3b through 3b+3D are needed. -/
theorem six_sites {b : Nat} (align : 3 ∣ H) (lo : b ≤ H) (hi : H < b+D)
    (size : InRange D) :
    Window H b ∨ Window H (b+D) ∨ Window H (3*b) ∨ Window H (3*b+D) ∨
      Window H (3*b+2*D) ∨ Window H (3*b+3*D) := by
  by_cases before : 3*H ≤ 3*b+95872
  · exact .inr (.inr (.inl ⟨by omega,.inr ⟨before,by omega⟩⟩))
  by_cases after : 3*b+3*D ≤ 3*H+67714
  · exact .inr (.inr (.inr (.inr (.inr ⟨by omega,.inr ⟨by omega,after⟩⟩))))
  rcases size with ⟨res,le⟩|⟨res,le⟩|⟨res,le⟩
  · by_cases left : 3*H ≤ 3*b+D+95872
    · exact .inr (.inr (.inr (.inl ⟨by omega,.inr ⟨left,by omega⟩⟩)))
    exact .inr (.inr (.inr (.inr (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩))))
  · by_cases left : 3*H ≤ 3*b+D+95872
    · exact .inr (.inr (.inr (.inl ⟨by omega,.inr ⟨left,by omega⟩⟩)))
    by_cases ok : (b+D)%3 ≠ 2
    · exact .inr (.inl ⟨ok,.inl ⟨by omega,by omega⟩⟩)
    exact .inl ⟨by omega,.inl ⟨by omega,by omega⟩⟩
  by_cases right : 3*b+2*D ≤ 3*H+67714
  · exact .inr (.inr (.inr (.inr (.inl ⟨by omega,.inr ⟨by omega,right⟩⟩))))
  exact .inl ⟨by omega,.inl ⟨by omega,by omega⟩⟩

theorem cover (align : 3 ∣ H) (hd : 0 < D) (size : InRange D) :
    ∃ n, H/D ≤ n ∧ n ≤ 3*(H/D+1) ∧ Window H (D*n) := by
  let q := H/D
  have eq := Nat.div_add_mod H D
  have rem := Nat.mod_lt H hd
  rcases six_sites (b := D*q) align (by unfold q; omega) (by unfold q; omega) size with
    a|a|a|a|a|a
  · exact ⟨q,by omega,by unfold q; omega,a⟩
  · exact ⟨q+1,by unfold q; omega,by unfold q; omega,by rwa [Nat.mul_succ]⟩
  · exact ⟨3*q,by unfold q; omega,by unfold q; omega,by rwa [Nat.mul_left_comm]⟩
  · exact ⟨3*q+1,by unfold q; omega,by unfold q; omega,
      by rwa [Nat.mul_succ,Nat.mul_left_comm]⟩
  · exact ⟨3*q+2,by unfold q; omega,by unfold q; omega,
      by rwa [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm D 2]⟩
  exact ⟨3*q+3,by unfold q; omega,by unfold q; omega,
    by rwa [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm D 3]⟩

def centre := rayCenter/24

theorem at_centre (hd : 0 < D) (size : InRange D) :
    ∃ n, centre/D ≤ n ∧ n ≤ 3*(centre/D+1) ∧ Window centre (D*n) :=
  cover (by decide +kernel) hd size

theorem Window.large (w : Window centre x) : 48363722 ≤ x := by
  have : 100000000 ≤ centre := by decide +kernel
  unfold Window at w
  omega

private theorem no_gate (hx : 3 ≤ x) (bad : ¬ LocalBound 2 3 a c)
    (lo : a+31 ≤ 24*x) (hi : 24*x ≤ a+c+28) :
    gateBit (4*x-10) ≠ true := by
  intro hit
  let m := 4*x-10
  have three : Rank.Reset 2 3 (Rank.block 2 3 0) (6*m+29) 3 := by
    rw [Rank.Observation.triple]
    simpa only [gateBit,m,Bool.and_eq_true,Nat.add_assoc,Nat.reduceAdd,and_assoc] using hit
  apply bad
  intro f g hf hg b hb
  have agree := (Rank.reset_iff (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3)).mp three
  have e := agree.extend (by unfold m; omega : a ≤ 6*m+29)
    (by unfold m; omega : 6*m+29+3 ≤ a+c) _ _
    (Rank.zero_tracks hf.1) (Rank.zero_tracks hg.1) b hb
  simpa [Rank.bit] using e

theorem Window.missed (w : Window centre x) : gateBit (4*x-10) ≠ true := by
  have big : 3 ≤ x := Nat.le_trans (by decide) w.large
  rcases w.2 with ⟨lo,hi⟩|⟨lo,hi⟩
  · have bad : ¬ LocalBound 2 3 rayStart 3149505 := by
      rw [(ray_adjacent23 _).2]
      decide
    have eq : rayStart+2204474 = 24*centre := by decide +kernel
    exact no_gate big bad (by omega) (by omega)
  have bad : ¬ LocalBound 2 3 tripleStart 3926100 := by
    rw [(triple_adjacent23 _).2]
    decide
  have eq : tripleStart+2300981 = 72*centre := by decide +kernel
  exact no_gate big bad (by omega) (by omega)

/-- Both disagreement intervals and all their tested multiples use
the same displacement. -/
theorem list (hd : ¬ 5 ∣ D) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ ∀ n, Window centre (D*n) → EarlySeen D δ n := by
  obtain ⟨δ,small,unit,test⟩ := early_alternative hd
  exact ⟨δ,small,unit,fun n w => test n (Nat.le_trans (by decide) w.large) w.1 w.missed⟩

/-- Covers every eligible divisor, however large the step. -/
theorem Window.divisor (w : Window centre (D*n)) (hd : ¬ 5 ∣ D) :
    ∃ r, n-48363720 ≤ r ∧ r ≤ earlyRange D*n ∧ 1 < D*r ∧ Z (D*r-1) ∧ ∀ N,
      (N-r) / (108 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨δ,small,_,run⟩ := list hd
  obtain ⟨r,lo,hi,pos,z⟩ := (run n w).locate small w.large
  exact ⟨r,lo,hi,pos,z,early_left_density hd pos z⟩

def stop (D : Nat) := earlyRange D * (3*(centre/D+1))

/-- In each of the three ranges, prime-to-five steps have a finite
location bound and a positive lower density on the actual progression. -/
theorem witness (hd : ¬ 5 ∣ D) (size : InRange D) :
    ∃ r, centre/D-48363720 ≤ r ∧ r ≤ stop D ∧ 1 < D*r ∧ Z (D*r-1) ∧ ∀ N,
      (N-r) / (108 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨n,lo,hi,w⟩ := at_centre (by omega : 0 < D) size
  obtain ⟨r,left,right,more⟩ := w.divisor hd
  exact ⟨r,Nat.le_trans (Nat.sub_le_sub_right lo _) left,
    Nat.le_trans right (Nat.mul_le_mul_left _ hi),more⟩

/-- A lower bound expressed entirely in D and N. -/
theorem located_density (hd : ¬ 5 ∣ D) (size : InRange D) (N : Nat) :
    (N-stop D) / (108 * (CoprimeSteps.radius D)^2 * (D*stop D-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨r,_,up,pos,_,count⟩ := witness hd size
  apply Nat.le_trans _ (count N)
  apply Nat.le_trans (Nat.div_le_div_right (Nat.sub_le_sub_left up N))
  apply Nat.div_le_div_left
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left D up) _) _)
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos
    (by unfold CoprimeSteps.radius; omega))) (Nat.pow_pos (by omega))

/-- With bounded weights this covers multiples of five too. The
witness has no translation and the density estimate uses two shifts. -/
theorem limited_witness (hd : 0 < D) (size : InRange D) (low : ∀ y, weight 2 3 y < R) :
    ∃ r, centre/D ≤ r ∧ r ≤ earlyCap R * (3*(centre/D+1)) ∧
      1 < D*r ∧ Z (D*r-1) ∧ ∀ N, (N-r) / (72 * R^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨n,lo,hi,w⟩ := at_centre hd size
  obtain ⟨i,j,le,z⟩ := early_unshifted low (Nat.le_trans (by decide) w.large) w.1 w.missed
  rw [place,Nat.mul_left_comm (2^i*3^j)] at z
  have base := Nat.le_mul_of_pos_left n (Nat.mul_pos
    (Nat.pow_pos (n := i) (by decide : 0 < 2)) (Nat.pow_pos (n := j) (by decide : 0 < 3)))
  have pos : 1 < D*(2^i*3^j*n) := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide) w.large) (Nat.mul_le_mul_left _ base)
  exact ⟨_,Nat.le_trans lo base,Nat.mul_le_mul le hi,pos,z,limited_left_density low pos z⟩

/-- The only possible exception is a step divisible by five in a
game with unbounded weights, which itself rules out uniform convergence. -/
theorem dichotomy (hd : 0 < D) (size : InRange D) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ FrequentLeft D := by
  by_cases five : 5 ∣ D
  · by_cases high : Unbounded 2 3
    · exact .inl ⟨five,high⟩
    have bounded := high
    unfold Unbounded at bounded
    obtain ⟨B,small⟩ := Classical.not_forall.mp bounded
    have low (y : Nat) : weight 2 3 y < B+1 :=
      Nat.lt_succ_of_le (Nat.le_of_not_gt (fun le => small ⟨y,le⟩))
    obtain ⟨r,_,_,pos,z,_⟩ := limited_witness hd size low
    exact .inr ((frequent_iff hd (.inr high)).mpr fun h =>
      h r (Nat.pos_of_mul_pos_left (by omega : 0 < D*r)) z)
  obtain ⟨r,_,_,pos,z,_⟩ := witness five size
  exact .inr ((frequent_iff hd (.inl five)).mpr fun h =>
    h r (Nat.pos_of_mul_pos_left (by omega : 0 < D*r)) z)

end IMark.Long.Neighbours23.Reverse.Early
