import IMark.Research.Neighbours23Located
import IMark.Research.SparseAlignedRays

/-!
# Large steps detected by the second certified ray

Every divisor prime to five of every integer in the displayed interval
has a losing left neighbour. An explicitly checked bit of the ray also
gives a single seed shared by all divisors of 5·2^63·3^93.
-/

namespace IMark.Long.Neighbours23.Reverse

open Sparse

variable {D n i j : Nat}

def first := 150939853336101451678655953666649044240694712781499595604591403
def last := 150939853336101451678655953666649044240694712781499595604645931

theorem size : last-first+1 = 54529 := by decide +kernel

theorem window_bounds : tripleStart+31 ≤ 72*first ∧ 72*last ≤ tripleStart+3926100+28 := by
  decide +kernel

/-- All test indices for all divisors use the same displacement for D. -/
theorem divisor_list (hd : ¬ 5 ∣ D) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧
      ∀ n, first ≤ D*n → D*n ≤ last → Seen D δ n := by
  obtain ⟨δ,lim,unit,find⟩ := window_list hd
  have bad : ¬ LocalBound 2 3 tripleStart 3926100 := by
    rw [(triple_adjacent23 _).2]
    decide
  refine ⟨δ,lim,unit,?_⟩
  intro n lo hi
  obtain ⟨a,b⟩ := window_bounds
  exact find tripleStart 3926100 bad n
    (Nat.le_trans (by decide +kernel : 2 ≤ first) lo)
    (Nat.le_trans a (Nat.mul_le_mul_left _ lo))
    (Nat.le_trans (Nat.mul_le_mul_left _ hi) b)

theorem large_step (hd : ¬ 5 ∣ D) (lo : first ≤ D*n) (hi : D*n ≤ last) :
    ∃ r, n-48363720 ≤ r ∧ r ≤ rangeLimit D*n ∧ 1 < D*r ∧ Z (D*r-1) := by
  obtain ⟨δ,lim,_,find⟩ := divisor_list hd
  obtain ⟨i,j,bound,hit⟩ := find n lo hi
  have big : 48363722 ≤ D*n := Nat.le_trans (by decide +kernel : 48363722 ≤ first) lo
  have base := Nat.le_mul_of_pos_left n (Nat.mul_pos
    (Nat.pow_pos (n := i) (by decide : 0 < 2)) (Nat.pow_pos (n := j) (by decide : 0 < 3)))
  have top := Nat.mul_le_mul_right n bound
  have before : 1 < D*(2^i*3^j*n) :=
    Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ base)
  rcases hit with z|⟨pos,z⟩
  · exact ⟨_,by omega,top,before,z⟩
  refine ⟨2^i*3^j*n-δ,by omega,by omega,?_,z⟩
  by_cases unit : D = 1
  · simp only [unit,Nat.one_mul] at big ⊢
    omega
  exact Nat.lt_of_lt_of_le (by omega : 1 < D) (Nat.le_mul_of_pos_right _ (by omega))

theorem divisor_density (hd : ¬ 5 ∣ D) (lo : first ≤ D*n) (hi : D*n ≤ last) :
    ∃ r, n-48363720 ≤ r ∧ r ≤ rangeLimit D*n ∧ 1 < D*r ∧ Z (D*r-1) ∧ ∀ N,
      (N-r) / (15552 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  obtain ⟨r,low,up,pos,z⟩ := large_step hd lo hi
  exact ⟨r,low,up,pos,z,left_coprime_density hd pos z⟩

set_option Elab.async false in
set_option maxHeartbeats 50000000 in
theorem triple_left : Z (3*rayCenter-1) := by
  rw [show 3*rayCenter-1 = tripleStart+2300980 by decide +kernel]
  exact (sampleTrace% 515 2300980) triple23

/-- The index is explicit even for a step much larger than the
certified delay. -/
theorem ray_seed (dv : D ∣ 3*rayCenter) :
    1 < D*(3*rayCenter/D) ∧ Z (D*(3*rayCenter/D)-1) := by
  rw [Nat.mul_div_cancel' dv]
  exact ⟨by decide +kernel,triple_left⟩

theorem smooth_density (hi : i ≤ 63) (hj : j ≤ 93) (N : Nat) :
    (N-3*rayCenter/(2^i*3^j)) /
      (15552 * (CoprimeSteps.radius (2^i*3^j))^2 * (3*rayCenter-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) (2^i*3^j) N := by
  have dv : 2^i*3^j ∣ 3*rayCenter := by
    rw [show 3*rayCenter = 5*(2^63*3^93) by decide +kernel]
    exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul
      (Nat.pow_dvd_pow 2 hi) (Nat.pow_dvd_pow 3 hj)) _
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  have nd : ¬ 5 ∣ 2^i*3^j := fun h => by have := cop.eq_one_of_dvd h; omega
  have w := left_coprime_density nd (ray_seed dv).1 (ray_seed dv).2 N
  rwa [Nat.mul_div_cancel' dv] at w

end IMark.Long.Neighbours23.Reverse
