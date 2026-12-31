import IMark.Research.RayGridPropagation

/-!
# A finite multiplicative covering by slow increments

In the second starred game, let m be divisible by a high power of six.
If every quotient-grid test is quiet, either the first 2k layers
contain no losing centre, or a losing centre supports the phase
propagation on the remaining 2k layers. Both cases force long
disagreement.

Consequently any uniform bound would force slow increments at one
of finitely many multiples of every positive integer, up to a shift
of at most four block indices.
-/

namespace IMark.Long.RayGrid

open Tracks RayBalance

variable {m n k c i j a b t : Nat}

private theorem Ready.trim (h : Ready m k) (hi : i ≤ k) : Ready m i :=
  ⟨h.pos,Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) h.dvd,
    fun s t hst => h.tests _ _ (by omega)⟩

private theorem Ready.halves (h : Ready m k) (hi : i ≤ k) :
    Ready (m/2^i) (k-i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have he := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega] at he
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact he.half

private theorem Ready.thirds (h : Ready m k) (hi : i ≤ k) :
    Ready (m/3^i) (k-i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have he := ih (by omega)
    rw [show k-i = k-(i+1)+1 by omega] at he
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact he.third

theorem Ready.project (h : Ready m k) (hij : i+j+a ≤ k) :
    Ready (m/2^i/3^j) a :=
  ((h.halves (i := i) (by omega)).thirds (i := j) (by omega)).trim (by omega)

private theorem den_dvd (hi : i ≤ k) (hj : j ≤ k) :
    2^i*3^j ∣ 6^k := by
  rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hi) (Nat.pow_dvd_pow _ hj)

private theorem center_div (h : Ready m k) (hi : i ≤ k) (hj : j ≤ k) :
    5*m/2^i/3^j = 5*(m/2^i/3^j) := by
  have hd : 2^i*3^j ∣ m :=
    Nat.dvd_trans (den_dvd (by omega) (by omega)) h.dvd
  obtain ⟨z,hz⟩ := hd
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,hz,Nat.mul_left_comm 5,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))),
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))]

/-- A quiet grid of depth 4k+5 obstructs every bound with c+35 < 4^k.
The statement is finite and requires no hypothesis on an infinite tail. -/
theorem quiet_lower (h : Ready m (4*k)) (hc : PaperBound 2 3 c) : 4^k ≤ c+35 := by
  apply Nat.le_of_not_gt
  intro hk
  have rad := Grid.radius_eq (2*k)
  rw [Nat.pow_succ, Nat.pow_mul] at rad
  change Grid.radius (2*k)+2 = 4^k*2 at rad
  have hlarge : 4^k*2 ≤ m := by
    rw [← rad, Grid.radius_eq]
    exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 6)
        (by omega : 2*k+1 ≤ 4*k+7)) (Nat.le_of_dvd h.pos h.dvd))
  have hd : 6^(2*k) ∣ 5*m :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) h.dvd) _
  obtain ⟨i,j,hij,hz⟩ := Grid.cover (by decide) (by decide) Grid.good_five hc hd
    (by omega) (by omega)
  rw [center_div h (by omega : i ≤ 4*k) (by omega : j ≤ 4*k)] at hz
  obtain ⟨_,_,hp⟩ := pattern (k := k) (h.project (by omega)) hz
  have := bound23 hc hp
  omega

/-- The finite set of shifts is `-4,-3,-2,-1,3` since Slow includes
the modulus-nine condition and d is divisible by 36. -/
def WitnessAt (k t n : Nat) : Prop :=
  ∃ d, 36 ∣ d ∧ d ∣ 6^(4*k+7) ∧ d*t ≤ n+4 ∧ n ≤ d*t+3 ∧ Slow n

theorem forced (hm : 0 < m) (hd : 6^(4*k+7) ∣ m)
    (hc : PaperBound 2 3 c) (hk : c+35 < 4^k) :
    ∃ i j, i+j ≤ 4*k+5 ∧ ∃ n, m/2^i/3^j ≤ n+4 ∧ n ≤ m/2^i/3^j+3 ∧ Slow n := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt hk
  apply quiet_lower (m := m) _ hc
  exact ⟨hm,hd,fun i j hij n hl hu hs => no ⟨i,j,hij,n,hl,hu,hs⟩⟩

/-- The same bounded list of smooth multipliers works for every t. -/
theorem cover (hc : PaperBound 2 3 c) (hk : c+35 < 4^k) (ht : 0 < t) :
    ∃ n, WitnessAt k t n := by
  have hm : 0 < 6^(4*k+7)*t := Nat.mul_pos (Nat.pow_pos (by decide)) ht
  obtain ⟨i,j,hij,n,hl,hu,hs⟩ := forced hm (Nat.dvd_mul_right _ _) hc hk
  let d := 6^(4*k+7)/(2^i*3^j)
  have h36 : 36 ∣ d := by
    apply Nat.dvd_div_of_mul_dvd
    rw [show 6^(4*k+7) = 6^(4*k+5)*36 from Nat.pow_add 6 (4*k+5) 2]
    exact Nat.mul_dvd_mul (den_dvd (by omega) (by omega)) (Nat.dvd_refl _)
  have hd : 2^i*3^j ∣ 6^(4*k+7) := den_dvd (by omega) (by omega)
  have he : 6^(4*k+7) = (2^i*3^j)*d := (Nat.mul_div_cancel' hd).symm
  have hx : 6^(4*k+7)*t/2^i/3^j = d*t := by
    rw [Nat.div_div_eq_div_mul,he,Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  rw [hx] at hl hu
  exact ⟨n,d,h36,⟨2^i*3^j,by rw [Nat.mul_comm d];exact he⟩,hl,hu,hs⟩

theorem no_uniform (h : ∀ k, ∃ t, 0 < t ∧ ∀ n, ¬ WitnessAt k t n) :
    ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨t,ht,hn⟩ := h (c+35)
  obtain ⟨n,he⟩ := cover hc (k := c+35) (Nat.lt_pow_self (by decide)) ht
  exact hn n he

end IMark.Long.RayGrid
