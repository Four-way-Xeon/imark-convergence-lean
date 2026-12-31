import IMark.Research.TernaryDefs
import IMark.Research.RankWeightExact

/-!
# How gaps in dyadic projections constrain the half-scale input

A point with projection weight less than r is at most r steps beyond
a scaled true zero. For the first starred game, seventeen dyadic
projections suffice to control every weight in a radius 36003 window.
The statement below is parametric in the radius and game.
-/

namespace IMark.Long.Mantissa

open Rank OffsetGrid IMark.Ternary

variable {u v a b i j t n m r K N : Nat}

def center (u v n : Nat) := value u v (5*n) = 0

/-- All half-scale weights in a neighborhood, measured in steps of five. -/
def ClearHalf (u v r n : Nat) : Prop :=
  r < n/2 ∧ ∀ m, n/2 ≤ m+r → m ≤ n/2+r → r ≤ weight u v (5*m)

def UniformGap (P : Nat → Prop) (a b K N : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ K → ∀ k, N ≤ k → ∀ m, a*3^k ≤ 2^i*m →
    2^i*m ≤ b*3^k → ¬ P m

theorem simultaneous {P : Nat → Prop}
    (gaps : ∀ i, 1 ≤ i → i ≤ K → Gap P (2^i) a b) :
    ∃ N, UniformGap P a b K N := by
  induction K with
  | zero => exact ⟨0,fun i lo hi => by omega⟩
  | succ K ih =>
    obtain ⟨N,hN⟩ := ih (fun i lo hi => gaps i lo (by omega))
    obtain ⟨M,hM⟩ := gaps (K+1) (by omega) (by omega)
    refine ⟨max M N,?_⟩
    intro i lo hi k hk m hl hr p
    by_cases h : i ≤ K
    · exact hN i lo h k (by omega) m hl hr p
    · rw [show i = K+1 by omega] at hl hr
      exact hM k (by omega) m hl hr p

/-- A small weight supplies a centre at a shallow dyadic divisor. -/
theorem shallow (g : Star u v) (hr : 2*r ≤ 2^K) (h : weight u v (5*m) < r) :
    ∃ i j y s : Nat, i < K ∧ j ≤ 2*r ∧ s ≤ r ∧
      m = 2^i*(3^j*y)+s ∧ center u v y := by
  obtain ⟨i,j,z,s,hz,he,hc⟩ := minimum g (n := 5*m) (Or.inl (Nat.dvd_mul_right 5 m))
  have h₂ := Nat.pow_pos (n := i) (by decide : 0 < 2)
  have h₃ := Nat.pow_pos (n := j) (by decide : 0 < 3)
  have hi : i < K := by
    apply Classical.byContradiction
    intro hh
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show K ≤ i by omega)
    rw [Nat.mul_add, Nat.mul_one] at hc
    have := Nat.mul_pos h₂ h₃
    omega
  have hj : j ≤ 2*r := by
    have le := Nat.le_mul_of_pos_left (3^j+1) h₂
    have := Nat.lt_pow_self (a := 3) (n := j) (by decide)
    omega
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  rw [← Nat.mul_assoc] at he
  have hd : 5 ∣ z := cop.dvd_of_dvd_mul_left
    ((Nat.dvd_add_left (Nat.dvd_mul_left 5 s)).mp (by rw [he]; exact Nat.dvd_mul_right 5 m))
  obtain ⟨y,rfl⟩ := hd
  have eq : m = 2^i*(3^j*y)+s := by
    have hm : 2^i*3^j*(5*y) = 5*(2^i*(3^j*y)) := by ac_rfl
    rw [hm] at he
    omega
  exact ⟨i,j,y,s,hi,hj,by omega,eq,hz⟩

/-- Use the same lower bound on the ternary exponent for all points
and all half-scale positions. -/
theorem clear_of_gaps (g : Star u v) (hr : 2*r ≤ 2^K)
    (hg : UniformGap (center u v) a b K N)
    (ht : N+2*r ≤ t) (hl : a*3^t+(5*r+4) ≤ n)
    (hh : n+(5*r+4) ≤ b*3^t) : ClearHalf u v r n := by
  refine ⟨by omega,?_⟩
  intro m hm hm'
  apply Classical.byContradiction
  intro h
  obtain ⟨i,j,y,s,hi,hj,hs,he,hz⟩ := shallow g hr (show weight u v (5*m) < r by omega)
  have p : 0 < 3^j := Nat.pow_pos (by decide)
  have hpow : 3^(t-j)*3^j = 3^t := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hx : 2^(i+1)*y*3^j = 2*(2^i*(3^j*y)) := by rw [Nat.pow_succ]; ac_rfl
  apply hg (i+1) (by omega) (by omega) (t-j) (by omega) y _ _ hz
  · apply Nat.le_of_mul_le_mul_right _ p
    rw [hx, Nat.mul_assoc a, hpow]
    omega
  · apply Nat.le_of_mul_le_mul_right _ p
    rw [hx, Nat.mul_assoc b, hpow]
    omega

end IMark.Long.Mantissa
