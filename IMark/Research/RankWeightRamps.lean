import IMark.Research.RankWeightExact

/-!
# Exact stretches of maximal growth near powers of three

If L is the last true zero among multiples of five, then at 3^k L
the lower linear estimate is exact. It is followed by a stretch on
which the weight increases by one every five steps. The stretch
extends at least as far as 2 t (t+L) ≤ 3^k.

The proof compares the costs of two competing smooth products. When
the candidate uses the same seed L, the difference of the products
is divisible by the smaller of the two powers of three.
-/

namespace IMark.Long.OffsetGrid

open Rank

variable {u v L m n i j k t s : Nat}

private theorem nearby (hL : 5 ≤ L) (hm : m ≤ L) (ht : 2*t*(t+L) ≤ 3^k)
    (eq : 2^i*3^j*m + s*5 = 3^k*L + t*5) :
    3^k + 1 + 2*t ≤ 2^i*(3^j+1) + 2*s := by
  rw [Nat.mul_succ]
  let a := 3^k
  let d := 2^i*3^j
  have hi : 0 < 2^i := Nat.pow_pos (by decide)
  have ha : 0 < a := Nat.pow_pos (by decide)
  change d*m+s*5 = a*L+t*5 at eq
  change 2*t*(t+L) ≤ a at ht
  rw [Nat.mul_add] at ht
  change a+1+2*t ≤ d+2^i+2*s
  have small := Nat.mul_le_mul_left d hm
  by_cases e : d ≤ a
  · have h := Nat.mul_le_mul_left (a-d) hL
    have := Nat.mul_le_mul_right L e
    rw [Nat.sub_mul, Nat.sub_mul] at h
    omega
  have high := Nat.mul_le_mul_left (d-a) hL
  rw [Nat.sub_mul, Nat.sub_mul] at high
  by_cases cost : a+1+2*t ≤ d+2^i+2*s
  · exact cost
  have md : m = L := by
    by_cases e' : m = L
    · exact e'
    have lo := Nat.mul_le_mul_left d (show m+1 ≤ L by omega)
    have up := Nat.mul_le_mul_right L (show d ≤ a+2*t by omega)
    rw [Nat.mul_succ] at lo
    rw [Nat.add_mul] at up
    omega
  subst m
  have gap : d-a ≤ t := by omega
  have divides : 3^(min j k) ∣ d-a := by
    apply Nat.dvd_sub
    · exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (Nat.min_le_left _ _)) _
    · exact Nat.pow_dvd_pow _ (Nat.min_le_right _ _)
  have lb := Nat.le_of_dvd (by omega : 0 < d-a) divides
  have ht' := Nat.mul_le_mul_left (2*t) hL
  by_cases h : j ≤ k
  · rw [Nat.min_eq_left h] at lb
    have rhs : d ≤ 2*t*t := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [Nat.min_eq_right (by omega)] at lb
  change a ≤ d-a at lb
  omega

/-- Exact maximal-increase runs. This is conditional on the existence
of a last zero L on the progression. -/
theorem ramp (g : Star u v) (hl : 5 ≤ L) (hd : 5 ∣ L) (hz : value u v L = 0)
    (last : ∀ m, 5 ∣ m → value u v m = 0 → m ≤ L) (ht : 2*t*(t+L) ≤ 3^k) :
    2*weight u v (3^k*L + t*5)+1 = 3^k + 2*t := by
  let n := 3^k*L + t*5
  have hn : 5 ∣ n :=
    Nat.dvd_add (Nat.dvd_mul_left_of_dvd hd _) (Nat.dvd_mul_left _ _)
  have up := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) hz Factor.one
    (n := n) (k := k) (t := t) (by simp [n])
  obtain ⟨i,j,m,s,hm,eq,hc⟩ := minimum g (n := n) (Or.inl hn)
  rw [← Nat.mul_assoc] at eq
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  have dm : 5 ∣ m := by
    apply cop.dvd_of_dvd_mul_left
    exact (Nat.dvd_add_left (Nat.dvd_mul_left 5 s)).mp (by rwa [eq])
  have low := nearby hl (last _ dm hm) ht eq
  change 2*weight u v n+1 = _
  omega

end IMark.Long.OffsetGrid
