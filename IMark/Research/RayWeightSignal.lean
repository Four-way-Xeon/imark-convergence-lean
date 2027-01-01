import IMark.Research.RayWeightLevels
import IMark.Research.RankWeightRamps
import IMark.Research.RayWeightNet
import IMark.Research.RayWeightResidue

/-!
# Residue signals of the projection weight

For a suitable fixed c, the relation 2(W(5n)+1)+c = 2n modulo
2m holds on arbitrarily long intervals, but fails inside every
sufficiently late window of any prescribed positive relative width.
-/

namespace IMark.Long.OffsetGrid.WeightMod

open Rank LastCenter WeightResidue

variable {u v L l m i j r c n t B x : Nat}

def Matches (u v m c n : Nat) :=
  (2*weight u v (5*n)+2+c)%(2*m) = (2*n)%(2*m)

private theorem formula (hl : 0 < l) (hm : 1 < m)
    (e : 2^i*(3^j*l)+t=n) (cost : 2*weight u v (5*n)+2=2^i*(3^j+1)+2*t) :
    Matches u v m c n ↔ c%(2*m) = (2^i*code l j)%(2*m) := by
  have eq : 2*n = (2*weight u v (5*n)+2)+2^i*code l j := by
    rw [cost,← e,Nat.mul_add 2,Nat.mul_left_comm 2 (2^i),Nat.mul_left_comm 2 (3^j),
      code_eq hl,Nat.mul_add (2^i),Nat.add_right_comm]
  rw [Matches,eq,cancel (by omega : 0 < 2*m)]

private theorem at_scale (h : LastCenter u v L) (g : Star u v)
    (e : 2^i*(3^j*L)=5*n) (cap : 2^i ≤ B)
    (big : (B*L)*(B*L+L)+B*L < 5*n) :
    2*weight u v (5*n)+2=2^i*(3^j+1)+2*0 := by
  have small : fee L i 0 ≤ B*L := by
    simp only [fee,Nat.zero_mul,Nat.add_zero]
    exact Nat.mul_le_mul_right L (by omega)
  have f := h.exact g (show 2^i*(3^j*L)+0*5=5*n by omega) small big
  have low := tail_lower h.size h.last (show 5 ∣ 5*n by omega)
  have price := fee_eq h.size i 0
  simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_zero] at price
  unfold excess at f
  apply Nat.eq_of_mul_eq_mul_right (by have := h.size; omega : 0 < L)
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [Nat.mul_succ (2^i),Nat.add_mul _ (2^i),
    Nat.mul_assoc (2^i) (3^j),show 2*weight u v (5*n)+2=2*weight u v (5*n)+1+1 by omega,
    Nat.succ_mul (2*weight u v (5*n)+1)]
  omega

private theorem inner {x T y : Nat} (pos : 0 < T)
    (lo : y ≤ T*x+T/10)
    (near : 10*(x+1)*(T*x+T/10+1) ≤ (10*(x+1)+1)*y) :
    T*x ≤ y ∧ 5*(y-T*x) < T := by
  refine ⟨?_,by omega⟩
  apply Nat.le_of_not_gt
  intro bad
  have narrow := Nat.le_trans near (Nat.mul_le_mul_left _ (Nat.le_of_lt bad))
  rw [Nat.succ_mul (10*(x+1)),Nat.add_assoc (T*x),Nat.mul_add (10*(x+1)) (T*x),
    Nat.mul_right_comm 10 (x+1),Nat.mul_right_comm 10 (x+1)] at narrow
  have tall := Nat.mul_le_mul_right (x+1) (show T ≤ 10*(T/10+1) by omega)
  rw [Nat.mul_succ T x] at tall
  omega

/-- In the second exponent class a mismatch occurs even in the
first fifth of every sufficiently late aligned block. -/
theorem populated (h : LastCenter u v L) (g : Star u v) (hl : L = 5*l) (hm : 1 < m)
    (q : Classes l m i j r) (hx : 0 < x) :
    ∃ A, ∀ T, A ≤ T → ∃ t, 5*t < T ∧ ¬ Matches u v m (code l j) (T*x+t) := by
  have pos : 0 < l := by have := h.size; omega
  let z := 2^i*(3^j*l)
  have zpos : 0 < z := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
  obtain ⟨D,N,net⟩ := WeightNet.dense (10*(x+1)) r z (by omega) q.pos zpos
  let B := 2^i*D
  let A := (B*L)*(B*L+L)+B*L
  refine ⟨N+A+1,?_⟩
  intro T big
  have high := Nat.le_mul_of_pos_right T hx
  obtain ⟨a,b,limited,low,near⟩ := net (T*x+T/10) (by omega)
  let y := 2^(r*a)*3^(r*b)*z
  have eq : 2^(i+r*a)*(3^(j+r*b)*l)=y := by
    unfold y z
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  obtain ⟨inside,short⟩ := inner (by omega : 0 < T) low near
  change T*x ≤ y at inside
  have e : 2^(i+r*a)*(3^(j+r*b)*L)=5*y := by
    rw [hl,Nat.mul_left_comm (3^(j+r*b)) 5,Nat.mul_left_comm (2^(i+r*a)) 5,eq]
  have cap : 2^(i+r*a) ≤ B := by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ limited
  have size : A < 5*y := by omega
  have cost := at_scale h g e cap size
  refine ⟨y-T*x,short,?_⟩
  rw [Nat.add_sub_of_le inside,formula pos hm (show 2^(i+r*a)*(3^(j+r*b)*l)+0=y by omega) cost]
  exact fun matchEq => q.apart a b matchEq.symm

/-- On the first exponent class the exact ramps give a long interval
of agreement. The interval can be placed arbitrarily far out. -/
theorem gaps (h : LastCenter u v L) (g : Star u v) (hl : L = 5*l) (hm : 1 < m)
    (q : Classes l m i j r) (t A : Nat) :
    ∃ x, A ≤ x ∧ ∀ a, a ≤ t → Matches u v m (code l j) (x+a) := by
  let b := 2*t*(t+L)+A
  let s := j+r*b
  have enough := Nat.le_mul_of_pos_left b q.pos
  have large : 2*t*(t+L)+A ≤ 3^s :=
    Nat.le_trans (show 2*t*(t+L)+A ≤ s by unfold s b at *; omega)
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have pos : 0 < l := by have := h.size; omega
  have high := Nat.le_mul_of_pos_right (3^s) pos
  refine ⟨3^s*l,by omega,?_⟩
  intro a ha
  have low : 2*a*(a+L) ≤ 3^s := Nat.le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) (Nat.add_le_add_right ha L)) (by omega)
  have run := ramp g h.size h.dvd h.zero h.last low
  rw [hl,Nat.mul_left_comm (3^s) 5,show 5*(3^s*l)+a*5=5*(3^s*l+a) by omega] at run
  rw [formula pos hm (show 2^0*(3^s*l)+a=3^s*l+a by simp) (by rw [Nat.pow_zero,Nat.one_mul]; omega),
    Nat.pow_zero,Nat.one_mul]
  exact (q.fixed b).symm

end IMark.Long.OffsetGrid.WeightMod
