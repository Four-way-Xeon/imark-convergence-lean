import IMark.Research.RankWeightExact

/-!
# The endpoint of every optimal projection after the last centre

Suppose L is the last losing heap divisible by five. For an optimal
representation n = d*m + 5*t, with d = 2^i * 3^j, the exact deviation
above the lower linear bound is

    d * (L-m) + (2^i-1) * L + t * (2*L-5).

All terms are nonnegative. The slope theorem forces every sufficiently
late minimizer to have m = L. At bounded deviation the threshold can
be made explicit, without any asymptotic estimate.
-/

namespace IMark.Long.OffsetGrid

open Rank

variable {u v L n m i j t K : Nat}

structure LastCenter (u v L : Nat) : Prop where
  size : 5 ≤ L
  dvd : 5 ∣ L
  zero : value u v L = 0
  last : ∀ m, 5 ∣ m → value u v m = 0 → m ≤ L

theorem lastCenter_iff (g : Star u v) : (∃ L, LastCenter u v L) ↔ ¬Pointwise u v := by
  constructor
  · rintro ⟨L,h⟩ yes
    obtain ⟨m,lo,d,z⟩ := (Stars.pointwise_iff_five g).mp yes (L+1)
    have := h.last m d z
    omega
  intro no
  obtain ⟨L,s,d,z,top,_⟩ := slope_of_failure g no
  exact ⟨L,s,d,z,top⟩

namespace LastCenter

def excess (u v L n : Nat) := (2*weight u v n+1)*L-n

def fee (L i t : Nat) := (2^i-1)*L+t*(2*L-5)

structure Optimal (u v n i j m t : Nat) : Prop where
  zero : value u v m = 0
  position : 2^i*(3^j*m)+t*5 = n
  cost : 2^i*(3^j+1)+2*t = 2*weight u v n+2

theorem exists_optimal (g : Star u v) (hn : 5 ∣ n) :
    ∃ i j m t, Optimal u v n i j m t := by
  obtain ⟨a,b,c,d,z,e,w⟩ := minimum g (Or.inl hn)
  exact ⟨a,b,c,d,z,e,w⟩

theorem Optimal.root (o : Optimal u v n i j m t) (hn : 5 ∣ n) : 5 ∣ m := by
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  apply cop.dvd_of_dvd_mul_left
  rw [Nat.mul_assoc]
  exact (Nat.dvd_add_left (Nat.dvd_mul_left 5 t)).mp (by rwa [o.position])

theorem fee_eq (hl : 5 ≤ L) (i t : Nat) :
    fee L i t + L + t*5 = 2^i*L+2*(t*L) := by
  have pos : 1 ≤ 2^i := Nat.pow_pos (by decide)
  have le := Nat.mul_le_mul_left t (show 5 ≤ 2*L by omega)
  rw [Nat.mul_left_comm t 2] at le
  have high := Nat.le_mul_of_pos_left L pos
  rw [fee,Nat.sub_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_left_comm t 2]
  omega

theorem decompose (h : LastCenter u v L) (hn : 5 ∣ n)
    (o : Optimal u v n i j m t) :
    excess u v L n = 2^i*3^j*(L-m)+fee L i t := by
  have le := h.last _ (o.root hn) o.zero
  have e := o.position
  rw [← Nat.mul_assoc] at e
  have bound := Nat.mul_le_mul_left (2^i*3^j) le
  have id := congrArg (· * L) o.cost
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 t,
    Nat.mul_assoc 2 (weight u v n)] at id
  have cost := fee_eq h.size i t
  rw [excess,Nat.succ_mul,Nat.mul_assoc 2,Nat.mul_sub]
  omega

/-- A smaller terminal zero gives a strictly smaller denominator in
the linear estimate for n. -/
private theorem smaller (h : LastCenter u v L) (o : Optimal u v n i j m t)
    (lt : m < L) : n ≤ (2*weight u v n+2)*(L-1) := by
  have high := h.size
  have e := o.position
  rw [← Nat.mul_assoc] at e
  have a := Nat.mul_le_mul_left (2^i*3^j) (show m ≤ L-1 by omega)
  have b := Nat.mul_le_mul_left t (show 5 ≤ 2*(L-1) by omega)
  rw [Nat.mul_left_comm t 2] at b
  rw [← o.cost,Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 t]
  omega

/-- No other zero can occur in any optimal representation on the tail. -/
theorem eventually_last (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ n, N ≤ n → 5 ∣ n → ∀ i j m t, Optimal u v n i j m t → m = L := by
  obtain ⟨N,bound⟩ := last_slope g h.size h.dvd h.zero h.last L
  refine ⟨N,?_⟩
  intro n hn hd i j m t o
  have le := h.last _ (o.root hd) o.zero
  apply Nat.le_antisymm le
  apply Nat.le_of_not_gt
  intro lt
  have hi := (bound n hn hd).2
  have lo := Nat.mul_le_mul_left (L+1) (smaller h o lt)
  rw [Nat.mul_comm (2*weight u v n+2),← Nat.mul_assoc] at lo
  have gap : (L+1)*(L-1) < L*L := by
    have sz := h.size
    have pos := Nat.mul_pos (by omega : 0 < L) (by omega : 0 < L)
    rw [Nat.mul_sub,Nat.succ_mul,Nat.mul_one]
    omega
  exact Nat.not_lt_of_ge (Nat.le_trans hi lo) (Nat.mul_lt_mul_of_pos_right gap (by omega))

/-- The entire tail on this progression is determined by L alone. -/
theorem eventually_iff (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ n, N ≤ n → 5 ∣ n → ∀ c, weight u v n ≤ c ↔
      ∃ i j t, 2^i*(3^j*L)+t*5 = n ∧ 2^i*(3^j+1)+2*t ≤ 2*c+2 := by
  obtain ⟨N,all⟩ := h.eventually_last g
  refine ⟨N,?_⟩
  intro n hn d c
  constructor
  · intro lo
    obtain ⟨i,j,m,t,o⟩ := exists_optimal g d
    have eq := all n hn d i j m t o
    exact ⟨i,j,t,by rw [← eq]; exact o.position,by rw [o.cost]; omega⟩
  rintro ⟨i,j,t,e,cost⟩
  exact (weight_iff g (Or.inl d) c).mpr ⟨i,j,L,t,h.zero,e,cost⟩

theorem fee_bounds (hl : 5 ≤ L) (le : fee L i t ≤ K) :
    2^i*L ≤ K+L ∧ t*5 ≤ K := by
  have t5 := Nat.mul_le_mul_left t (show 5 ≤ 2*L-5 by omega)
  have p : 1 ≤ 2^i := Nat.pow_pos (by decide)
  have := Nat.le_mul_of_pos_left L p
  rw [fee,Nat.sub_mul,Nat.one_mul] at le
  omega

/-- In a bounded strip the endpoint theorem has an explicit cutoff. -/
theorem last_of_bounded (h : LastCenter u v L) (hn : 5 ∣ n)
    (o : Optimal u v n i j m t) (le : excess u v L n ≤ K)
    (big : K*L+K < n) : m = L := by
  have ml := h.last m (o.root hn) o.zero
  rw [h.decompose hn o] at le
  have offset := (fee_bounds h.size (show fee L i t ≤ K by omega)).2
  apply Nat.le_antisymm ml
  apply Nat.le_of_not_gt
  intro lt
  have d := Nat.le_mul_of_pos_right (2^i*3^j) (show 0 < L-m by omega)
  have := Nat.mul_le_mul (show 2^i*3^j ≤ K by omega) ml
  have e := o.position
  rw [← Nat.mul_assoc] at e
  omega

end LastCenter
end IMark.Long.OffsetGrid
