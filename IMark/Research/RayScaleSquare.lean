import IMark.Research.RayScaleCost

/-!
# An explicit quadratic lower bound for every prefix on the pointwise branch

Write D(t) for the cumulative sliding deficit below 3^(10t). In shell i,
the number of available separated samples is at least the integer part
of (10i−55)/d, where d is 834 or 1680. Summing the resulting arithmetic
progression gives a quadratic estimate. The hundred verified samples
cover the intermediate scales, removing any asymptotic cutoff.
-/

namespace IMark.Long.Cascade.ScaleCost

open Rank Density PhaseDensity OutcomeLoss

variable {u v k i j N : Nat}

def base (i : Nat) := 3^(10*i)

def paid (u v i : Nat) := total (deficit u v) 0 (base i)

private theorem advance (u v i : Nat) :
    paid u v (i+1) = paid u v i +
      total (deficit u v) (base i) (59048*base i) := by
  have eq : base (i+1) = base i + 59048*base i := by
    unfold base
    rw [Nat.mul_succ,Nat.pow_add,show 3^10 = 59049 by decide]
    omega
  unfold paid
  rw [eq,total_add,Nat.zero_add]

private theorem available (g : Star u v) (hi : base i ≤ N) :
    paid u v i + 5*count u v 0 N ≤ 2*N+7 := by
  have bound := deficit_upper g 0 N
  rw [show N = base i + (N-base i) by omega,total_add] at bound
  rw [Nat.add_sub_of_le hi] at bound
  unfold paid
  omega

set_option exponentiation.threshold 1100 in
private theorem early (g : Star u v) (i : Nat) : 500*i ≤ paid u v i+51000 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases small : i < 102
    · omega
    have tall : 3^1016 ≤ base i :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (show 1016 ≤ 10*i by omega)
    have next := five_hundred g tall (show 59048*base i ≤ 59048*base i by omega)
    rw [advance]
    omega

/-- The bound with slope fifty has no convergence hypothesis. -/
theorem unconditional (g : Star u v) (hn : 3^j ≤ N) :
    50*j + 5*count u v 0 N ≤ 2*N+51457 := by
  have lo : base (j/10) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_div_le j 10)) hn
  have := available g lo
  have := early g (j/10)
  omega

private theorem step (g : Star u v) (pt : Pointwise u v) (i : Nat) :
    50*i ≤ rateAt u * total (deficit u v) (base i) (59048*base i) +
      (5*rateAt u+275) := by
  let s := (10*i-55)/rateAt u
  have lo : rateAt u*s ≤ 10*i-55 := Nat.mul_div_le _ _
  have hi : 10*i ≤ rateAt u*s+rateAt u+55 := by
    unfold s rateAt
    split <;> omega
  have charge : 5*s ≤ total (deficit u v) (base i) (59048*base i) := by
    by_cases z : s = 0
    · simp [z]
    have pos : 0 < rateAt u*s := Nat.mul_pos (by unfold rateAt; split <;> decide) (Nat.pos_of_ne_zero z)
    have tall : 3^(rateAt u*s+55) ≤ base i :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (show rateAt u*s+55 ≤ 10*i by omega)
    exact per_shell g ((Stars.pointwise_iff_five g).mp pt (startAt u s))
      (Nat.pos_of_ne_zero z) tall (Nat.le_refl _)
  have m := Nat.mul_le_mul_left (rateAt u) charge
  rw [Nat.mul_left_comm _ 5] at m
  omega

def credit (u : Nat) := if u=1 then 900000000 else 2000000000

/-- Cumulative deficit beyond the initial region. -/
theorem cumulative (g : Star u v) (pt : Pointwise u v) (hi : 3000 ≤ i) :
    25*(i*i)+credit u ≤ rateAt u * paid u v i + (5*rateAt u+300)*i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases start : i+1 = 3000
    · rw [start]
      have h := early g 3000
      unfold credit rateAt
      split <;> omega
    have prev := ih (by omega)
    have a := step g pt i
    rw [advance,Nat.mul_add (rateAt u),Nat.succ_mul i,Nat.mul_succ i,
      Nat.mul_succ (5*rateAt u+300)]
    omega

private theorem tangent (k t : Nat) : 2*t*k ≤ k*k+t*t := by
  rw [Nat.mul_assoc]
  rcases Nat.le_total k t with h|h
  · have a := Nat.mul_le_mul_right (t-k) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm k t] at a
    have b := Nat.mul_le_mul_left k h
    have c := Nat.mul_le_mul_left t h
    rw [Nat.mul_comm k t] at b
    omega
  have a := Nat.mul_le_mul_right (k-t) h
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm k t] at a
  have b := Nat.mul_le_mul_left k h
  have c := Nat.mul_le_mul_left t h
  rw [Nat.mul_comm k t] at b
  omega

private theorem round (m k i : Nat) (h : m*k ≤ 5*i+4) :
    m*m*(k*k) ≤ 25*(i*i)+40*i+16 := by
  have sq := Nat.mul_le_mul h h
  rw [show m*k*(m*k) = m*m*(k*k) by ac_rfl, Nat.add_mul,Nat.mul_add (5*i),
    show 5*i*(5*i) = 25*(i*i) by rw [show 25=5*5 by decide];ac_rfl] at sq
  omega

def cost (u : Nat) := if u = 1 then 58 else 82

/-- No additive error and no initial threshold on k beyond positivity. -/
theorem square_prefix (g : Star u v) (pt : Pointwise u v) (hk : 1 ≤ k)
    (hn : 3^(cost u*k) ≤ N) : k*k + 5*count u v 0 N ≤ 2*N := by
  let t := cost u*k/10
  have low : base t ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_div_le _ 10)) hn
  by_cases small : t < 3000
  · have pos : 243 ≤ N := Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ cost u*k by
        unfold cost; split <;> omega)) hn
    have h := Direction.explicit_prefix g pos hn
    have le : k ≤ 10*cost u := by
      unfold t cost at small
      unfold cost
      split <;> split at small <;> omega
    have := Nat.mul_le_mul_right k le
    rw [Nat.mul_assoc] at this
    omega
  have sum := cumulative g pt (Nat.le_of_not_gt small)
  have cap := available g low
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change 25*(t*t)+900000000 ≤ 834*paid 1 4 t + 4470*t at sum
    have eq : t = 58*k/10 := rfl
    have := round 29 k t (by omega)
    have := tangent k 13079
    omega
  change 25*(t*t)+2000000000 ≤ 1680*paid 2 3 t + 8700*t at sum
  have eq : t = 82*k/10 := rfl
  have := round 41 k t (by omega)
  have := tangent k 35834
  omega

theorem square14 (pt : Pointwise 1 4) (hk : 1 ≤ k) (hn : 3^(58*k) ≤ N) :
    k*k + 5*count 1 4 0 N ≤ 2*N :=
  square_prefix (.inl ⟨rfl,rfl⟩) pt hk hn

theorem square23 (pt : Pointwise 2 3) (hk : 1 ≤ k) (hn : 3^(82*k) ≤ N) :
    k*k + 5*count 2 3 0 N ≤ 2*N :=
  square_prefix (.inr ⟨rfl,rfl⟩) pt hk hn

/-- A single family of explicitly prescribed prefixes suffices. -/
theorem pointwise_iff_squares (g : Star u v) :
    Pointwise u v ↔ ∀ k, 1 ≤ k →
      k*k + 5*count u v 0 (3^(cost u*k)) ≤ 2*3^(cost u*k) := by
  refine ⟨fun pt _ hk => square_prefix g pt hk (Nat.le_refl _),
    fun bound => (pointwise_iff_peaks g).mpr ?_⟩
  refine ⟨cost u,by unfold cost; split <;> decide,?_⟩
  intro k
  refine ⟨k+1,3^(cost u*(k+1)),by omega,Nat.le_refl _,?_⟩
  have := bound (k+1) (by omega)
  unfold OutcomeLoss.loss
  omega

end IMark.Long.Cascade.ScaleCost
