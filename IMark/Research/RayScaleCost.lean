import IMark.Research.RayChargeFive
import IMark.Research.RayWindow

/-!
# Loss in a ten-exponent interval

Keep fixed costs outside the coefficient of the number of samples.
A late centre pays five units per sample. Independently of the
convergence question, the hundred certified centres outside the
ordinary residues pay a total of five hundred units on every
sufficiently late interval.
-/

namespace IMark.Long.Cascade.ScaleCost

open Rank Mantissa Density PhaseDensity OutcomeLoss

variable {u v k M H w C : Nat}

def rateAt (u : Nat) := if u = 1 then 834 else 1680
def startAt (u k : Nat) := 3^((rateAt u-6)*k+47)
def Late (u v k : Nat) := ∃ x, startAt u k ≤ x ∧ 5 ∣ x ∧ value u v x = 0

private theorem threshold (C k : Nat) :
    6400*source (rate C^(9*k)) ≤ 3^((C+1)*18*k+47) := by
  let e := (C+1)*(9*k)
  have eq : 6400*source (rate C^(9*k)) =
      25600000000000000000000 * 3^(e+e) := by
    unfold source rate e
    rw [← Nat.pow_mul,Nat.pow_add,
      show 25600000000000000000000 = 6400*(1000000000000000000*(2*2)) by decide]
    ac_rfl
  rw [eq, show (C+1)*18*k+47 = 47+(e+e) by
    unfold e
    rw [← Nat.mul_assoc _ 9 k, Nat.mul_right_comm (C+1) 9 k,
      Nat.mul_right_comm (C+1) 18 k]
    omega, Nat.pow_add 3 47]
  exact Nat.mul_le_mul_right _ (by decide +kernel)

theorem packed_from (g : Star u v) (hit : Late u v k) (hk : 1 ≤ k)
    (hh : 1 ≤ H) (hm : H*startAt u k ≤ M) : Packed (extra u v) M k H := by
  have supply : ∃ C, rateAt u-6 = (C+1)*18 ∧ Supply (center u v) C := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨45,rfl,supply14⟩
    exact ⟨92,rfl,supply23⟩
  obtain ⟨C,ec,b⟩ := supply
  let D := rate C^(9*k)
  have pos : 1 ≤ D := Nat.pow_pos (rate_pos C)
  have enough : D ≤ source D :=
    Nat.le_trans (Nat.le_mul_of_pos_left D (by decide)) (source_big pos)
  have cap : 6400*source D ≤ startAt u k := by
    unfold startAt
    rw [ec]
    exact threshold C k
  have large := Nat.le_trans pos enough
  have input : ∃ x, 5*source D ≤ x ∧ 5 ∣ x ∧ value u v x = 0 := by
    obtain ⟨x,lo,r,z⟩ := hit
    exact ⟨x,by omega,r,z⟩
  have present : ∃ m, 5*source D ≤ m ∧ m ≤ Stars.horizon u (5*source D) ∧
      5 ∣ m ∧ value u v m = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Stars.horizon,ite_eq_left rfl]
      exact (Predecessor.window14 _).mp input
    rw [Stars.horizon,ite_eq_right (by decide : ¬2=1)]
    exact (Predecessor.window23 _).mp input
  obtain ⟨_,lo,hi,⟨n,rfl⟩,good⟩ := present
  have tall : 16*n ≤ startAt u k := by
    unfold Stars.horizon at hi
    split at hi <;> omega
  have base : source D ≤ n := by omega
  have term := collect b (show 1 ≤ 9*k by omega) (Nat.le_trans enough base) good
  exact term.pack g base hh (Nat.le_trans (Nat.mul_le_mul_left H tall) hm)

private theorem square (j : Nat) : j*j ≤ 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases low : j ≤ 1
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl <;> decide
    have large := Nat.mul_le_mul_right j (show 2 ≤ j by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

private theorem spacing (k : Nat) : 2*ChargeFive.radius (5*k) ≤ 3^(6*k+8) := by
  have term := Nat.mul_le_mul_left (3^(5*k)) (square k)
  rw [← Nat.pow_add,show 5*k+k = 6*k by omega] at term
  have pos : 0 < 3^(6*k) := Nat.pow_pos (by decide)
  unfold ChargeFive.radius ChargeFive.span Band.width Band.step
  rw [show 3^(5*k)*(5*k*(5*k*12)) = 300*(3^(5*k)*(k*k)) by
    rw [show 300=5*5*12 by decide]
    ac_rfl, Nat.pow_add 3 (6*k)]
  omega

theorem per_shell (g : Star u v) (hit : Late u v k) (hk : 1 ≤ k)
    (hm : 3^(rateAt u*k+55) ≤ M) (wide : 59048*M ≤ w) :
    5*k ≤ total (deficit u v) M w := by
  have enough : 2*ChargeFive.radius (5*k)*startAt u k ≤ M := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (spacing k))
    unfold startAt
    rw [← Nat.pow_add, show 6*k+8+((rateAt u-6)*k+47) = rateAt u*k+55 by
      unfold rateAt
      split <;> omega]
    exact hm
  have step : 3^(5*k) ≤ startAt u k := by
    unfold startAt
    apply Nat.pow_le_pow_right (by decide)
    unfold rateAt
    split <;> omega
  have shape : ChargeFive.radius (5*k) = 6*(Band.width (5*k)+20) := rfl
  apply ChargeFive.loss g hk _ wide (packed_from g hit hk (by omega) (by omega))
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul (by omega) step) enough

set_option exponentiation.threshold 1100 in
/-- This estimate is unconditional. It applies even on the sparse branch. -/
theorem five_hundred (g : Star u v) (hm : 3^1016 ≤ M) (wide : 59048*M ≤ w) :
    500 ≤ total (deficit u v) M w := by
  have far : 3^500*(6*Band.width 500+12) ≤ 3^1016 := by decide +kernel
  have spread : 140000*(2*ChargeFive.radius 500) ≤ 3^1016 := by decide +kernel
  have high : 52000000000000000 ≤ 3^1016 := by decide +kernel
  exact ChargeFive.loss g (k := 100) (by decide) (Nat.le_trans far hm) wide
    (Direction.hundred_packed g (Nat.le_trans (Nat.le_trans high hm) (Nat.le_add_right _ _))
      (Nat.le_trans (Nat.le_trans spread hm) (Nat.le_add_right _ _)))

end IMark.Long.Cascade.ScaleCost
