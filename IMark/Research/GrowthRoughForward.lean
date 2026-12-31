import IMark.Research.GrowthRoughCount
import IMark.Research.GrowthRoughBridge
import IMark.Research.GrowthRoughBook14
import IMark.Research.GrowthRoughBook23

/-!
# A high-value witness for every deficient five-heap window

All sufficiently late origins are covered, without any divisibility
hypothesis. A fixed observation can witness at most 22032 starting
positions per scale, with just 25 scales to consider.
-/

namespace IMark.Long.GrowthRough

open Density PhaseDensity GrowthSquare
open Rank (Star)

variable {u v n m d x q : Nat}

private theorem impossible (M : Model u v) : False := by
  have g := M.game
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible M.models
  · exact Game23.impossible M.models

theorem full (g : Star u v) (hx : 2160 ≤ x) (c : Clean u v x) (hq : q < 36) :
    window u v (36*x+q-18) = 2 := by
  apply Nat.le_antisymm (window_info g _).1
  exact Nat.le_of_not_lt fun h => impossible ⟨x,hx,g,c,q,hq,h⟩

def scale (d : Nat) := 2^(d/5+1)*3^(d%5+1)

def position (d n : Nat) := 6*(scale d*((n+18)/36)/216)

def nearby (d n m : Nat) := position d n ≤ m+49 ∧ m ≤ position d n+49

private theorem scales (hd : d < 25) : 6 ≤ scale d ∧ scale d ≤ 7776 := by
  exact ⟨Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ d/5+1))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ d%5+1)),
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d/5+1 ≤ 5))
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : d%5+1 ≤ 5))⟩

theorem loss_witness (g : Star u v) (hn : 77760 ≤ n) (loss : 0 < deficit u v n) :
    ∃ d m, d < 25 ∧ nearby d n m ∧ rough u v m = 1 := by
  let x := (n+18)/36
  have bad : ¬ Clean u v x := by
    intro c
    have h := full g (x := x) (by unfold x; omega) c (q := (n+18)%36) (by omega)
    rw [show 36*x+(n+18)%36-18 = n by unfold x; omega] at h
    unfold deficit at loss
    omega
  obtain ⟨r,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨i,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨active,h⟩ := Classical.not_imp.mp bad
  unfold Active Axis at active
  let d := 5*(r/6-1)+(r%6-1)
  have eq : scale d = 2^(r/6)*3^(r%6) := by
    unfold scale
    rw [show d/5+1 = r/6 by unfold d; omega,show d%5+1 = r%6 by unfold d; omega]
  refine ⟨d,heap x r i,by unfold d; omega,?_,?_⟩
  · unfold nearby position heap base place x
    rw [eq]
    omega
  have cap : rough u v (heap x r i) ≤ 1 := by unfold rough; split <;> decide
  omega

private theorem bounds (hd : d < 25) (hn : 77760 ≤ n) (h : nearby d n m) :
    n/432 ≤ m ∧ m < 7*n := by
  have lo := Nat.mul_le_mul_right ((n+18)/36) (scales hd).1
  have hi := Nat.mul_le_mul_right ((n+18)/36) (scales hd).2
  unfold nearby position at h
  omega

private theorem far {n' : Nat} (hd : d < 25) (gap : n+22032 ≤ n')
    (h : nearby d n m) (h' : nearby d n' m) : False := by
  have inc := Nat.mul_le_mul_left (scale d) (show (n+18)/36+612 ≤ (n'+18)/36 by omega)
  rw [Nat.mul_add] at inc
  have := (scales hd).1
  unfold nearby position at h h'
  omega

theorem deficit_comparison (g : Star u v) : Comparison (deficit u v) (rough u v) 1101600 := by
  intro A N lo
  apply witnesses (D := 25) (P := 22032) nearby (fun n => by unfold deficit; omega)
  · intro n hn hi loss
    obtain ⟨d,m,hd,seen,paid⟩ := loss_witness g (by omega) loss
    have := bounds hd (by omega) seen
    exact ⟨d,m,hd,by omega,by omega,by omega,seen⟩
  intro d n n' m hd _ gap
  exact far hd gap

end IMark.Long.GrowthRough
