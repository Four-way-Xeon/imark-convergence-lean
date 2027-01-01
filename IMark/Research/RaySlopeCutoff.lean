import IMark.Research.RayTrigger

/-!
# A finite search bound from any putative logarithmic slope

A single centre hit sufficiently late for k forces k units of loss
per ten ternary exponents, for arbitrarily many consecutive windows.
Consequently a finite slope p forces the complete absence of such
hits at k = 10p + 1. No bound on the additive error in the definition
of the slope is needed.
-/

namespace IMark.Long.OutcomeLoss

open Cascade Rank Density PhaseDensity

variable {u v p k : Nat}

/-- A trigger bounds even the upper half of a proposed linear estimate. -/
theorem trigger_le (g : Star u v) (tr : Trigger u v k) (hk : 1 ≤ k)
    (cap : ∃ C, ∀ j : Nat, loss u v (3^j) ≤ p*j+C) : k ≤ 10*p := by
  obtain ⟨C,upper⟩ := cap
  let e := windowCost u*k
  let j := p*e+C+1
  let M := 3^e
  let N := 3^(10*j+e)
  have le : M ≤ N := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : e ≤ 10*j+e)
  have span : 3^(10*j)*M ≤ M+(N-M) := by
    rw [Nat.add_sub_of_le le]
    exact Nat.le_of_eq (Nat.pow_add 3 (10*j) e).symm
  have many : k*j ≤ total (deficit u v) M (N-M) :=
    many_of_trigger g tr hk (Nat.le_refl _) span
  have add := total_add (deficit u v) 0 M (N-M)
  rw [Nat.add_sub_of_le le,Nat.zero_add] at add
  have cost := deficit_upper g 0 N
  have eq := loss_eq g N
  have hi : loss u v N ≤ p*(10*j+e)+C := upper (10*j+e)
  rw [Nat.mul_add,Nat.mul_left_comm p 10] at hi
  apply Nat.le_of_not_gt
  intro big
  have bad := Nat.mul_le_mul_right j big
  rw [Nat.succ_mul,Nat.mul_assoc] at bad
  omega

/-- The endpoint is excluded. Only the cost parameter of the game
and the proposed slope enter this threshold. -/
def slopeCutoff (u p : Nat) : Nat := 3^(shellCost u*(10*p+1))

theorem Linear.no_centers (h : Linear u v p) (g : Star u v) :
    ∀ x, slopeCutoff u p ≤ x → 5 ∣ x → value u v x ≠ 0 := by
  intro x hx hd hz
  have t : Trigger u v (10*p+1) := ⟨x,hx,hd,hz⟩
  have cap : ∃ C, ∀ j : Nat, loss u v (3^j) ≤ p*j+C := by
    obtain ⟨C,upper⟩ := h
    exact ⟨C,fun j => (upper j _ (Nat.le_refl _)
      (Nat.pow_lt_pow_right (by decide) (by omega))).1⟩
  exact Nat.not_succ_le_self _ (trigger_le g t (by omega) cap)

end IMark.Long.OutcomeLoss
