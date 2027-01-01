import IMark.Research.OffsetGrid

/-!
# An explicit height bound from the absence of centre hits

Rounding a half or third down to a multiple of five costs less than
five. Adding five to the coordinates absorbs that loss at every depth.
-/

namespace IMark.Long.OffsetGrid

/-- After the last zero-valued multiple of five, each factor of three
buys one further level with no centre hit on either quotient branch. -/
theorem weight_after {u v N : Nat}
    (h : ∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0)
    (k x : Nat) (hx : 3^k*(N+5) ≤ x+5) (hd : 5 ∣ x) :
    k ≤ weight u v x := by
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have pos := Nat.le_mul_of_pos_left (N+5)
      (Nat.pow_pos (n := k) (by decide : 0 < 3))
    rw [Nat.pow_succ,Nat.mul_comm (3^k),Nat.mul_assoc] at hx
    have h₂ := ih (half x) (by unfold half;omega) (by unfold half;omega)
    have h₃ := ih (third x) (by unfold third;omega) (by unfold third;omega)
    rw [weight_eq (h x (by omega) hd)]
    omega

end IMark.Long.OffsetGrid
