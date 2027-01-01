import IMark.Research.FifthStairRates14Index

/-!
# Affine identities for the two marker families

The scale p/q is kept unreduced. The upper error q*F(a)-p*a has the
same peak at each y marker. Each x marker has a strictly positive
deficit, with an explicit geometric dependence on its level.
-/

namespace IMark.Driven.Fifth.Stair.First

def p (d : Nat) := (d-1)*(2*d-4)
def q (d : Nat) := 5*d-4
def mass (d : Nat) := p d+q d
def offset (d : Nat) := d*(2*d-4)
def deficit (d : Nat) := (d-6)*(4*d-1)+10

/-- Global and tail maximum of q*F(a)-p*a. -/
def top (d : Nat) := offset d+mass d*(6*d+5)-2*q d

/-- Global and tail minimum of F(a). -/
def bottom (d : Nat) := 6*d+7

variable {d : Nat}

theorem p_pos (hd : 6 ≤ d) : 0 < p d :=
  Nat.mul_pos (by omega : 0 < d-1) (by omega : 0 < 2*d-4)

theorem q_pos (hd : 6 ≤ d) : 0 < q d := by unfold q; omega

theorem mass_pos (hd : 6 ≤ d) : 0 < mass d := by
  unfold mass
  have := q_pos hd
  omega

theorem deficit_pos (d : Nat) : 0 < deficit d := by unfold deficit; omega

theorem wide_cost (hd : 6 ≤ d) : 3*q d < mass d*(d+2) := by
  have a := Nat.mul_lt_mul_of_pos_left (show 3 < d+2 by omega) (q_pos hd)
  have b := Nat.mul_le_mul_right (d+2) (show q d ≤ mass d by unfold mass;omega)
  rw [Nat.mul_comm 3]
  exact Nat.lt_of_lt_of_le a b

theorem top_add (hd : 6 ≤ d) :
    top d + 2*q d = offset d + mass d*(6*d+5) := by
  have := wide_cost hd
  have := Nat.mul_le_mul_left (mass d) (show d+2 ≤ 6*d+5 by omega)
  exact Nat.sub_add_cancel (by omega)

private theorem shift_p (m : Nat) : p (6+m) = (5+m)*(8+2*m) := by
  unfold p
  rw [show 6+m-1 = 5+m by omega,show 2*(6+m)-4 = 8+2*m by omega]

private theorem shift_q (m : Nat) : q (6+m) = 26+5*m := by unfold q;omega

private theorem shift_offset (m : Nat) : offset (6+m) = (6+m)*(8+2*m) := by
  unfold offset
  rw [show 2*(6+m)-4 = 8+2*m by omega]

private theorem shift_deficit (m : Nat) : deficit (6+m) = m*(23+4*m)+10 := by
  unfold deficit
  rw [show 6+m-6=m by omega,show 4*(6+m)-1=23+4*m by omega]

theorem mass_eq (hd : 6 ≤ d) : mass d = d*(2*d-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mass,shift_p,shift_q,show 2*(6+m)-1=11+2*m by omega]
  grind

/-- A polynomial expression for the sharp upper constant. -/
theorem top_polynomial (hd : 6 ≤ d) : top d + 19*d = 12*d^3 + 6*d^2 + 8 := by
  have e := top_add hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mass,shift_p,shift_q,shift_offset] at e
  grind

theorem prefix_strict (hd : 6 ≤ d) : q d*(x d 0+1) < top d := by
  have e := top_add hd
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mass,shift_p,shift_q,shift_offset] at e
  rw [q,show 5*(6+m)-4=26+5*m by omega,x_zero]
  grind

private theorem balance (hd : 6 ≤ d) :
    d*offset d+q d*d = mass d*d+offset d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [mass,shift_p,shift_q,shift_offset]
  grind

theorem second_pair (hd : 6 ≤ d) (h : Nat) :
    q d*x d (h+1) = mass d*y d h+offset d := by
  induction h with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [mass,shift_p,shift_q,shift_offset,x_step,x_zero,y_zero]
    grind
  | succ h ih =>
    rw [x_step d (h+1),y_step d h]
    have := congrArg (d*·) ih
    have := balance hd
    grind

theorem first_pair (hd : 6 ≤ d) (h : Nat) :
    q d*y d h + deficit d*d^(h+2) = mass d*x d h+offset d := by
  induction h with
  | zero =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [mass,shift_p,shift_q,shift_offset,shift_deficit,x_zero,y_zero]
    grind
  | succ h ih =>
    rw [x_step d h,y_step d h,show h+1+2=h+2+1 by omega,Nat.pow_succ]
    have := congrArg (d*·) ih
    have := balance hd
    grind

theorem Adjacent.error {l r : Nat} (edge : Adjacent d l r) (hd : 6 ≤ d) :
    ∃ loss, q d*r+loss = mass d*l+offset d ∧
      (loss = 0 → ∃ h, l = y d h) := by
  cases edge with
  | first h =>
    have pos := Nat.mul_pos (deficit_pos d) (Nat.pow_pos (n := h+2) (by omega : 0 < d))
    exact ⟨_,first_pair hd h,fun zero => False.elim (by omega)⟩
  | second h => exact ⟨0,second_pair hd h,fun _ => ⟨h,rfl⟩⟩

/-- z=0 on the short part of a step, z=3 on the long part. -/
theorem error_identity (hd : 6 ≤ d) {l r loss a c z : Nat}
    (pair : q d*r+loss = mass d*l+offset d) (eq : a+c+2 = r+z) :
    q d*c + loss + mass d*(a+6*d+5) = p d*a + top d + mass d*l + q d*z := by
  have ht := top_add hd
  have e := congrArg (q d*·) eq
  unfold mass at *
  grind

end IMark.Driven.Fifth.Stair.First
