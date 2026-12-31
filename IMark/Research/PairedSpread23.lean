import IMark.Research.PairedFront23

/-!
# A paired exception produces an interval of central zeros

At twice the middle-row centre, the two subtraction options are
suppressed by zeros on the half and third rows. The central outcome
therefore flips from one ternary level to the next. A nonzero centre
starts a whole nonzero interval by the first-event test. A zero centre
propagates along the entire interval because the preceding level and
the half row supply no zero division options.

On every other level, all multiples of five throughout the resulting
interval are losing heaps. The endpoints have the same fixed ratio
on all these levels.
-/

namespace IMark.Long.PairedSpread23

open Tracks

variable {y w H j : Nat}

/-- On the doubled row, record the left zero and the state of all
the centres in the right interval. -/
def Off (y w : Nat) : Prop :=
  Z (2*y-1) ∧ ∀ i, i ≤ w → ¬ Z (2*y+5*i)

def On (y w : Nat) : Prop :=
  Z (2*y-1) ∧ ∀ i, i ≤ w → Z (2*y+5*i)

private theorem Front.left_above (h : Front y w) (hl : Z (2*y/3-1)) : Z (2*y-1) := by
  have := h.aligned
  have := h.large
  apply next_left (by omega) (by omega) hl
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact h.before

/-- A zero in the third row excludes the new centre. The zeros three,
eight and thirteen steps to the right then exclude the next three
centres. All remaining cases follow by the two-centre test. -/
theorem Front.off (h : Front y w) (hl : Z (2*y/3-1)) (hz : Z (2*y/3)) : Off y w := by
  have := h.aligned
  have := h.large
  have he := h.left_above hl
  have h₀ : ¬ Z (2*y) := no_triple hz (by omega) (by omega)
  have h₃ := after_three (by omega) (by omega) hl he h₀
  have h₈ := after_eight (by omega) h₃ (by
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact h.four)
  have h₁₃ : Z (2*y+13) := by
    apply (real_step (by decide : 0 < 2) (by decide : 2 < 3) h₈).2.2.mpr
    intro g
    have := gate_dvd g
    omega
  refine ⟨he,?_⟩
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 4
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact h₀
      · exact add_u_ne (by decide) h₃
      · exact add_u_ne (by decide) h₈
      · exact add_u_ne (by decide) h₁₃
    apply quiet (by omega) (by omega)
    · rw [show 2*y+5*i-5 = 2*y+5*(i-1) by omega]
      exact ih _ (by omega) (by omega)
    · rw [show 2*y+5*i-10 = 2*y+5*(i-2) by omega]
      exact ih _ (by omega) (by omega)
    · rw [show 5*((2*y+5*i)/10)-5 = y+5*(i/2-1) by omega]
      exact h.ordinary _ (by omega) (by omega)
    · intro he
      rw [show 5*((2*y+5*i)/10)-10 = y+5*(i/2-2) by omega]
      exact h.ordinary _ (by omega) (by omega)

/-- In the other direction the two exact quotients of the centre
are both nonzero. The entire new row of centres is unblocked. -/
theorem Front.on (h : Front y w) (hl : Z (2*y/3-1))
    (hn : ∀ i, 3*i ≤ w → ¬ Z (2*y/3+5*i)) : On y w := by
  have := h.aligned
  have := h.large
  have free (i : Nat) (hi : i ≤ w) : 0 ∉ divValues 2 3 (2*y+5*i) := by
    intro g
    rcases gate_cases g with ⟨hd,hz⟩ | ⟨hd,hz⟩
    · by_cases e : i = 0
      · apply h.center
        rwa [show y = (2*y+5*i)/2 by omega]
      apply (h.ordinary (i/2) (by omega) (by omega)).center
      rwa [show y+5*(i/2) = (2*y+5*i)/2 by omega]
    · apply hn (i/3) (by omega)
      rwa [show 2*y/3+5*(i/3) = (2*y+5*i)/3 by omega]
  have h₀ : Z (2*y) := by
    apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ 2*y)).mpr
    exact ⟨no_triple hl (by omega) (by omega),no_double h.left (by omega) (by omega),
      free 0 (Nat.zero_le _)⟩
  refine ⟨h.left_above hl,?_⟩
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    have step := (real_step (by decide : 0 < 2) (by decide : 2 < 3) (ih (by omega))).2.2
    rw [show 2*y+5*(i+1) = 2*y+5*i+(2+3) by omega]
    apply step.mpr
    rw [show 2*y+5*i+(2+3) = 2*y+5*(i+1) by omega]
    exact free (i+1) hi

private theorem axis_third (H j : Nat) : 2*axis H (j+1)/3 = 2*axis H j := by
  rw [axis_step]
  omega

theorem Hypotheses.initial (h : Hypotheses H) : Off (axis H 0) (3^0) := by
  apply (h.front 0).off
  · rw [show 2*axis H 0/3-1 = 2*(5*H)+59 by unfold axis; omega]
    exact h.at59
  · rw [show 2*axis H 0/3 = 2*(5*H)+60 by unfold axis; omega]
    exact h.at60

theorem Hypotheses.to_on (h : Hypotheses H) (old : Off (axis H j) (3^j)) :
    On (axis H (j+1)) (3^(j+1)) := by
  apply (h.front (j+1)).on
  · rw [axis_third]
    exact old.1
  · intro i hi
    rw [axis_third]
    rw [Nat.pow_succ] at hi
    exact old.2 _ (by omega)

theorem Hypotheses.to_off (h : Hypotheses H) (old : On (axis H j) (3^j)) :
    Off (axis H (j+1)) (3^(j+1)) := by
  apply (h.front (j+1)).off
  · rw [axis_third]
    exact old.1
  · rw [axis_third]
    exact old.2 0 (Nat.zero_le _)

theorem Hypotheses.even (h : Hypotheses H) (j : Nat) : Off (axis H (2*j)) (3^(2*j)) := by
  induction j with
  | zero => exact h.initial
  | succ j ih =>
    rw [Nat.mul_succ]
    exact h.to_off (h.to_on ih)

/-- A common multiplicative interval of positive width on every
second ternary level. The inequalities use block indices. -/
theorem spread (h : Hypotheses H) :
    ∀ j n, (9*(2*H+12))*3^(2*j) ≤ n → n ≤ (9*(2*H+12)+3)*3^(2*j) →
      value 2 3 (5*n) = 0 := by
  intro j n hl hu
  have on := h.to_on (h.even j)
  let a := (9*(2*H+12))*3^(2*j)
  have eq : 2*axis H (2*j+1) = 5*a := by
    unfold axis a
    rw [Nat.pow_succ, Nat.pow_succ]
    calc
      _ = (2*(5*H+30)*3*3)*3^(2*j) := by ac_rfl
      _ = _ := by rw [show 2*(5*H+30)*3*3 = 5*(9*(2*H+12)) by omega, Nat.mul_assoc]
  have bound : n-a ≤ 3^(2*j+1) := by
    rw [Nat.add_mul] at hu
    rw [Nat.pow_succ]
    unfold a
    omega
  have hz := on.2 (n-a) bound
  rw [eq,← Nat.mul_add, Nat.add_sub_of_le hl] at hz
  exact hz

end IMark.Long.PairedSpread23
