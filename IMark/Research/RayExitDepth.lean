import IMark.Research.RayExitWindow

/-!
# Five parallel layers before the first intrinsic exception

Remove the three forbidden classes above P. At most three active
vertices can occur consecutively without a division, and only the
right flank can read an active half. The explicit rank below deals
with every move at once for x ≤ 6P.
-/

namespace IMark.Long.Rank.Phase14.Exit

def Mask (x : Nat) := x%5=0 ∨ x%5=2 ∨ x%10=8

instance (x : Nat) : Decidable (Mask x) := by unfold Mask; infer_instance

def Child (x y : Nat) := y=x-1 ∨ y=x-4 ∨ x=2*y ∨ x=3*y

def depth (P x : Nat) :=
  if x ≤ P ∨ Mask x then 0
  else if x%5=1 then (if x ≤ 2*P then 1 else 3)
  else if x%10=4 then (if x ≤ 3*P then 3 else 5)
  else if x%10=3 then (if x ≤ 3*P then 2 else 4)
  else if x ≤ 3*P then 1 else 3

variable {P x y : Nat}

theorem depth_le (P x : Nat) : depth P x ≤ 5 := by
  unfold depth
  repeat' split
  all_goals decide

theorem depth_pos (lo : P < x) (a : ¬ Mask x) : 0 < depth P x := by
  unfold depth
  rw [ite_eq_right (by simp [a,Nat.not_le.mpr lo] : ¬ (x ≤ P ∨ Mask x))]
  repeat' split
  all_goals decide

private theorem active (a : ¬ Mask x) : x%5=1 ∨ x%10=3 ∨ x%10=4 ∨ x%10=9 := by
  unfold Mask at a
  omega

set_option maxHeartbeats 4000000 in
theorem decrease (lo : P < x) (hi : x ≤ 6*P) (a : ¬ Mask x) (move : Child x y) :
    depth P y < depth P x := by
  by_cases stop : y ≤ P ∨ Mask y
  · rw [depth,ite_eq_left stop]
    exact depth_pos lo a
  have sx : ¬ (x ≤ P ∨ Mask x) := by simp [a,Nat.not_le.mpr lo]
  have b : ¬ Mask y := fun t => stop (.inr t)
  have low : P < y := Nat.lt_of_not_ge fun le => stop (.inl le)
  have ax := active a
  have ay := active b
  unfold depth
  rw [ite_eq_right stop,ite_eq_right sx]
  clear a b stop sx
  unfold Child at move
  repeat' split
  all_goals omega

/-- The five levels are attained on an actual chain of allowed moves
among unmasked residues. No claim about the five outcomes is needed. -/
theorem five_vertices (lo : 20 ≤ P) :
    ∃ a b c d e, a ≤ 6*P ∧
      Child a b ∧ Child b c ∧ Child c d ∧ Child d e ∧
      P < e ∧ ¬Mask a ∧ ¬Mask b ∧ ¬Mask c ∧ ¬Mask d ∧ ¬Mask e := by
  let q := 10*((P+1)/10+1)+3
  refine ⟨3*q+5,3*q+4,3*q,q,q-4,?_,.inl (by omega),.inr (.inl (by omega)),
    .inr (.inr (.inr rfl)),.inr (.inl rfl),?_,?_,?_,?_,?_,?_⟩ <;> simp only [q,Mask] <;> omega

end IMark.Long.Rank.Phase14.Exit
