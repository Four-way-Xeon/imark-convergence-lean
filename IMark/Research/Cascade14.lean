import IMark.Research.Cascade14Local
import IMark.Research.CascadeHalf

/-!
# The first game's local alternative with a linear budget

The depth of the ternary descent is chosen just large enough to
separate the two projected starts. A budget linear in the requested
number of points suffices. We also supply the exponential interface.
-/

namespace IMark.Long.Cascade

open Mantissa Packing14

private theorem bracket (w : Nat) (pos : 0 < w) :
    ∃ s : Nat, 4*w < 3^(s+1) ∧ 3^(s+1) ≤ 12*w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases first : w = 0
    · subst w
      exact ⟨1,by decide⟩
    obtain ⟨s,lo,hi⟩ := ih (by omega)
    by_cases enough : 4*(w+1) < 3^(s+1)
    · exact ⟨s,enough,by omega⟩
    exact ⟨s+1,by rw [Nat.pow_succ 3 (s+1)]; omega⟩

private theorem patch {n k B t : Nat} (none : ¬ Back (center 1 4) n B)
    (size : 500000000000000000000*k ≤ B) (big : B ≤ n)
    (small : 3^t ≤ 12*width k) : Clear n k t := by
  intro h ht p loc
  have cap := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) ht) small
  unfold Near at loc
  unfold width at *
  apply clear (t := h) (Or.inl ⟨rfl,rfl⟩ : Rank.Star 1 4) none (by decide : 0 < 36003)
  · rw [Nat.mul_comm]
    omega
  · have lo : 3^h*(4*36003+4) ≤ 3^h*p := by
      rw [Nat.mul_comm (3^h) (4*36003+4)]
      omega
    exact Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide))
  · unfold Near
    omega

/-- If no dyadic descent occurs, there are k centres with the stated
separation in a linear-size neighbourhood of n or n/3. -/
theorem branch14_linear {n k B : Nat} (hk : 1 ≤ k)
    (budget : 500000000000000000000*k ≤ B)
    (large : B ≤ n) (hit : center 1 4 n) :
    Back (center 1 4) n B ∨ Crowd (center 1 4) n k B := by
  by_cases back : Back (center 1 4) n B
  · exact Or.inl back
  obtain ⟨s,lo,hi⟩ := bracket (width k) (by unfold width; omega)
  exact Or.inr (many (patch back budget large hi) lo (by unfold width; omega)
    (by omega) large hit)

theorem concrete14 : Branch (center 1 4) 45 := by
  intro n k hk large hit
  apply branch14_linear hk _ large hit
  have small : 500000000000000000000 ≤ 3^44 := by decide
  have step : k ≤ 3^k := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have size := Nat.mul_le_mul small step
  rw [← Nat.pow_add] at size
  exact Nat.le_trans size (Nat.pow_le_pow_right (by decide) (by omega))

theorem branch14 : ∃ C, 0 < C ∧ Branch (center 1 4) C :=
  ⟨45,by decide,concrete14⟩

end IMark.Long.Cascade
