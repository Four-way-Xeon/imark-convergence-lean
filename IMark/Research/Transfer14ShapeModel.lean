import IMark.Research.Transfer14ShapeClause
import IMark.Research.ThreeBridge23

/-!
# Interpreting the additional phase bits

Atoms from the original game rules keep their original interpretation.
Only the five tags use the new phase parameter.
-/

namespace IMark.Long.Train.Twelve.Shape

open Rank.Transfer.Check ThreeBridge23.Local Tracks

variable {r i q b k n : Nat}

def model (b q a : Nat) : Bool :=
  if 8200 ≤ a then decide (q = a-8200) else env b a

private theorem agree (b q : Nat) (hr : r < 16) (hi : i < 512) :
    model b q (atom r i) = env b (atom r i) := by
  rw [model,ite_eq_right (by unfold atom; omega)]

private theorem at_bit (b q : Nat) (hr : r < 16) (hi : i < 512) :
    model b q (atom r i) = decide (value 2 3 (heap b r i) = 0) := by
  rw [agree b q hr hi,env,show (atom r i-1)/512 = r by unfold atom; omega,
    show (atom r i-1)%512 = i by unfold atom; omega]

private theorem at_tag (b q i : Nat) : model b q (tag i) = decide (q = i) := by
  simp [model,tag]

/-- In all game clauses, including those on boundary rows, the tags are absent. -/
private theorem play_model (b q r i j : Nat) : Holds (model b q) (rule r i j) := by
  have h := play b r i j
  unfold rule at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    dsimp only at h ⊢
    repeat' split
    all_goals
      simp (disch := omega) only [ite_eq_left,ite_eq_right,holds_union,holds_pos,
        holds_neg,holds_empty,holds_top,agree] at h ⊢
      all_goals assumption
  exact holds_top

private theorem choose_ok (hq : q < 5)
    (dry : ∀ t, 1 ≤ t → t ≤ 42 → value 2 3 (12*(18*b+t)) ≠ 0)
    (i j : Nat) : Holds (model b q) (choose i j) := by
  unfold choose
  split
  · simp only [holds_union,holds_pos,at_tag,decide_eq_true_eq]
    omega
  split
  · rename_i h
    rw [holds_neg,at_bit b q (r := 0) (i := i) (by decide) (by omega),decide_eq_false_iff_not]
    change value 2 3 (216*b+i) ≠ 0
    rw [show 216*b+i = 12*(18*b+i/12) by omega]
    exact dry _ (by omega) (by omega)
  exact holds_top

private theorem hole_ok (hn : n ≤ 18) (hk : k < n) (h : flank 2 (14+k) q)
    (z : value 2 3 (18*b+(14+k)) ≠ 0) : Holds (model b q) (hole q n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hole]
    by_cases e : k = n
    · subst k
      unfold flank at h
      rw [ite_eq_left h,holds_union,holds_neg,
        at_bit b q (r := 9) (i := 14+n) (by decide) (by omega),decide_eq_false_iff_not]
      exact .inl z
    have prev := ih (by omega) (by omega)
    split
    · exact holds_union.mpr (.inr prev)
    exact prev

private theorem test_ok (miss : ∀ t, 20 ≤ t → t ≤ 24 → flank 1 t q →
      value 2 3 (18*b+t) ≠ 0)
    (hk : k < 18) (pair : flank 2 (14+k) q) (z : value 2 3 (18*b+(14+k)) ≠ 0)
    (i j : Nat) : Holds (model b q) (test i j) := by
  unfold test
  split
  · by_cases e : i = q
    · subst i
      split
      · exact holds_union.mpr (.inr (hole_ok (by decide) hk pair z))
      split
      · rename_i h
        rw [holds_union,holds_neg,holds_neg,
          at_bit b q (r := 9) (i := 19+j) (by decide) (by omega),decide_eq_false_iff_not]
        exact .inr (miss _ (by omega) (by omega) h.2)
      exact holds_top
    have nt : Holds (model b q) (neg (tag i)) := by
      rw [holds_neg,at_tag,decide_eq_false_iff_not]
      exact Ne.symm e
    split
    · exact holds_union.mpr (.inl nt)
    split
    · exact holds_union.mpr (.inl nt)
    exact holds_top
  exact holds_top

theorem models (hq : q < 5)
    (dry : ∀ t, 1 ≤ t → t ≤ 42 → value 2 3 (12*(18*b+t)) ≠ 0)
    (miss : ∀ t, 20 ≤ t → t ≤ 24 → flank 1 t q → value 2 3 (18*b+t) ≠ 0)
    (hk : k < 18) (pair : flank 2 (14+k) q) (z : value 2 3 (18*b+(14+k)) ≠ 0)
    (s : Nat) : Holds (model b q) (Shape.input s) := by
  unfold Shape.input clause
  split
  · exact play_model _ _ _ _ _
  split
  · exact choose_ok hq dry _ _
  split
  · exact test_ok miss hk pair z _ _
  exact holds_top

end IMark.Long.Train.Twelve.Shape
