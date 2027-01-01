import IMark.Research.Neighbours23RightBook
import IMark.Research.Neighbours23LLR
import IMark.Research.Neighbours23Square

/-!
# A forced prefix on the negative side of a right patch

Only the first five positions to the left are assumed at each vertex.
Forty positions are then fixed in the interior. At distance 41 the
indicator is nondecreasing along doubling. A change from zero to one
can only occur directly above the same change one row earlier.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)

/-- The known five left neighbours of a right patch. -/
def BackFive (x : Nat) :=
  ¬ Z (x-1) ∧ ¬ Z (x-2) ∧ ¬ Z (x-3) ∧ Z (x-4) ∧ Z (x-5)

def Forty (x n : Nat) :=
  ∀ t, 1 ≤ t → t ≤ n → (Z (x-t) ↔ t ∈ RightTest.offsets)

def Fork (x : Nat) := Z (x-41)

def Change (x : Nat) := ¬ Fork x ∧ Fork (2*x)

theorem Patch.back_five {x : Nat} (h : Patch true x 3) : BackFive x :=
  ⟨(h.trim (m := 1) (by decide)).absent.1,h.blocked.2,h.blocked.1,
    (h.trim (m := 2) (by decide)).four,h.five⟩

namespace RightTest

open Rank.Transfer.Check

def Good (x : Nat) : Prop :=
  Forty (place x 4 4) 40 ∧
  (Fork (place x 4 4) → Fork (place x 5 4)) ∧
  (¬ Fork (place x 4 4) → Fork (place x 5 4) →
      ¬ Fork (place x 4 3) ∧ Fork (place x 5 3))

structure Witness where
  x : Nat
  large : 56 ≤ x
  cells : ∀ i j, i ≤ 5 → j ≤ 4 → BackFive (place x i j)
  fails : ¬ Good x

namespace Witness

variable (w : Witness) {r t : Nat}

def center (r : Nat) := place w.x (r/5) (r%5)

def env (a : Nat) : Bool :=
  decide (Z (w.center ((a-1)/336)-(a-1)%336))

theorem read_cell (r : Nat) (ht : t < 336) :
    w.env (p r t) = decide (Z (w.center r-t)) := by
  unfold env p
  rw [show (1+336*r+t-1)/336 = r by omega,show (1+336*r+t-1)%336 = t by omega]

private theorem coordinates (a : 5 ≤ r) (b : 0 < r%5) :
    6 ∣ w.center r ∧ 336 ≤ w.center r ∧
      w.center (r-5) = w.center r/2 ∧ w.center (r-1) = w.center r/3 := by
  let i := r/5-1
  let j := r%5-1
  have d : w.center r = 6*place w.x i j := by
    rw [center,show r/5 = i+1 by unfold i; omega,show r%5 = j+1 by unfold j; omega,
      up_two,up_three]
    omega
  have e : w.center (r-5) = 3*place w.x i j := by
    rw [center,show (r-5)/5 = i by unfold i; omega,show (r-5)%5 = j+1 by unfold j; omega,
      up_three]
  have g : w.center (r-1) = 2*place w.x i j := by
    rw [center,show (r-1)/5 = i+1 by unfold i; omega,show (r-1)%5 = j by unfold j; omega,
      up_two]
  have le : w.x ≤ place w.x i j :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have := w.large
  omega

private theorem real_play (a : 5 ≤ r) (b : 0 < r%5) (ht : t ≤ 330) (q : Nat) :
    Holds w.env (LLR.play (p r t) (p r (t+2)) (p r (t+3))
      (p (r-5) (t/2)) (p (r-1) (t/3)) t q) := by
  obtain ⟨d,large,half,third⟩ := w.coordinates a b
  apply LLR.play_holds
  rw [w.read_cell _ (by omega),w.read_cell _ (by omega),w.read_cell _ (by omega),
    w.read_cell _ (by omega),w.read_cell _ (by omega),half,third]
  simp only [ne_eq,decide_eq_true_eq]
  rw [back d (by omega : t+3 ≤ w.center r)]
  grind

private theorem miss_ok (n : Nat) (hn : n ≤ 40) (bad : ¬ Forty (w.center 24) n) :
    Holds w.env (miss n) := by
  induction n with
  | zero => exact (bad (by intro t lo hi; omega)).elim
  | succ n ih =>
    rw [miss,holds_union]
    by_cases h : Forty (w.center 24) n
    · right
      have wrong : ¬ (Z (w.center 24-(n+1)) ↔ n+1 ∈ offsets) := by
        intro yes
        apply bad
        intro t lo hi
        by_cases e : t = n+1
        · rwa [e]
        exact h t lo (by omega)
      split
      · rw [holds_neg,w.read_cell _ (by omega),decide_eq_false_iff_not]
        grind
      · rw [holds_pos,w.read_cell _ (by omega),decide_eq_true_eq]
        grind
    · exact .inl (ih (by omega) h)

private theorem fails_ok (q : Nat) : Holds w.env (failure q) := by
  rw [failure,holds_union]
  by_cases ok : Forty (w.center 24) 40
  · left
    have no : ¬ ((Z (w.center 24-41) → Z (w.center 29-41)) ∧
        (¬ Z (w.center 24-41) → Z (w.center 29-41) →
          ¬ Z (w.center 23-41) ∧ Z (w.center 28-41))) := fun h => w.fails ⟨ok,h⟩
    repeat' first | split
    all_goals simp only [holds_union,holds_pos,holds_neg,w.read_cell _ (by decide : 41 < 336),
      decide_eq_true_eq,decide_eq_false_iff_not] <;> grind
  exact .inr (w.miss_ok _ (by decide) ok)

theorem real_row (r t q : Nat) : Holds w.env (row r t q) := by
  unfold row
  split
  · exact w.fails_ok _
  have cell : BackFive (w.center r) := w.cells _ _ (by omega) (by omega)
  split
  · rename_i cond
    split
    · rw [holds_neg,w.read_cell _ (by omega),decide_eq_false_iff_not]
      rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl
      · exact cell.1
      · exact cell.2.1
      · exact cell.2.2.1
    · rw [holds_pos,w.read_cell _ (by omega),decide_eq_true_eq]
      rcases (by omega : t = 4 ∨ t = 5) with rfl|rfl
      · exact cell.2.2.2.1
      · exact cell.2.2.2.2
  split
  · exact w.real_play (by omega) (by omega) (by omega) _
  · exact holds_top

include w in
theorem absurd : False := impossible (f := w.env) (fun _ => w.real_row _ _ _)

end Witness

theorem local_rule {x : Nat} (large : 56 ≤ x)
    (cells : ∀ i j, i ≤ 5 → j ≤ 4 → BackFive (place x i j)) : Good x := by
  apply Classical.byContradiction
  exact fun no => Witness.absurd ⟨x,large,cells,no⟩

end RightTest
end IMark.Long.Neighbours23
