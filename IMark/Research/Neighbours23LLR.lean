import IMark.Research.Neighbours23Strip
import IMark.Research.Neighbours23LLRBook

/-!
# Two left rows force a third

Read successive rows in the direction of division by three. After
restricting to eight columns that are constant along the halving
axis, the pattern left, left, right is impossible. The four-row
test uses only negative offsets. The centre outcomes are unrestricted.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)

namespace LLR

open Rank.Transfer.Check

theorem play_holds {f : Env} {z a b h v t : Nat}
    (rule : f z = true ↔ f a ≠ true ∧ f b ≠ true ∧
      (2 ∣ t → f h ≠ true) ∧ (3 ∣ t → f v ≠ true)) (q : Nat) :
    Holds f (play z a b h v t q) := by
  unfold play
  split
  · by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind
  · split
    · simp; grind
    split
    · simp; grind
    split
    · simp; grind
    split
    · simp; grind
    exact holds_top

structure Witness where
  x : Nat
  large : 25 ≤ x
  cells : Rectangle x 7 3
  first : ∀ i, i ≤ 7 → Z (place x i 3-1)
  second : ∀ i, i ≤ 7 → Z (place x i 2-1)
  last : ∀ i, i ≤ 7 → ¬ Z (place x i 1-1)

namespace Witness

variable (w : Witness) {r t : Nat}

def center (r : Nat) := place w.x (r/4) (r%4)

def env (a : Nat) : Bool :=
  decide (Z (w.center ((a-1)/160)-(a-1)%160))

theorem read_cell (r : Nat) (ht : t < 160) :
    w.env (p r t) = decide (Z (w.center r-t)) := by
  unfold env p
  rw [show (1+160*r+t-1)/160 = r by omega,show (1+160*r+t-1)%160 = t by omega]

private theorem coordinates (a : 4 ≤ r) (b : 0 < r%4) :
    6 ∣ w.center r ∧ 150 ≤ w.center r ∧
      w.center (r-4) = w.center r/2 ∧ w.center (r-1) = w.center r/3 := by
  let i := r/4-1
  let j := r%4-1
  have d : w.center r = 6*place w.x i j := by
    rw [center,show r/4 = i+1 by unfold i; omega,show r%4 = j+1 by unfold j; omega,
      up_two,up_three]
    omega
  have e : w.center (r-4) = 3*place w.x i j := by
    rw [center,show (r-4)/4 = i by unfold i; omega,show (r-4)%4 = j+1 by unfold j; omega,
      up_three]
  have g : w.center (r-1) = 2*place w.x i j := by
    rw [center,show (r-1)/4 = i+1 by unfold i; omega,show (r-1)%4 = j by unfold j; omega,
      up_two]
  have le : w.x ≤ place w.x i j :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have := w.large
  omega

private theorem real_play (a : 4 ≤ r) (b : 0 < r%4) (ht : t ≤ 142) (q : Nat) :
    Holds w.env (play (p r t) (p r (t+2)) (p r (t+3))
      (p (r-4) (t/2)) (p (r-1) (t/3)) t q) := by
  obtain ⟨d,large,half,third⟩ := w.coordinates a b
  apply play_holds
  rw [w.read_cell _ (by omega),w.read_cell _ (by omega),w.read_cell _ (by omega),
    w.read_cell _ (by omega),w.read_cell _ (by omega),half,third]
  simp only [ne_eq,decide_eq_true_eq]
  rw [back d (by omega : t+3 ≤ w.center r)]
  grind

private theorem mark (hr : r < 32) :
    Holds w.env (if r%4 = 0 then top else if r%4 = 1 then neg (p r 1) else pos (p r 1)) := by
  have hi : r/4 ≤ 7 := by omega
  rcases (by omega : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3) with h|h|h|h
  · simp [h]
  · simp [h,w.read_cell r (by decide : 1 < 160),center,w.last _ hi]
  · simpa [h,w.read_cell r (by decide : 1 < 160),center] using w.second _ hi
  · simpa [h,w.read_cell r (by decide : 1 < 160),center] using w.first _ hi

theorem real_row (r t q : Nat) : Holds w.env (row r t q) := by
  unfold row
  split
  · exact holds_top
  have cell : Blocked (w.center r) := w.cells _ _ (by omega) (by omega)
  split
  · simp [w.read_cell r (by decide : 2 < 160),cell.1]
  split
  · simp [w.read_cell r (by decide : 3 < 160),cell.2]
  split
  · exact w.mark (by omega)
  split
  · exact w.real_play (by omega) (by omega) (by omega) _
  · exact holds_top

include w in
theorem absurd : False := impossible (f := w.env) (fun _ => w.real_row _ _ _)

end Witness

end LLR

theorem left_left (x : Nat) (large : 25 ≤ x) (cells : Rectangle x 7 3)
    (first : ∀ i, i ≤ 7 → Z (place x i 3-1))
    (second : ∀ i, i ≤ 7 → Z (place x i 2-1)) :
    ∃ i, i ≤ 7 ∧ Z (place x i 1-1) := by
  apply Classical.byContradiction
  intro no
  exact LLR.Witness.absurd ⟨x,large,cells,first,second,fun i hi e => no ⟨i,hi,e⟩⟩

end IMark.Long.Neighbours23
