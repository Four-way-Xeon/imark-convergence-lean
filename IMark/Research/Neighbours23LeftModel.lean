import IMark.Research.Neighbours23LeftBook
import IMark.Research.Neighbours23LLR

/-!
# Every sufficiently large left rectangle excludes the preceding five

The hypothesis tests neighbours at 2^i 3^j x for i ≤ 7 and j ≤ 6.
The conclusion concerns the single position 6x−5. The checked local
test does not assume a period, an infinite model, or a bound on the
settling time.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)

namespace LeftTest

open Rank.Transfer.Check

variable {r s t b : Nat}

private theorem space (hr : r < 56) : offset r+6 < offset (r+1) :=
  (show ∀ a : Fin 56, offset a.val+6 < offset (a.val+1) by decide +kernel) ⟨r,hr⟩

private theorem mono (le : r ≤ s) (hi : s ≤ 56) : offset r ≤ offset s := by
  induction s with
  | zero => rw [show r = 0 by omega]; exact Nat.le_refl _
  | succ s ih =>
    by_cases e : r = s+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega) (by omega)
    have := space (r := s) (by omega)
    omega

private theorem unique (hr : r < 56) (hs : s < 56)
    (ht : offset r+t < offset (r+1)) (hb : offset s+b < offset (s+1))
    (eq : p r t = p s b) : r = s ∧ t = b := by
  unfold p at eq
  by_cases lt : r < s
  · have : offset (r+1) ≤ offset s := mono lt (by omega)
    omega
  by_cases gt : s < r
  · have : offset (s+1) ≤ offset r := mono gt (by omega)
    omega
  have : r = s := by omega
  subst s
  omega

structure Witness where
  x : Nat
  large : 243 ≤ x
  cells : Rectangle x 7 6
  left : ∀ i j, i ≤ 7 → j ≤ 6 → Z (place x i j-1)
  on : Z (6*x-5)

namespace Witness

variable (w : Witness)

def center (r : Nat) := place w.x (r/7) (r%7)

noncomputable def env (a : Nat) : Bool := by
  classical
  exact decide (∃ r t, r < 56 ∧ offset r+t < offset (r+1) ∧ a = p r t ∧ Z (w.center r-t))

private theorem cell (hr : r < 56) (ht : offset r+t < offset (r+1)) :
    w.env (p r t) = true ↔ Z (w.center r-t) := by
  classical
  unfold env
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨s,b,hs,hb,e,z⟩
    obtain ⟨rfl,rfl⟩ := unique hr hs ht hb e
    exact z
  · exact fun z => ⟨r,t,hr,ht,rfl,z⟩

private theorem coordinates (a : 7 ≤ r) (b : 0 < r%7) :
    6 ∣ w.center r ∧ 1458 ≤ w.center r ∧
      w.center (r-7) = w.center r/2 ∧ w.center (r-1) = w.center r/3 := by
  let i := r/7-1
  let j := r%7-1
  have d : w.center r = 6*place w.x i j := by
    rw [center,show r/7 = i+1 by unfold i; omega,show r%7 = j+1 by unfold j; omega,
      up_two,up_three]
    omega
  have e : w.center (r-7) = 3*place w.x i j := by
    rw [center,show (r-7)/7 = i by unfold i; omega,show (r-7)%7 = j+1 by unfold j; omega,
      up_three]
  have g : w.center (r-1) = 2*place w.x i j := by
    rw [center,show (r-1)/7 = i+1 by unfold i; omega,show (r-1)%7 = j by unfold j; omega,
      up_two]
  have le : w.x ≤ place w.x i j :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have := w.large
  omega

private theorem real_play (hr : r < 56) (a : 7 ≤ r) (b : 0 < r%7) (ht : t ≤ 1450)
    (h : offset r+(t+3) < offset (r+1))
    (h₂ : offset (r-7)+t/2 < offset (r-7+1))
    (h₃ : offset (r-1)+t/3 < offset (r-1+1)) (q : Nat) :
    Holds w.env (LLR.play (p r t) (p r (t+2)) (p r (t+3))
      (p (r-7) (t/2)) (p (r-1) (t/3)) t q) := by
  obtain ⟨d,large,half,third⟩ := w.coordinates a b
  apply LLR.play_holds
  simp only [ne_eq]
  rw [w.cell hr (by omega),w.cell hr (by omega),w.cell hr h,w.cell (by omega) h₂,
    w.cell (by omega) h₃,half,third,back d (by omega : t+3 ≤ w.center r)]
  grind

theorem real_row (r t q : Nat) : Holds w.env (row r t q) := by
  unfold row
  split
  · exact holds_top
  have hr : r < 56 := by omega
  have step := space hr
  have block : Blocked (w.center r) := w.cells _ _ (by omega) (by omega)
  split
  · rw [holds_pos,w.cell hr (by omega)]
    exact w.left _ _ (by omega) (by omega)
  split
  · rw [holds_neg,Bool.eq_false_iff,ne_eq,w.cell hr (by omega)]
    exact block.1
  split
  · rw [holds_neg,Bool.eq_false_iff,ne_eq,w.cell hr (by omega)]
    exact block.2
  split
  · rw [holds_pos,w.cell hr (by omega),show r = 8 by omega]
    exact w.on
  split
  · exact w.real_play hr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _
  · exact holds_top

include w in
theorem absurd : False := impossible (f := w.env) (fun _ => w.real_row _ _ _)

end Witness

end LeftTest

theorem preceding_five {x : Nat} (large : 243 ≤ x) (cells : Rectangle x 7 6)
    (left : ∀ i j, i ≤ 7 → j ≤ 6 → Z (place x i j-1)) : ¬ Z (6*x-5) :=
  fun z => LeftTest.Witness.absurd ⟨x,large,cells,left,z⟩

end IMark.Long.Neighbours23
