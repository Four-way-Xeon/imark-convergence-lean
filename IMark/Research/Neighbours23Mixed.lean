import IMark.Research.Neighbours23Square

/-!
# Mixed sides in the (2,3) quotient grid

If neither subtraction from a centre leads to a zero, exactly one of
its two neighbours is a zero. This test is weaker than prescribing the
same side on every row. In the interior of a grid of such centres, a
left hit must persist on taking a half.
-/

namespace IMark.Long.Neighbours23

open Tracks

variable {x t : Nat}

def Blocked (x : Nat) : Prop := ¬ Z (x-2) ∧ ¬ Z (x-3)

theorem Blocked.side (p : Blocked x) (hd : 6 ∣ x) (hx : 6 ≤ x) :
    Z (x+1) ↔ ¬ Z (x-1) := by
  rw [zero_rule (by omega),show x+1-3 = x-2 by omega,show x+1-2 = x-1 by omega]
  simp [p.1,show ¬ 2 ∣ x+1 by omega,show ¬ 3 ∣ x+1 by omega]

/-- A backwards coordinate system for finite tests at an exact centre. -/
theorem back (hd : 6 ∣ x) (ht : t+3 ≤ x) :
    Z (x-t) ↔ ¬ Z (x-(t+3)) ∧ ¬ Z (x-(t+2)) ∧
      (2 ∣ t → ¬ Z (x/2-t/2)) ∧ (3 ∣ t → ¬ Z (x/3-t/3)) := by
  rw [zero_rule (by omega),show x-t-3 = x-(t+3) by omega,show x-t-2 = x-(t+2) by omega,
    show (2 ∣ x-t) = (2 ∣ t) by apply propext; omega,
    show (3 ∣ x-t) = (3 ∣ t) by apply propext; omega]
  by_cases a : 2 ∣ t
  · rw [show (x-t)/2 = x/2-t/2 by omega]
    by_cases b : 3 ∣ t
    · rw [show (x-t)/3 = x/3-t/3 by omega]
    · simp [b]
  · by_cases b : 3 ∣ t
    · rw [show (x-t)/3 = x/3-t/3 by omega]
      simp [a]
    · simp [a,b]

/-- Suppose the left zero is lost at the half. Offsets −5 and −6
must then be zeros upstairs, forcing −10 and −11. At the half, −4
and −8 must be zeros. The latter blocks −16 upstairs and leaves −14
without any blocker, contrary to the zero at −11. -/
theorem left_half (hd : 12 ∣ x) (hx : 24 ≤ x)
    (p : ¬ Z (x-2)) (half : Blocked (x/2)) (third : ¬ Z (x/3-3))
    (left : Z (x-1)) : Z (x/2-1) := by
  have top (t) (h : t+3 ≤ x) := back (x := x) (by omega) h
  have low (t) (h : t+3 ≤ x/2) := back (x := x/2) (by omega) h
  have a1 := top 1 (by omega)
  have a2 := top 2 (by omega)
  have a4 := top 4 (by omega)
  have a5 := top 5 (by omega)
  have a6 := top 6 (by omega)
  have a7 := top 7 (by omega)
  have a9 := top 9 (by omega)
  have a10 := top 10 (by omega)
  have a11 := top 11 (by omega)
  have a13 := top 13 (by omega)
  have a14 := top 14 (by omega)
  have a15 := top 15 (by omega)
  have a16 := top 16 (by omega)
  have b1 := low 1 (by omega)
  have b4 := low 4 (by omega)
  have b5 := low 5 (by omega)
  unfold Blocked at half
  simp at a1 a2 a4 a5 a6 a7 a9 a10 a11 a13 a14 a15 a16 b1 b4 b5
  grind

end IMark.Long.Neighbours23
