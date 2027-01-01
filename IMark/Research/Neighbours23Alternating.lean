import IMark.Research.Neighbours23Horizontal
import IMark.Research.Neighbours23Left
import IMark.Research.ProtectedGrid

/-!
# Constraints on isolated left rows under a uniform bound

In an isolated left row, zeros at distance five on the left alternate
under doubling. On the other axis, if the rows alternate indefinitely
then neighbouring zeros give protected triangles. Thus a common
settling bound forces two adjacent right rows at bounded intervals.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)
open Tracks
open ProtectedGrid (Marked Lane)

variable {x w B i j k c : Nat}

/-- The half row has the same side, and the third row the opposite
side. The obstruction at distance ten exactly alternates the two
outcomes at distance five. -/
theorem flip (hd : 36 ∣ x) (hx : 36 ≤ x) (cell : Blocked x)
    (half : Blocked (x/2)) (third : Blocked (x/3)) (left : Z (x-1))
    (right₃ : ¬ Z (x/3-1)) :
    Z (x-5) ↔ ¬ Z (x/2-5) := by
  have top (t) (h : t+3 ≤ x) := back (x := x) (by omega) h
  have a1 := top 1 (by omega)
  have a3 := top 3 (by omega)
  have a4 := top 4 (by omega)
  have a5 := top 5 (by omega)
  have a6 := top 6 (by omega)
  have a7 := top 7 (by omega)
  have a8 := top 8 (by omega)
  have a10 := top 10 (by omega)
  have a11 := top 11 (by omega)
  have a12 := top 12 (by omega)
  have b1 := back (x := x/2) (t := 1) (by omega) (by omega)
  have c1 := back (x := x/3) (t := 1) (by omega) (by omega)
  unfold Blocked at cell half third
  simp at a1 a3 a4 a5 a6 a7 a8 a10 a11 a12 b1 c1
  grind

theorem Striped.flip (h : Striped x w B) (iso : Isolated x B)
    (hi : i+1 ≤ w) (hj : j+1 ≤ B) (on : LeftRow x (j+1)) :
    Z (place x (i+1) (j+1)-5) ↔ ¬ Z (place x i (j+1)-5) := by
  let y := place x (i+1) (j+1)
  have e₂ : y/2 = place x i (j+1) := by
    unfold y
    rw [up_two,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have e₃ : y/3 = place x (i+1) j := by
    unfold y
    rw [up_three,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have e : y = 6*place x i j := by unfold y; rw [up_two,up_three]; omega
  have d : 12 ∣ place x i j := Nat.dvd_mul_left_of_dvd h.dvd _
  have big := GrowthSquare.pos (show 0 < x by have := h.large; omega) i j
  have two : Blocked (y/2) := by rw [e₂]; exact h.cells _ _ (by omega) hj
  have three : Blocked (y/3) := by rw [e₃]; exact h.cells _ _ hi (by omega)
  have right₃ : ¬ Z (y/3-1) := by
    rw [e₃,h.same _ _ hi (by omega)]
    exact fun l => iso _ hj l on
  have law := Neighbours23.flip (x := y) (by omega) (by omega) (h.cells _ _ hi hj)
    two three ((h.same _ _ hi hj).mpr on) right₃
  rwa [e₂] at law

def Alternating (x B : Nat) : Prop :=
  ∀ j, j < B → (LeftRow x (j+1) ↔ ¬ LeftRow x j)

private def mark (x i j : Nat) : Nat :=
  if Z (place x 0 j-1) then place x i j-1 else place x i j+1

private theorem Striped.lane (h : Striped x w B) (hi : i ≤ w) (hj : j ≤ B) :
    Lane 2 3 (place x i j-1) 4 (mark x i j) := by
  have := GrowthSquare.pos (show 0 < x by have := h.large; omega) i j
  intro m lo up residue
  unfold mark at residue
  split at residue
  · rename_i z
    rw [show m = place x i j-1 by omega]
    exact (h.same _ _ hi hj).mpr z
  · rename_i z
    rw [show m = place x i j+1 by omega]
    exact (h.side hi hj).mpr z

theorem Striped.marked (h : Striped x w B) (alt : Alternating x B)
    (ki : k ≤ i) (kj : k ≤ j) (hi : i ≤ w) (hj : j ≤ B) :
    Marked 2 3 k (place x i j-1) (mark x i j) := by
  induction k generalizing i j with
  | zero => exact h.lane hi hj
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hx : 0 < x := by have := h.large; omega
        have p := GrowthSquare.pos hx (i+1) j
        have q := GrowthSquare.pos hx i (j+1)
        have e₂ := up_two x i (j+1)
        have e₃ := up_three x (i+1) j
        rw [Marked]
        refine ⟨h.lane hi hj,mark x i (j+1),mark x (i+1) j,?_,?_,?_⟩
        · rw [show (place x (i+1) (j+1)-1)/2 = place x i (j+1)-1 by omega]
          exact ih (by omega) (by omega) (by omega) hj
        · rw [show (place x (i+1) (j+1)-1)/3 = place x (i+1) j-1 by omega]
          exact ih (by omega) (by omega) hi (by omega)
        · have pair := alt j hj
          unfold LeftRow at pair
          unfold mark flank
          by_cases left : Z (place x 0 j-1)
          · have right := mt pair.mp (fun ne => ne left)
            simp only [ite_eq_left left,ite_eq_right right]
            omega
          · have right := pair.mpr left
            simp only [ite_eq_right left,ite_eq_left right]
            omega

theorem Striped.right_pair (h : Striped x w B) (iso : Isolated x B)
    (hc : PaperBound 2 3 c) (hw : k+2 ≤ w) (hb : k+2 ≤ B) (far : c+44 ≤ 4*2^k) :
    ∃ j, j < B ∧ ¬ LeftRow x j ∧ ¬ LeftRow x (j+1) := by
  apply Classical.byContradiction
  intro no
  have alt : Alternating x B := by
    intro j hj
    exact ⟨fun next left => iso j hj left next,
      fun off => Classical.byContradiction fun bad => no ⟨j,hj,off,bad⟩⟩
  have m := h.marked alt (Nat.le_refl (k+2)) (Nat.le_refl (k+2)) hw hb
  exact Nat.not_le_of_lt (m.bound (.inr ⟨rfl,rfl⟩) hc) far

end IMark.Long.Neighbours23
