import IMark.Research.Neighbours23Reduce
import IMark.Research.TwoWindows

/-!
# Identical right words at a heap and its double

When left rows are isolated, the first three positive offsets no
longer depend on the centre outcome. The whole horizontal row then
has a common right word of exponentially growing length. Among any
three consecutive centres in that row some adjacent pair differs.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)
open Tracks TwoWindows

variable {x w B i j k y : Nat}

private theorem Striped.side (h : Striped x w B) (hi : i ≤ w) (hj : j ≤ B) :
    Z (place x i j+1) ↔ ¬ LeftRow x j := by
  have e := h.cells i j hi hj
  have d : 6 ∣ place x i j := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans (by decide) h.dvd) _
  have pos := GrowthSquare.pos (show 0 < x by have := h.large; omega) i j
  rw [e.side d (Nat.le_of_dvd pos d),h.same _ _ hi hj]
  rfl

private theorem Striped.seed (h : Striped x w B) (isolated : Isolated x B)
    (hi : i+1 ≤ w) (hj : j+1 ≤ B) :
    ¬ Z (place x (i+1) (j+1)+2) ∧ ¬ Z (place x (i+1) (j+1)+3) := by
  have hx : 0 < x := by have := h.large; omega
  have pos := GrowthSquare.pos hx (i+1) (j+1)
  by_cases on : LeftRow x (j+1)
  · have z := (h.same _ _ hi hj).mpr on
    have e : ¬ LeftRow x j := fun e => isolated j hj e on
    constructor
    · rw [show place x (i+1) (j+1)+2 = place x (i+1) (j+1)-1+3 by omega]
      exact add_v_ne (by decide) z
    · rw [up_three,show 3*place x (i+1) j+3 = 3*(place x (i+1) j+1) by omega]
      exact fun q => quotient_ne (.inr rfl) (by omega) q ((h.side hi (by omega : j ≤ B)).mpr e)
  · constructor
    · rw [up_two,show 2*place x i (j+1)+2 = 2*(place x i (j+1)+1) by omega]
      exact fun q => quotient_ne (.inl rfl) (by omega) q
        ((h.side (by omega : i ≤ w) hj).mpr on)
    · exact add_u_ne (by decide) ((h.side hi hj).mpr on)

private theorem Striped.start (h : Striped x w B) (iso : Isolated x B)
    (hi : i+2 ≤ w) (hj : j+1 ≤ B) :
    Same (place x (i+1) (j+1)) (place x (i+2) (j+1)) 4 := by
  have le : i+1 ≤ w := by omega
  obtain ⟨a,b⟩ := h.seed iso le hj
  obtain ⟨c,d⟩ := h.seed iso hi hj
  intro t ht small
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl
  · exact (h.side le hj).trans (h.side hi hj).symm
  · exact iff_of_false a c
  · exact iff_of_false b d

/-- The centres themselves may differ. -/
theorem Striped.horizontal (h : Striped x w B) (iso : Isolated x B)
    (ki : k ≤ i) (kj : k ≤ j) (hi : i+2 ≤ w) (hj : j+1 ≤ B) :
    Same (place x (i+1) (j+1)) (place x (i+2) (j+1)) (4*2^k) := by
  induction k generalizing i j with
  | zero => exact h.start iso hi hj
  | succ k ih =>
    have hx : 0 < x := by have := h.large; omega
    rw [Nat.pow_succ,show 4*(2^k*2) = 2*(4*2^k) by omega]
    apply Same.double (GrowthSquare.aligned hx i j).1 (GrowthSquare.aligned hx (i+1) j).1
      (h.start iso hi hj)
    · cases i with
      | zero => omega
      | succ i =>
        rw [up_two x (i+1),up_two x (i+1+1),
          Nat.mul_div_cancel_left _ (by decide : 0 < 2),
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        exact ih (by omega) (by omega) (by omega) hj
    · cases j with
      | zero => omega
      | succ j =>
        rw [up_three,up_three x (i+2),
          Nat.mul_div_cancel_left _ (by decide : 0 < 3),
          Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
        exact ih (by omega) (by omega) hi (by omega)

private theorem change (hy : 0 < y) (hd : 3 ∣ y) (h₂ : Blocked (2*y)) (h₄ : Blocked (4*y)) :
    ¬ (Z y ↔ Z (2*y)) ∨ ¬ (Z (2*y) ↔ Z (4*y)) := by
  by_cases a : Z y ↔ Z (2*y)
  · right
    intro b
    have z₁ : ¬ Z y := fun z => quotient_ne (.inl rfl) hy (a.mp z) z
    have z₂ : ¬ Z (2*y) := fun z => z₁ (a.mpr z)
    have z₄ : ¬ Z (4*y) := fun z => z₂ (b.mpr z)
    have t₂ : Z (2*y/3) := by
      apply Classical.byContradiction
      intro no
      exact z₂ ((zero_rule (by omega)).mpr ⟨h₂.2,h₂.1,fun _ => by rwa
        [Nat.mul_div_cancel_left _ (by decide : 0 < 2)],fun _ => no⟩)
    have t₄ : Z (4*y/3) := by
      apply Classical.byContradiction
      intro no
      exact z₄ ((zero_rule (by omega)).mpr ⟨h₄.2,h₄.1,fun _ => by rwa
        [show 4*y/2 = 2*y by omega],fun _ => no⟩)
    rw [show 4*y/3 = 2*(2*y/3) by omega] at t₄
    exact quotient_ne (.inl rfl) (by omega) t₄ t₂
  · exact .inl a

theorem Striped.twins (h : Striped x w B) (iso : Isolated x B)
    (hw : k+3 ≤ w) (hb : k+1 ≤ B) :
    ∃ y, 0 < y ∧ 6^k ∣ y ∧ Twins Z y (2*y) (4*2^k) := by
  let y := place x (k+1) (k+1)
  have hx : 0 < x := by have := h.large; omega
  have pos := GrowthSquare.pos hx (k+1) (k+1)
  have six := (GrowthSquare.aligned hx k k).1
  have dvd : 6^k ∣ y := by
    unfold y place
    rw [← Nat.mul_pow]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (by omega)) _
  have a : place x (k+2) (k+1) = 2*y := up_two _ _ _
  have b : place x (k+3) (k+1) = 4*y := by rw [up_two,a]; omega
  have two := h.cells (k+2) (k+1) (by omega) hb
  have four := h.cells (k+3) (k+1) hw hb
  rw [a] at two
  rw [b] at four
  rcases change (y := y) pos (Nat.dvd_trans (by decide) six) two four with d|d
  · have eq := h.horizontal iso (Nat.le_refl k) (Nat.le_refl k) (by omega) hb
    rw [a] at eq
    exact ⟨y,pos,dvd,d,eq⟩
  · have eq := h.horizontal iso (by omega : k ≤ k+1) (Nat.le_refl k) hw hb
    rw [a,b] at eq
    rw [show 4*y = 2*(2*y) by omega] at eq d
    exact ⟨2*y,Nat.mul_pos (by decide) pos,Nat.dvd_mul_left_of_dvd dvd _,d,eq⟩

end IMark.Long.Neighbours23
