import IMark.Research.Neighbours23Mixed

/-!
# A strip with one side per row

An aligned rectangle on which the two subtraction options are never
zeros can be thinned to one with a single side on each horizontal row.
The horizontal cost is linear in the number of rows. No bound on
convergence time or on the lengths of central runs is required.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)

variable {x A B w : Nat}

private theorem pull {P : Nat → Prop} {a b : Nat}
    (step : ∀ i, i < A → P (i+1) → P i)
    (le : a ≤ b) (hi : b ≤ A) (q : P b) : P a := by
  induction b with
  | zero => rwa [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b+1
    · rwa [e]
    exact ih (by omega) (by omega) (step b (by omega) q)

/-- Each monotone row can change in at most one of the B+1 blocks. -/
theorem constant_strip (P : Nat → Nat → Prop) (B w : Nat)
    (step : ∀ j, j < B → ∀ i, i < (B+1)*w → P (i+1) j → P i j) :
    ∃ a, a+w ≤ (B+1)*w ∧ ∀ j, j < B → ∀ i, i ≤ w → (P (a+i) j ↔ P a j) := by
  apply Classical.byContradiction
  intro no
  have change (i : Nat) (hi : i < B+1) :
      ∃ j, j < B ∧ P (i*w) j ∧ ¬ P ((i+1)*w) j := by
    have upper := Nat.mul_le_mul_right w hi
    rw [Nat.succ_mul i] at upper
    apply Classical.byContradiction
    intro flat
    apply no
    refine ⟨i*w,upper,?_⟩
    intro j hj m hm
    have mono := step j hj
    refine ⟨pull (P := fun a => P a j) mono (by omega) (by omega),?_⟩
    intro h
    apply pull (P := fun a => P a j) mono (b := i*w+w) (by omega) upper
    exact Classical.byContradiction fun e => flat ⟨j,hj,h,by rwa [Nat.succ_mul]⟩
  let f (i : Nat) := if h : i < B+1 then Classical.choose (change i h) else 0
  have spec (i : Nat) (hi : i < B+1) :
      f i < B ∧ P (i*w) (f i) ∧ ¬ P ((i+1)*w) (f i) := by
    rw [show f i = Classical.choose (change i hi) by simp [f,hi]]
    exact Classical.choose_spec (change i hi)
  have nd : ((List.range (B+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    intro e
    obtain ⟨a,_,off⟩ := spec i hi
    have on := (spec j hj).2.1
    rw [← e] at on
    exact off (pull (P := fun t => P t (f i)) (step _ a)
      (Nat.mul_le_mul_right w ij) (Nat.mul_le_mul_right w (by omega)) on)
  have sub : (List.range (B+1)).map f ⊆ List.range B := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr (spec _ (List.mem_range.mp hi)).1
  have := List.Nodup.length_le_of_subset nd sub
  simp at this
  omega

def Rectangle (x A B : Nat) : Prop :=
  ∀ i j, i ≤ A → j ≤ B → Blocked (place x i j)

structure Striped (x w B : Nat) : Prop where
  large : 24 ≤ x
  dvd : 12 ∣ x
  cells : Rectangle x w B
  same : ∀ i j, i ≤ w → j ≤ B →
    (Z (place x i j-1) ↔ Z (place x 0 j-1))

private theorem large_place (hx : 0 < x) (i j : Nat) :
    12 ∣ place x (i+2) (j+2) ∧ 24 ≤ place x (i+2) (j+2) := by
  have := GrowthSquare.pos hx i j
  rw [up_two,up_two,up_three,up_three]
  omega

private theorem shift_place (x a i j : Nat) :
    place (place x (a+2) 2) i j = place x (a+i+2) (j+2) := by
  unfold place
  rw [show a+i+2 = i+(a+2) by omega,Nat.pow_add 2 i (a+2),Nat.pow_add 3 j 2]
  ac_rfl

/-- B+1 rows cost B+2 test blocks of width w. Two spare layers
provide divisibility and room for the left-side argument. -/
theorem Rectangle.strip (hx : 0 < x) (h : Rectangle x ((B+2)*w+2) (B+2)) :
    ∃ y, Striped y w B := by
  let P (i j : Nat) := Z (place x (i+2) (j+2)-1)
  have step (j : Nat) (hj : j < B+1) (i : Nat) (hi : i < (B+2)*w) :
      P (i+1) j → P i j := by
    have top := h (i+1+2) (j+2) (by omega) (by omega)
    have half := h (i+2) (j+2) (by omega) (by omega)
    have third := h (i+1+2) (j+1) (by omega) (by omega)
    obtain ⟨hd,hl⟩ := large_place hx (i+1) j
    have e₂ : place x (i+1+2) (j+2) / 2 = place x (i+2) (j+2) := by
      rw [up_two,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have e₃ : place x (i+1+2) (j+2) / 3 = place x (i+1+2) (j+1) := by
      rw [up_three,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    have law := left_half hd hl top.1 (by rwa [e₂]) (by rw [e₃]; exact third.2)
    rw [e₂] at law
    exact law
  obtain ⟨a,room,fixed⟩ := constant_strip P (B+1) w step
  change a+w ≤ (B+2)*w at room
  obtain ⟨dvd,big⟩ := large_place hx a 0
  refine ⟨place x (a+2) 2,big,dvd,?_,?_⟩
  · intro i j hi hj
    rw [shift_place]
    exact h _ _ (by omega) (by omega)
  · intro i j hi hj
    rw [shift_place,shift_place,Nat.add_zero]
    exact fixed j (by omega) i hi

end IMark.Long.Neighbours23
