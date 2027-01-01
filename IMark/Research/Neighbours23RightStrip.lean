import IMark.Research.Neighbours23Right

/-!
# A common horizontal strip for the first 41 negative offsets

A change on any row must already occur on the bottom row, at the
very same horizontal address. Taking twice the required width suffices,
independently of the height. On arbitrarily deep right patches the
positive side simultaneously agrees with the actual opening.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three)

variable {x i j w h k L a b : Nat}

def RightGrid (x w h : Nat) : Prop :=
  ∀ i j, i ≤ w → j ≤ h → BackFive (place x i j)

def Flat (x w h n : Nat) : Prop :=
  ∀ i j, i ≤ w → j ≤ h → ∀ t, 1 ≤ t → t ≤ n →
    (Z (place x i j-t) ↔ Z (place x 0 j-t))

theorem shift_smooth (x i j a b : Nat) : place (place x i j) a b = place x (i+a) (j+b) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem le_smooth (x i j : Nat) : x ≤ place x i j :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The local rule may be read at any valid interior address. -/
theorem RightGrid.read (grid : RightGrid x w h) (hx : 56 ≤ x)
    (hi : i+5 ≤ w) (hj : j+4 ≤ h) : RightTest.Good (place x i j) := by
  apply RightTest.local_rule (Nat.le_trans hx (le_smooth x i j))
  intro a b ha hb
  rw [shift_smooth]
  exact grid _ _ (by omega) (by omega)

private theorem horizontal (P : Nat → Nat → Prop)
    (mono : ∀ i j, i < 2*w → j ≤ h → P i j → P (i+1) j)
    (back : ∀ i j, i < 2*w → j < h → ¬ P i (j+1) → P (i+1) (j+1) →
      ¬ P i j ∧ P (i+1) j) :
    ∃ a, a+w ≤ 2*w ∧ ∀ j, j ≤ h → ∀ i, i ≤ w → (P (a+i) j ↔ P a j) := by
  have forward {i b : Nat} (le : i ≤ b) (hi : b ≤ 2*w) (p : P i 0) : P b 0 := by
    induction b with
    | zero => rwa [show i = 0 by omega] at p
    | succ b ih =>
      by_cases e : i = b+1
      · rwa [e] at p
      exact mono b 0 (by omega) (by omega) (ih (by omega) (by omega))
  have base : ∃ a, a+w ≤ 2*w ∧ ∀ i, i ≤ w → (P (a+i) 0 ↔ P a 0) := by
    by_cases on : P w 0
    · exact ⟨w,by omega,fun i hi => iff_of_true (forward (by omega) (by omega) on) on⟩
    · exact ⟨0,by omega,fun i hi => iff_of_false
        (fun p => on (forward (by omega) (by omega) p))
        (fun p => on (forward (by omega) (by omega) p))⟩
  obtain ⟨a,room,flat⟩ := base
  refine ⟨a,room,?_⟩
  have edge (j : Nat) (hj : j ≤ h) (i : Nat) (hi : i < w) :
      P (a+i+1) j ↔ P (a+i) j := by
    induction j with
    | zero => exact (flat (i+1) hi).trans (flat i (by omega)).symm
    | succ j ih =>
      refine ⟨?_,mono _ _ (by omega) hj⟩
      intro yes
      apply Classical.byContradiction
      intro no
      obtain ⟨n,p⟩ := back (a+i) j (by omega) hj no yes
      exact n ((ih (by omega)).mp p)
  intro j hj i hi
  induction i with
  | zero => rw [Nat.add_zero]
  | succ i ih => exact (edge j hj i hi).trans (ih (by omega))

/-- At index a+4 the first forty offsets are fixed by a common
table. Only the 41st needs the monotone-strip argument. -/
theorem RightGrid.strip (grid : RightGrid x (2*w+5) (h+4)) (hx : 56 ≤ x) :
    ∃ a, a+w ≤ 2*w ∧ Flat (place x (a+4) 4) w h 41 := by
  let P (i j : Nat) := Fork (place x (i+4) (j+4))
  have rule (i j : Nat) (hi : i ≤ 2*w) (hj : j ≤ h) := grid.read hx
    (i := i) (j := j) (by omega) (by omega)
  have mono (i j : Nat) (hi : i < 2*w) (hj : j ≤ h) : P i j → P (i+1) j := by
    have f := (rule i j (by omega) hj).2.1
    rw [shift_smooth,shift_smooth] at f
    exact f
  have back (i j : Nat) (hi : i < 2*w) (hj : j < h) :
      ¬ P i (j+1) → P (i+1) (j+1) → ¬ P i j ∧ P (i+1) j := by
    have f := (rule i (j+1) (by omega) hj).2.2
    simp only [shift_smooth,show j+1+4 = j+4+1 by omega,show j+1+3 = j+4 by omega] at f
    exact f
  obtain ⟨a,room,eq⟩ := horizontal P mono back
  refine ⟨a,room,?_⟩
  intro i j hi hj t ht bound
  rw [shift_smooth,shift_smooth,show a+4+i = a+i+4 by omega, Nat.add_zero, Nat.add_comm 4 j]
  by_cases last : t = 41
  · subst t
    exact eq j hj i hi
  have left := (rule (a+i) j (by omega) hj).1
  have right := (rule a j (by omega) hj).1
  rw [shift_smooth] at left right
  exact (left t ht (by omega)).trans (right t ht (by omega)).symm

theorem Copies.back_grid (c : Copies x (k+3) 2) (hx : 0 < x) :
    RightGrid (place x 3 3) k k := by
  intro i j hi hj
  have small : Copies (place x i j) 3 2 := by
    intro a b ha hb
    rw [shift_smooth]
    exact c _ _ (by omega) (by omega)
  have p := (small.patch (GrowthSquare.pos hx i j)).back_five
  rw [shift_smooth,Nat.add_comm i 3,Nat.add_comm j 3] at p
  rwa [shift_smooth]

theorem Deep.flat (deep : Deep true) (N w h L : Nat) :
    ∃ y, N < y ∧ Flat y w h 41 ∧
      ∀ i j, i ≤ w → j ≤ h → Same (place y i j) 0 L := by
  let k := 2*w+h+5
  obtain ⟨x,large,_,copies⟩ := deep.copies true (N+56) (k+3) (L+2)
  have grid := (copies.trim (M := 2) (by omega)).back_grid (by omega)
  have small : RightGrid (place x 3 3) (2*w+5) (h+4) :=
    fun i j hi hj => grid i j (by unfold k; omega) (by unfold k; omega)
  obtain ⟨a,room,same⟩ := small.strip (Nat.le_trans (by omega : 56 ≤ x) (le_smooth _ _ _))
  refine ⟨place (place x 3 3) (a+4) 4,?_,same,?_⟩
  · exact Nat.lt_of_lt_of_le (by omega : N < x)
      (Nat.le_trans (le_smooth _ _ _) (le_smooth _ _ _))
  intro i j hi hj
  rw [shift_smooth,shift_smooth]
  exact (copies _ _ (by unfold k; omega) (by unfold k; omega)).trim (by omega)

end IMark.Long.Neighbours23
