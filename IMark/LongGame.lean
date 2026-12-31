import IMark.Game

/-!
# Two subtractions u < v with exact divisors 2 and 3

A common model for the two starred rows of Table 1. This file gives
the definitions and the lower-bound principle. See `IMark.Stars` for
the synchronization tests and the results on the actual outcomes.
-/

namespace IMark.Long

variable {u v a x q i m c b : Nat} {f g : Nat → Nat}

/-- The legal followers of a heap. -/
def moves (u v m : Nat) : List Nat :=
  let rest := IMark.moves u [2, 3] m
  if 0 < v ∧ v ≤ m then (m - v) :: rest else rest

theorem smaller (h : q ∈ moves u v m) : q < m := by
  simp only [moves] at h
  split at h
  · rcases List.mem_cons.mp h with he | h'
    · omega
    · exact move_lt h'
  · exact move_lt h

/-- The full, untruncated game value. -/
def value (u v m : Nat) : Nat :=
  mex ((moves u v m).attach.map fun q => value u v q.val)
termination_by m
decreasing_by exact smaller q.property

theorem value_eq (u v m : Nat) :
    value u v m = mex ((moves u v m).map (value u v)) := by
  rw [value]
  simp

def divValues (u v m : Nat) : List Nat :=
  (divisions [2,3] m).map (value u v)

def Follows (u v a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a + v ≤ m →
    f m = mex (f (m - v) :: f (m - u) :: divValues u v m)

def Legal (u v a : Nat) (f : Nat → Nat) : Prop :=
  Follows u v a f ∧ ∀ m, a ≤ m → m < a + v → f m ≤ (moves u v m).length

def PaperBound (u v c : Nat) : Prop :=
  v ≤ c ∧ ∀ a f g, Legal u v a f → Legal u v a g →
    ∀ m, a + c ≤ m → m < a + c + v → f m = g m

theorem real_follows (hu : 0 < u) (hv : u < v) (a : Nat) :
    Follows u v a (value u v) := by
  intro m hm
  rw [value_eq u v m]
  simp [moves, IMark.moves, hu, show u ≤ m by omega, show 0 < v by omega,
    show v ≤ m by omega, divValues]

theorem PaperBound.tail (h : PaperBound u v c) (hu : 0 < u) (hv : u < v)
    (hf : Legal u v a f) (hg : Legal u v a g) (hm : a + c ≤ m) : f m = g m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hwin : m < a + c + v
    · exact h.2 _ _ _ hf hg _ hm hwin
    rw [hf.1 m (by omega), hg.1 m (by omega), ih (m-v) (by omega) (by omega),
      ih (m-u) (by omega) (by omega)]

def guess (u v a b m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a + v ≤ m then
    mex (guess u v a b (m - v) :: guess u v a b (m - u) :: divValues u v m)
  else b
termination_by m

theorem guess_legal (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hb : b ≤ 1) :
    Legal u v a (guess u v a b) := by
  constructor
  · intro m hm
    rw [guess, ite_eq_left ⟨hu, hv, hm⟩]
  · intro m hm htop
    rw [guess, ite_eq_right (by omega)]
    simp only [moves, ite_eq_left (show 0 < v ∧ v ≤ m by omega), List.length_cons]
    omega

theorem difference (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hz : guess u v a 0 (a + i) = 0) (hn : guess u v a 1 (a + i) ≠ 0)
    (h : PaperBound u v c) : i + 1 ≤ c := by
  by_cases hc : c ≤ i
  · have he := h.tail hu hv (guess_legal hu hv ha (by decide : 0 ≤ 1))
      (guess_legal hu hv ha (by decide : 1 ≤ 1)) (m := a + i) (by omega)
    exact False.elim (hn (he.symm.trans hz))
  omega

end IMark.Long
