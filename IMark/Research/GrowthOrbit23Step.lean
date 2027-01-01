import IMark.Research.GrowthOrbit23Local

/-!
# A path can be divided by two away from its ends

In the mixed case a step may take a centre n to 3n/2 or 3n/4.
Three steps suffice to force the three marked samples at n/2.
In the fixed case each step takes n to 3n/2. Five steps suffice
to force the two samples at n/2.
-/

namespace IMark.Long.GrowthOrbit23

open Local

def Allowed (fixed : Bool) (m n : Nat) :=
  2*n = 3*m ∨ (fixed = false ∧ 4*n = 3*m)

def Sample (fixed : Bool) (n : Nat) := if fixed then Pair n else Marked n

def lag (fixed : Bool) : Nat := if fixed then 5 else 3

variable {x N j : Nat} {f : Nat → Nat} {fixed : Bool}

private theorem mixed (hx : 96 ≤ x) (a : f 0 = 15552*x)
    (steps : ∀ j, j < 3 → Allowed false (f j) (f (j+1)))
    (obs : ∀ j, j ≤ 3 → Marked (f j)) : Marked (7776*x) := by
  have h₀ : Marked (center x 71) := by
    rw [show center x 71 = f 0 by change 15552*x = f 0; omega]
    exact obs 0 (by decide)
  have s₁ := steps 0 (by decide)
  have s₂ := steps 1 (by decide)
  have s₃ := steps 2 (by decide)
  simp only [Allowed,true_and,Nat.reduceAdd] at s₁ s₂ s₃
  rcases s₁ with e|e
  · have h₁ : Marked (center x 61) := by
      rw [show center x 61 = f 1 by change 23328*x = f 1; omega]
      exact obs 1 (by decide)
    rcases s₂ with g|g
    · have h₂ : Marked (center x 51) := by
        rw [show center x 51 = f 2 by change 34992*x = f 2; omega]
        exact obs 2 (by decide)
      rcases s₃ with p|p
      · have h₃ : Marked (center x 41) := by
          rw [show center x 41 = f 3 by change 52488*x = f 3; omega]
          exact obs 3 (by decide)
        apply marked_transfer hx (by decide : 2 < 4)
        simp [rows]
        exact ⟨h₀,h₁,h₂,h₃⟩
      · have h₃ : Marked (center x 30) := by
          rw [show center x 30 = f 3 by change 26244*x = f 3; omega]
          exact obs 3 (by decide)
        apply marked_transfer hx (by decide : 3 < 4)
        simp [rows]
        exact ⟨h₀,h₁,h₂,h₃⟩
    · have h₂ : Marked (center x 40) := by
        rw [show center x 40 = f 2 by change 17496*x = f 2; omega]
        exact obs 2 (by decide)
      apply marked_transfer hx (by decide : 1 < 4)
      simp [rows]
      exact ⟨h₀,h₁,h₂⟩
  · have h₁ : Marked (center x 50) := by
      rw [show center x 50 = f 1 by change 11664*x = f 1; omega]
      exact obs 1 (by decide)
    apply marked_transfer hx (by decide : 0 < 4)
    simp [rows]
    exact ⟨h₀,h₁⟩

private theorem straight (hx : 96 ≤ x) (a : f 0 = 15552*x)
    (steps : ∀ j, j < 5 → Allowed true (f j) (f (j+1)))
    (obs : ∀ j, j ≤ 5 → Pair (f j)) : Pair (7776*x) := by
  have s₁ := steps 0 (by decide)
  have s₂ := steps 1 (by decide)
  have s₃ := steps 2 (by decide)
  have s₄ := steps 3 (by decide)
  have s₅ := steps 4 (by decide)
  simp [Allowed] at s₁ s₂ s₃ s₄ s₅
  apply pair_transfer hx
  intro r h
  simp [rows] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show center x 71 = f 0 by change 15552*x = f 0; omega]
    exact obs 0 (by decide)
  · rw [show center x 61 = f 1 by change 23328*x = f 1; omega]
    exact obs 1 (by decide)
  · rw [show center x 51 = f 2 by change 34992*x = f 2; omega]
    exact obs 2 (by decide)
  · rw [show center x 41 = f 3 by change 52488*x = f 3; omega]
    exact obs 3 (by decide)
  · rw [show center x 31 = f 4 by change 78732*x = f 4; omega]
    exact obs 4 (by decide)
  rw [show center x 21 = f 5 by change 118098*x = f 5; omega]
  exact obs 5 (by decide)

/-- At a suitably divisible starting point, the observations on a
short path force the same observations at half the first centre. -/
theorem interpolate (hx : 96 ≤ x) (a : f 0 = 15552*x)
    (steps : ∀ j, j < lag fixed → Allowed fixed (f j) (f (j+1)))
    (obs : ∀ j, j ≤ lag fixed → Sample fixed (f j)) : Sample fixed (7776*x) := by
  cases fixed
  · exact mixed hx a steps obs
  exact straight hx a steps obs

end IMark.Long.GrowthOrbit23
