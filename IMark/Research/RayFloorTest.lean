import IMark.Research.RayExplicit
import IMark.Research.RaySlope

/-!
# A finite test for any proposed lower logarithmic slope

One bounded slope search decides the lower estimate with unknown
additive error. A positive result gives the explicit moving-window
bounds. A negative result gives a smaller exact slope and violations
of every proposed additive error at all sufficiently late powers.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density Direction

variable {u v p j N : Nat}

theorem lower_iff_read (g : Star u v) :
    Lower u v p ↔ (slopeThrough u v p).getD p = p := by
  constructor
  · intro h
    cases e : slopeThrough u v p with
    | none => rfl
    | some q =>
      have ⟨small,lin⟩ := (slopeThrough_iff g).mp e
      exact Nat.le_antisymm small (h.le g lin)
  intro read
  apply Direction.lower g
  intro q exactSlope
  by_cases low : q ≤ p
  · have := (slopeThrough_iff g).mpr ⟨low,exactSlope⟩
    rw [this] at read
    exact Nat.le_of_eq read.symm
  omega

/-- Only smaller slopes have to be tested. In particular a request
equal to the proved minimum is accepted without scanning any heaps. -/
def lowerTest (u v : Nat) : Nat → Bool
  | 0 => true
  | p+1 => (slopeThrough u v p).isNone

theorem lowerTest_iff (g : Star u v) : lowerTest u v p = true ↔ Lower u v p := by
  cases p with
  | zero => exact iff_of_true rfl (Direction.lower g (fun _ _ => Nat.zero_le _))
  | succ p =>
    rw [lowerTest,Option.isNone_iff_eq_none,slopeThrough_none g,lower_iff g]
    constructor
    · intro no q lin
      exact Nat.lt_of_not_ge fun low => no q low lin
    intro req q lo h
    exact Nat.not_lt_of_ge lo (req q h)

def decideLower (g : Star u v) (p : Nat) : Decidable (Lower u v p) :=
  if h : lowerTest u v p = true then isTrue ((lowerTest_iff g).mp h)
  else isFalse (fun e => h ((lowerTest_iff g).mpr e))

theorem lowerTest_explicit (g : Star u v) :
    lowerTest u v p = true ↔ ∀ j N : Nat, 3^j ≤ N →
      p*j+5*count u v 0 N ≤ 2*N+7+p*(startExponent u p+10) :=
  (lowerTest_iff g).trans (lower_iff_explicit g)

/-- Failure implies violation throughout a tail of powers of three,
even for an arbitrarily large proposed additive error. -/
theorem lowerTest_failure (g : Star u v) (bad : lowerTest u v p = false) :
    ∃ q : Nat, q < p ∧ Linear u v q ∧
      ∀ C : Nat, ∃ J, ∀ j, J ≤ j → 2*3^j+7+C < p*j+5*count u v 0 (3^j) := by
  have no : ¬ Lower u v p := by rw [← lowerTest_iff g,bad]; decide
  obtain ⟨q,lt,lin⟩ := Classical.byContradiction
    (fun h => no ((lower_iff_no_smaller g).mpr h))
  refine ⟨q,lt,lin,?_⟩
  obtain ⟨D,high⟩ := lin
  intro C
  refine ⟨C+D+1,?_⟩
  intro j late
  have small := (high j _ (Nat.le_refl _) (Nat.pow_lt_pow_right (by decide) (by omega))).1
  have eq := loss_eq g (3^j)
  have sep := Nat.mul_le_mul_right j (show q+1 ≤ p by omega)
  rw [Nat.succ_mul] at sep
  omega

end IMark.Long.OutcomeLoss
