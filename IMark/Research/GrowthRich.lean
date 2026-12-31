import IMark.Research.GrowthComplexity
import IMark.Research.GrowthStars

/-!
# Outcome labels versus full values in the starred games

Failure of pointwise convergence would force automatic outcome labels
in base three and its powers, but no automatic full values in any
base. Conversely, even an automaton separating values 1 and 2 only
on the multiples of five forces a positive lower density of losing
centres and hence pointwise convergence.
-/

namespace IMark.Long.Stars

open Rank RayAutomatic Complexity GrowthBits
open IMark.Ternary (LowerDensity)

variable {u v b i j : Nat} {f : Nat → Nat}

/-- Positive lower density of the losing centres implies that there
are arbitrarily large losing centres and hence pointwise convergence. -/
theorem pointwise_of_density (g : Star u v)
    (dense : LowerDensity (fun n => value u v (5*n) = 0)) : Pointwise u v :=
  Classical.byContradiction fun h => ((failure_iff_automatic_sparse g).mp h).2 dense

/-- Recognizing 1 versus 2 on the centres is already enough. -/
theorem density_of_separator (g : Star u v) (hb : 1 < b) (aut : Automatic b f)
    (diff : i ≠ j) (one : ∀ n, value u v (5*n) = 1 → f (5*n) = i)
    (two : ∀ n, value u v (5*n) = 2 → f (5*n) = j) :
    LowerDensity (fun n => value u v (5*n) = 0) :=
  Classical.byContradiction fun h => separate_12 (star_copies g h) diff one two hb aut

/-- A necessary condition for automaticity of the full value word
in any integer base, including powers of three. -/
theorem automatic_full (g : Star u v) (hb : 1 < b) (aut : Automatic b (value u v)) :
    LowerDensity (fun n => value u v (5*n) = 0) ∧ Pointwise u v := by
  have dense := density_of_separator g hb aut (by decide : 1 ≠ 2)
    (fun _ h => h) (fun _ h => h)
  exact ⟨dense,pointwise_of_density g dense⟩

/-- A strict separation of the two output alphabets, conditional
on failure of pointwise convergence. -/
theorem failure_complexity (g : Star u v) (fail : ¬ Pointwise u v) :
    (∀ L, L^2 ≤ 540^2 * factorCount u v L) ∧
    ∀ b, 1 < b → ¬ Automatic b (value u v) ∧
      (Automatic b (labels u v) ↔ ∃ k, b = 3^k) := by
  have sparse := ((failure_iff_automatic_sparse g).mp fail).2
  exact ⟨quadratic_of_sparse g sparse,fun _ hb =>
    ⟨not_automatic_of_sparse_centers g sparse hb,star_automatic g fail hb⟩⟩

end IMark.Long.Stars
