import IMark.Research.SparseRay14Results
import IMark.Research.SparseRayResults
import IMark.Research.SparseFull14
import IMark.Research.SparseFull23

/-!
# Necessary uniform bounds and exact fixed-start times

The time is the first offset from which all legal guesses agree on
every numerical value. See `Sparse.Numerical` for the more precise
last value as a function of the final guessed value. No existence of
a uniform convergence bound is assumed in the fixed-start results.
-/

namespace IMark.Long.Stars

open Sparse

variable {c : Nat}

theorem necessary14 (h : PaperBound 1 4 c) : 3694354 ≤ c :=
  ray_strong_lower14 c h

theorem necessary23 (h : PaperBound 2 3 c) : 3926109 ≤ c :=
  triple_strong_lower23 c h

theorem exact_full_times (c : Nat) :
    (FullBound 1 4 rayStart14 c ↔ 3694354 ≤ c) ∧
    (FullBound 2 3 rayStart c ↔ 3149508 ≤ c) ∧
    (FullBound 2 3 tripleStart c ↔ 3926109 ≤ c) :=
  ⟨ray_exact_full14 c, ray_exact_full23 c, triple_exact_full23 c⟩

theorem last_values :
    Numerical 1 4 rayStart14 3694354 1 3 ∧
    Numerical 2 3 rayStart 3149508 3 1 ∧
    Numerical 2 3 tripleStart 3926109 2 3 :=
  ⟨ray_numerical14, ray_numerical_full23, triple_numerical_full23⟩

end IMark.Long.Stars
