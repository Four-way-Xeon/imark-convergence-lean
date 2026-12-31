import IMark.Sharp
import IMark.PairSharp
import IMark.TwoDivisors
import IMark.Size
import IMark.Negative
import IMark.Starred
import IMark.Research

/-! Entry point. The order of the finite bounds follows Table 1
of Nivasch–Rubinstein, arXiv:2503.23196. -/

namespace IMark

/-- All eleven finite, unstarred experimental bounds are optimal.
For subtraction by 1 or 2 we use legal seeds for the upper bound as well. -/
theorem table_one :
    Sharp 1 [2, 3] 10 ∧
    Sharp 1 [2, 4] 5 ∧
    Sharp 1 [2, 5] 10 ∧
    Sharp 1 [3, 4] 14 ∧
    Sharp 1 [3, 5] 13 ∧
    Sharp 1 [4, 5] 18 ∧
    Sharp 2 [2, 3] 14 ∧
    Sharp 2 [3, 4] 18 ∧
    Sharp 3 [2, 3] 24 ∧
    (Pair.PaperBound 21 ∧ ∀ k, Pair.PaperBound k → 21 ≤ k) ∧
    Sharp 1 [2, 3, 5] 12 :=
  ⟨sharp23, sharp24, sharp25, sharp34, sharp35, sharp45,
   sharp2_23, sharp2_34, sharp3_23, Pair.sharp, sharp235⟩

/-- The short-window evaluator for the three-divisor game in Table 1. -/
theorem fast235 (n : Nat) : Fast.eval 1 [2, 3, 5] 12 n = grundy 1 [2, 3, 5] n :=
  Fast.eval_correct (by decide) sharp235.1 n

/-- The remaining four rows. Two are known negative cases. For the
two unbounded-looking experimental records this gives lower bounds,
without asserting whether a finite uniform bound exists. -/
theorem other_rows :
    (∀ c, ¬ PaperBound 2 [2,4] c) ∧ (∀ c, ¬ Long.PaperBound 1 3 c) ∧
    (∀ c, Long.PaperBound 1 4 c → 27356 ≤ c) ∧
    (∀ c, Long.PaperBound 2 3 c → 26872 ≤ c) :=
  ⟨no2_24, Long.no13, Long.lower14, Long.lower23⟩

end IMark
