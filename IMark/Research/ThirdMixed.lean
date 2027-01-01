import IMark.Research.ThirdFinite
import IMark.Research.ThirdGrowth
import IMark.Research.ThirdOdd
import IMark.Research.SumSix

/-!
# Mixed parity and common factor three

The two proofs fit together without any bound on the ratio of the
subtractions. The growing winning segments have starts depending on
the requested length, so this result concerns uniform convergence.
-/

namespace IMark.Long.ThirdOrbit

variable {u v : Nat}

/-- For division by two and three, two multiples of three of opposite
parity never have a common convergence time for all legal guesses. -/
theorem mixed (hu : 0 < u) (hv : u < v) (du : 3 ∣ u) (dv : 3 ∣ v)
    (odd : (u+v)%2 = 1) (c : Nat) : ¬ PaperBound u v c :=
  let g : Game u v := ⟨hu,hv,du,dv,odd⟩
  no_bound g (many g) c

theorem scaled (hu : 0 < u) (hv : u < v) (odd : (u+v)%2 = 1) (c : Nat) :
    ¬ PaperBound (3*u) (3*v) c :=
  mixed (by omega) (by omega) (by omega) (by omega) (by omega) c

/-- The same obstruction leaves at most one parity pattern when both
subtractions are divisible by three. -/
theorem necessary (hu : 0 < u) (hv : u < v) (du : 3 ∣ u) (dv : 3 ∣ v)
    {c : Nat} (hc : PaperBound u v c) :
    u%2 = 1 ∧ v%2 = 1 ∧ u%4 = v%4 := by
  have same : (u+v)%2 ≠ 1 := fun h => mixed hu hv du dv h c hc
  have odd : ¬ 2 ∣ u := fun h => SumSix.even_steps hu hv (by omega) h c hc
  have four : ¬ 12 ∣ u+v := fun h => SumSix.twelve hu hv h c hc
  omega

end IMark.Long.ThirdOrbit
