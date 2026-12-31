import IMark.LongGenerate

/-!
# Lower bounds beyond the two starred measurements

The authors label both of these finite observations unreliable as
uniform bounds. These examples confirm that caution. They do not decide
whether either game admits some larger finite uniform bound.
-/

namespace IMark.Long

/-- At heap 9,438,277 the seeds 0000 and 1111 started at 9,410,922
still differ on whether the value is zero. -/
theorem lower14 : ∀ c, PaperBound 1 4 c → 27356 ≤ c := by
  apply certified (a := 9410922) (L := 97) (witness% 1 4 from 9410922 length 27356)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

/-- At heap 12,510,067 the seeds 000 and 111 started at 12,483,196
still differ on whether the value is zero. -/
theorem lower23 : ∀ c, PaperBound 2 3 c → 26872 ≤ c := by
  apply certified (a := 12483196) (L := 128) (witness% 2 3 from 12483196 length 26872)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

end IMark.Long
