import IMark.Research.RankLiftLocal

/-!
# The {2,3} phase tests on a finite interval

The largest start in a frame checked at root `n` is `n + 52`.
The final bit of that frame has index `n + 54`. All other rows
use the same offsets about centres no larger than `n`.
-/

namespace IMark.Long.Rank.Lift

variable {a M : Nat} {f : Nat → Nat}

theorem band52 (hf : Follows 2 3 a f)
    (hs : ∀ m, a ≤ m → m ≤ M + 52 →
      ∃ i, i < 3 ∧ zeroAt (value 2 3) (m+i) ≠ zeroAt f (m+i)) :
    Phase.Band Pair 2 1 2 (36*(a+100)) M := by
  apply of_valid
  intro n hn hm
  exact valid_to hf (fun m hl hu => hs m hl (by omega)) hn

/-- A looser interface shared with the other game. -/
theorem band (hf : Follows 2 3 a f)
    (hs : ∀ m, a ≤ m → m ≤ M + 100000 →
      ∃ i, i < 3 ∧ zeroAt (value 2 3) (m+i) ≠ zeroAt f (m+i)) :
    Phase.Band Pair 2 1 2 (36*(a+100)) M :=
  band52 hf (fun m hl hu => hs m hl (by omega))

end IMark.Long.Rank.Lift
