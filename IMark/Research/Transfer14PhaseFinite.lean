import IMark.Research.Transfer14Phase

/-!
# Phase rules on a finite interval of persistent disagreement

For a test at n, the last possible four-bit window begins at n+51.
A longer certified interval of disagreement can be restricted to that
endpoint without changing the local argument.
-/

namespace IMark.Long.Rank.Phase14

variable {a M : Nat} {f : Nat → Nat}

theorem local_band_short (hf : Follows 1 4 a f)
    (hs : ∀ m, a ≤ m → m ≤ M+51 →
      ∃ i, i < 4 ∧ zeroAt (value 1 4) (m+i) ≠ zeroAt f (m+i)) :
    Phase.Band Pair 1 2 (-2) (1296*(a+100)) M := by
  apply band_of_valid
  intro n hn hu s g h bad
  let x : Local.Witness := ⟨a,f,hf,n,fun m ha hm => hs m ha (by omega),hn,s,g,h,bad⟩
  exact Local.impossible x.models

theorem local_band (hf : Follows 1 4 a f)
    (hs : ∀ m, a ≤ m → m ≤ M+100000 →
      ∃ i, i < 4 ∧ zeroAt (value 1 4) (m+i) ≠ zeroAt f (m+i)) :
    Phase.Band Pair 1 2 (-2) (1296*(a+100)) M :=
  local_band_short hf fun m ha hm => hs m ha (by omega)

end IMark.Long.Rank.Phase14
