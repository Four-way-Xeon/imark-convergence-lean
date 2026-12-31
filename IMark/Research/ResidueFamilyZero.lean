import IMark.Research.ResidueFamilyWindows
import IMark.Research.Transfer23

/-!
# A single 17-heap test for the full game with steps 2 and 3

Only the zero-division word is used. The bridge to level one is the
separate resolution proof `Rank.transfer23`. This result does not
assert bounded gaps or unbounded gaps.
-/

namespace IMark.Long.Triples

open Rank

variable {K c : Nat}

/-- Beginning at the first update or within the next `K` heaps, the
following 17 heaps contain a phase reset for the zero layer. -/
def ZeroGaps (K : Nat) : Prop :=
  ∀ a, ∃ m, a+3 ≤ m ∧ m ≤ a+3+K ∧ Test 0 m

theorem zeroGaps_iff (K : Nat) :
    ZeroGaps K ↔ Recurring (block 2 3 0) (K+17) := by
  constructor
  · intro h a
    obtain ⟨m,hm,hl,ht⟩ := h a
    exact hit_mono ht hm (by omega)
  · intro h a
    obtain ⟨m,n,hm,hl,hn,ht⟩ := short_hit (by decide : 0 < 2) (h a)
    refine ⟨min m (a+3+K), by omega, by omega, ?_⟩
    exact hit_mono ht (by omega) (by omega)

theorem zero_windows_necessary (h : PaperBound 2 3 c) : ZeroGaps (c-17) := by
  have row : Star 2 3 := .inr ⟨rfl,rfl⟩
  have hs := zero_of_bound row h
  have hc := zero_sync_lower row hs
  rw [zeroGaps_iff, Nat.sub_add_cancel (by omega : 17 ≤ c)]
  exact recurring_of_sync hs

theorem zero_windows_sufficient (h : ZeroGaps K) : PaperBound 2 3 (2*K+725) := by
  have hb := bound_of_zero23 (sync_of_recurring ((zeroGaps_iff K).mp h))
  rwa [show 2*(K+17+3)+685 = 2*K+725 by omega] at hb

/-- Exact existence criterion in terms of one fixed local predicate on
the true zero layer. Neither guessed traces nor higher values are
quantified over on the right. -/
theorem paperBound_iff_zero_windows :
    (∃ c, PaperBound 2 3 c) ↔ ∃ K, ZeroGaps K := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,zero_windows_necessary h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,zero_windows_sufficient h⟩

end IMark.Long.Triples
