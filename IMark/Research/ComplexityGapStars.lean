import IMark.Research.ComplexityGap
import IMark.Research.Windows
import IMark.Research.Transfer14
import IMark.Research.Transfer23

/-!
# A one-machine decision criterion for the two starred games

The input is a finite table recognizing the starts of zero-layer reset
windows. The check evaluates only the table. The game implications require
a proof of recognition at all positive indices. Existence of a machine
for either game's actual reset stream is not assumed here.
-/

namespace IMark.Long.Rank

open IMark.Gaps

variable {u v j r c b N : Nat}

/-- A hit marks the start of a reset window for the specified layer. -/
def resetBit (u v j n : Nat) : Bool :=
  resets u v (letters (block u v j) v n (width u))

theorem reset_bounded_iff (g : Star u v) :
    Bounded (resetBit u v j) r ↔ BoundedGaps u v (block u v j) (width u) r := by
  simp only [Bounded, resetBit, resets_iff g, BoundedGaps]

/-- One Boolean stream suffices for the full problem. -/
theorem bound_iff_reset (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ r, Bounded (resetBit u v 0) r := by
  simp only [reset_bounded_iff g]
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bound_iff_gaps14
  · exact bound_iff_gaps23

/-- The additive overhead in the two transfer theorems. -/
def transferDelay (u : Nat) := if u = 1 then 205 else 685

theorem bound_of_reset (g : Star u v) (h : Bounded (resetBit u v 0) r) :
    PaperBound u v (2*(width u + r) + transferDelay u) := by
  have hg := (reset_bounded_iff g).mp h
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bound_of_zero14 (gaps14.mpr hg)
  · exact bound_of_zero23 (gaps23.mpr hg)

/-- Soundness and completeness of the executable, single-table test
under its recognition hypothesis. -/
theorem machine_decides (g : Star u v) (A : Machine b N) (hb : 1 < b)
    (hA : A.Reads hb (resetBit u v 0)) :
    A.check = true ↔ ∃ c, PaperBound u v c :=
  (A.decides hb hA).trans (bound_iff_reset g).symm

/-- A positive check yields a concrete, generally very large upper bound. -/
theorem table_bound (g : Star u v) (A : Machine b N) (hb : 1 < b)
    (hA : A.Reads hb (resetBit u v 0)) (ht : A.check = true) :
    PaperBound u v (2*(width u + 2*b^cutoff N) + transferDelay u) :=
  bound_of_reset g (A.bounded_of_check hb hA ht)

/-- Failure supplies a fixed positive prefix and an arithmetic progression
of suffix lengths on which no zero-layer reset window occurs. -/
theorem failed_machine (g : Star u v) (A : Machine b N) (hb : 1 < b)
    (hA : A.Reads hb (resetBit u v 0)) (ht : A.check = false) :
    GeometricGaps (resetBit u v 0) b ∧ ¬ ∃ c, PaperBound u v c := by
  refine ⟨A.gaps_of_failed hb hA ht, ?_⟩
  intro hc
  have := (machine_decides g A hb hA).mpr hc
  simp [ht] at this

/-- If the zero-layer reset stream is automatic, sublinear waiting
times and a uniform bound for the game are equivalent. -/
theorem sublinear_iff_bound (g : Star u v) (h : Gaps.Automatic (resetBit u v 0)) :
    Sublinear (resetBit u v 0) ↔ ∃ c, PaperBound u v c := by
  rw [bound_iff_reset g]
  exact ⟨h.bounded_of_sublinear, fun ⟨_, hr⟩ => hr.sublinear⟩

theorem not_automatic_of_sublinear (g : Star u v) (hs : Sublinear (resetBit u v 0))
    (h : ¬ ∃ c, PaperBound u v c) : ¬ Gaps.Automatic (resetBit u v 0) :=
  fun ha => h ((sublinear_iff_bound g ha).mp hs)

end IMark.Long.Rank
