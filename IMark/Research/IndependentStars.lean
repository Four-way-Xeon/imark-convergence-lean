import IMark.Research.IndependentGaps
import IMark.Research.GapProjectionStars
import IMark.Research.RankProjection

/-!
# A common obstruction at all independent pairs of bases

The starred games admit the sharper localization on their known
width-36 and width-28 zero reset windows. In the general rank descent
a failing level can be fixed before choosing the two independent bases.
-/

namespace IMark.Long.Rank

open IMark.Gaps

variable {u v a b K L : Nat}

theorem pointwise_unbounded_iff_isolated (g : Star u v) (ha : 1 < a) (hb : 1 < b)
    (free : Independent a b) :
    (Pointwise u v ∧ ¬ ∃ c, PaperBound u v c) ↔
      IsolatedPowers (resetBit u v 0) a ∨ IsolatedPowers (resetBit u v 0) b := by
  rw [pointwise_iff_late_bit g,bound_iff_reset g,isolated_powers_iff ha hb free]

theorem pointwise_unbounded_iff_coprime (g : Star u v) (ha : 1 < a) (hb : 1 < b)
    (cop : Nat.Coprime a b) :
    (Pointwise u v ∧ ¬ ∃ c, PaperBound u v c) ↔
      IsolatedPowers (resetBit u v 0) a ∨ IsolatedPowers (resetBit u v 0) b :=
  pointwise_unbounded_iff_isolated g ha hb (Independent.of_coprime ha cop)

theorem bound_iff_independent_rules (g : Star u v) (ha : 1 < a) (hb : 1 < b)
    (free : Independent a b) :
    (∃ c, PaperBound u v c) ↔ Pointwise u v ∧
      ScaleRule (resetBit u v 0) a ∧ ScaleRule (resetBit u v 0) b := by
  rw [bound_iff_reset g,bounded_iff_independent_rules ha hb free,pointwise_iff_late_bit g]

theorem bound_of_independent_close (g : Star u v) (p : Pointwise u v)
    (ha : 1 < a) (hb : 1 < b) (free : Independent a b)
    (first : Close (resetBit u v 0) a K) (second : Close (resetBit u v 0) b L) :
    PaperBound u v (2*(width u+min (a*(2*K)/(a-1)) (b*(2*L)/(b-1)))+transferDelay u) :=
  bound_of_reset g (bounded_of_independent_close ((pointwise_iff_late_bit g).mp p)
    ha hb free first second)

end IMark.Long.Rank

namespace IMark.Driven.RankWindow

open IMark.Gaps

/-- The same failing rank and the same width work for every
multiplicatively independent pair. -/
theorem stuck_iff_isolated {M : Nat} {F : Nat → Endo M} :
    Stuck F ↔ ∃ r W, 0 < r ∧ Descent F (r+1) W ∧
      (¬ Late (dropBit F r W) ∨
        ∀ a b, 1 < a → 1 < b → Independent a b →
          IsolatedPowers (dropBit F r W) a ∨ IsolatedPowers (dropBit F r W) b) := by
  constructor
  · rintro ⟨r,W,hr,p,miss|far⟩
    · exact ⟨r,W,hr,p,.inl miss⟩
    exact ⟨r,W,hr,p,.inr (fun _ _ ha hb free =>
      (isolated_powers_iff ha hb free).mp (late_unbounded_iff_far.mpr far))⟩
  rintro ⟨r,W,hr,p,miss|all⟩
  · exact ⟨r,W,hr,p,.inl miss⟩
  have free : Independent 2 3 := Independent.of_coprime (by decide) (by decide)
  have bad := (isolated_powers_iff (by decide) (by decide) free).mpr
    (all _ _ (by decide) (by decide) free)
  exact ⟨r,W,hr,p,.inr (late_unbounded_iff_far.mp bad)⟩

end IMark.Driven.RankWindow
