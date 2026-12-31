import IMark.Research.PebbleFront
import IMark.Research.Transfer14Iterate
import IMark.Research.PebbleScale

/-!
# Bounded mismatch counts give finitely many ternary directions

First bound the consecutive unscaled shifts, then iterate the resulting
transport to a common high interval. Sparsity bounds the number of
endpoints in that interval. Each endpoint permits at most eight powers
of two in the rescaling.
-/

namespace IMark.Long.Front.Config

theorem cover {g : Config} {b c : Nat}
    (h : PhaseDensity.Rare (PhaseDensity.mismatch g.u g.v) b c)
    (hj : g.Jump) (init : ∀ x, g.Extra x → g.Valid x 0) :
    PebbleScale.ForwardCover g.Extra := by
  obtain ⟨B,C,step⟩ := advance h hj
  exact PebbleScale.forwardCover (climb step init) (sparse (g := g) h)

end IMark.Long.Front.Config
