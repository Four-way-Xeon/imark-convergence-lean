import IMark.Research.ComplexityDriverDistinct

/-!
# Finite lower bounds for the two starred outcome sequences

In bases 2, 3, 4, 6, 10 and 16, no outcome automaton with fewer than
10,000 states can work for either starred row. The same bounds apply
to full-value automata. The certificates compare only actual game
outcomes, and do not rely on any convergence assumption.

These are finite lower bounds. Larger automata are not ruled out.
-/

namespace IMark.Driven.Distinct

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem size14_256 : Lower 1 4 256 10265 := by
  apply certified (L := 56) (witness% 1 4 from 5505024 length 0)
    (aligned% 1 4, 56, 256) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size14_243 : Lower 1 4 243 10182 := by
  apply certified (L := 56) (witness% 1 4 from 5505024 length 0)
    (aligned% 1 4, 56, 243) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size14_216 : Lower 1 4 216 10266 := by
  apply certified (L := 84) (witness% 1 4 from 8257536 length 0)
    (aligned% 1 4, 84, 216) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size14_100 : Lower 1 4 100 11913 := by
  apply certified (L := 48) (witness% 1 4 from 4718592 length 0)
    (aligned% 1 4, 48, 100) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size23_256 : Lower 2 3 256 10185 := by
  apply certified (L := 56) (witness% 2 3 from 5505024 length 0)
    (aligned% 2 3, 56, 256) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size23_243 : Lower 2 3 243 10226 := by
  apply certified (L := 56) (witness% 2 3 from 5505024 length 0)
    (aligned% 2 3, 56, 243) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size23_216 : Lower 2 3 216 10766 := by
  apply certified (L := 84) (witness% 2 3 from 8257536 length 0)
    (aligned% 2 3, 84, 216) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

theorem size23_100 : Lower 2 3 100 10933 := by
  apply certified (L := 48) (witness% 2 3 from 4718592 length 0)
    (aligned% 2 3, 48, 100) (by decide) (by decide) (by decide) (by decide)
  decide +kernel

end IMark.Driven.Distinct
