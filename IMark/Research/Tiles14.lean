import IMark.Research.Tiles
import IMark.Research.Tiles14Book
import IMark.Research.Floor14

/-!
# The thirty-heap criterion for the first starred game
-/

namespace IMark.Long.Tiles14

open Tiles

theorem rule : Rule 1 4 Floor14.score (gradeData.read diagram) (phaseData.read diagram) :=
  Test.rule valid short Local.impossible

theorem sharp_iff : Floor.Sharp 1 4 ↔ Tiles.Long 1 4 :=
  ⟨long_of_sharp Floor14.separation rule
    (fun _ => Nat.le_of_lt_succ (valid.small _)) (fun _ => short _),
    sharp_of_long Floor14.profile.row⟩

/-- Arbitrarily many consecutive tiles rule out uniform convergence. -/
theorem no_uniform (h : Tiles.Long 1 4) : ¬ ∃ c, PaperBound 1 4 c :=
  Floor14.no_uniform (sharp_iff.mpr h)

end IMark.Long.Tiles14
