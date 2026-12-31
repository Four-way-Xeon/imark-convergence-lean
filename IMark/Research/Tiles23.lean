import IMark.Research.Tiles
import IMark.Research.Tiles23Book
import IMark.Research.Floor23

/-!
# The thirty-heap criterion for the second starred game
-/

namespace IMark.Long.Tiles23

open Tiles

theorem rule : Rule 2 3 Floor23.score (gradeData.read diagram) (phaseData.read diagram) :=
  Test.rule valid short Local.impossible

theorem sharp_iff : Floor.Sharp 2 3 ↔ Tiles.Long 2 3 :=
  ⟨long_of_sharp Floor23.separation rule
    (fun _ => Nat.le_of_lt_succ (valid.small _)) (fun _ => short _),
    sharp_of_long Floor23.profile.row⟩

/-- Arbitrarily many consecutive tiles rule out uniform convergence. -/
theorem no_uniform (h : Tiles.Long 2 3) : ¬ ∃ c, PaperBound 2 3 c :=
  Floor23.no_uniform (sharp_iff.mpr h)

end IMark.Long.Tiles23
