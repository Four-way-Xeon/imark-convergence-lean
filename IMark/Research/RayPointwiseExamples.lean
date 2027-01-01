import IMark.Research.RayPointwiseGame
import IMark.Research.ComplexityDriverExamples

/-!
# Small examples of the convergence test

Three synthetic transformation streams realize all three answers.
The remaining examples check two actual games and one wrong candidate.
For the positive game, reuse its small early uniform certificate to
avoid computing the large worst-case test inside the kernel.
-/

namespace IMark.Driven.Examples.Convergence

open IMark.Driven.Examples

def rare : Driver 2 2 2 := ⟨IMark.Gaps.Machine.Examples.powers,
  fun s => if s.val=0 then fun _ => 0 else id⟩
def forever : Driver 2 2 2 := ⟨IMark.Gaps.Machine.Examples.powers, fun _ => id⟩
def immediate : Driver 2 2 2 := ⟨IMark.Gaps.Machine.Examples.powers, fun _ _ => 0⟩

theorem powers_of_two : rare.pointCheck (by decide) = true ∧ rare.check=false := by decide +kernel
theorem never : forever.pointCheck (by decide) = false ∧ forever.check=false := by decide +kernel
theorem always : immediate.pointCheck (by decide) = true ∧ immediate.check=true := by decide +kernel
theorem subtraction : parity.fullVerdict binary alternating 2 = some (false,false) := by decide +kernel
theorem rejected : parity.fullVerdict binary unitGame 5 = none := by decide +kernel

theorem division : unitValues.fullVerdict binary unitGame 11 = some (true,true) := by
  have ok : unitValues.verify binary unitGame 11=true := by decide +kernel
  let A := unitValues.source binary unitGame 11
  have read := unitValues.reads binary unitGame ok
  obtain ⟨pt,un⟩ := A.answers_sound unitGame binary read
  have point : unitGame.Pointwise := fun a _ _ h g =>
    ⟨a+8,fun _ => unitGame.tail unit_bound h g⟩
  rw [Candidate.fullVerdict,ite_eq_left ok]
  exact congrArg some (Prod.ext (pt.mpr point) (un.mpr ⟨8,unit_bound⟩))

end IMark.Driven.Examples.Convergence
