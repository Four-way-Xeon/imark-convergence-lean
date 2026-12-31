import IMark.Research.ComplexityDriverComplete
import IMark.Research.ComplexityDriverPhases

/-!
# Reproducible examples for the finite i-Mark checker

The small examples below are checked by the kernel. For a larger
runtime example, evaluate `triple.rejectAt binary oddGame 11 4 2`
after opening this namespace. The ordinary mathematical proof of
nonconvergence for this entire family is independent of that evaluation.
-/

namespace IMark.Driven.Examples

theorem binary : 1 < 2 := by decide

/-- The game of Sopena, arXiv:1509.04199, §2 (OEIS A263635). -/
def unitGame : Rules := ⟨[1],[2],1,by decide,by decide,by decide,by decide⟩

def unitValues : Candidate 2 6 :=
  Candidate.fromTables 0 #v[#v[0,1],#v[2,3],#v[4,5],#v[4,5],#v[3,5],#v[3,5]]
    #v[0,1,0,1,2,0]

/-- For this candidate 0 through 10 do not form a closed set of representatives. -/
theorem insufficient : unitValues.verdict binary unitGame 10 = none := by decide +kernel

/-- Twelve representatives suffice, and length-four aligned blocks reset. -/
theorem unit_test : unitValues.early binary unitGame 11 2 = true := by decide +kernel

theorem unit_bound : unitGame.PaperBound 8 :=
  unitValues.early_bound binary unitGame unit_test

/-- Ordinary subtract-one, with no exact divisions. -/
def alternating : Rules := ⟨[1],[],1,by decide,by decide,by decide,by decide⟩

def parity : Candidate 2 2 :=
  Candidate.fromTables 0 #v[#v[0,1],#v[0,1]] #v[0,1]

theorem alternating_test : parity.verdict binary alternating 2 = some false := by decide +kernel

theorem alternating_no_bound : ¬ ∃ c, alternating.PaperBound c := by
  intro h
  have := (parity.sound binary alternating alternating_test).mpr h
  contradiction

/-- A wrong value automaton is rejected before synchronization is tested. -/
theorem wrong : parity.verdict binary unitGame 5 = none := by decide +kernel

/-- A negative example with a nonempty divisor set. -/
def oddGame : Rules := ⟨[3,1],[2],3,by decide,by decide,by decide,by decide⟩

def triple : Candidate 2 4 :=
  Candidate.fromTables 0 #v[#v[0,1],#v[2,1],#v[3,1],#v[2,1]] #v[0,1,0,2]

theorem triple_test : triple.verify binary oddGame 11 = true := by decide +kernel

theorem triple_correct : triple.val binary = oddGame.value :=
  triple.correct binary oddGame triple_test

theorem odd_no_bound (c : Nat) : ¬ oddGame.PaperBound c :=
  oddGame.no_bound_odd (by decide) (by decide) (by decide) (by decide) c

end IMark.Driven.Examples
