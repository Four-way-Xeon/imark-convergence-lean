import IMark.Research.LaneCheck

/-!
# A right-hand hit and seven possible successors

For x = 180(k+1) the assumption is a zero at x+1. The seven tests use
the right neighbours of 2x, 3x, the two neighbours of 6x and the left
neighbours of 3x-30, 6x-30, 6x+60. The remaining clauses in the
certificate express only ordinary game rules.
-/

namespace IMark.Long.Branch23.Check

open ResidueHits

private def game : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

def tests : List Point :=
  [⟨360,361⟩,⟨540,541⟩,⟨1080,1079⟩,⟨1080,1081⟩,⟨540,509⟩,⟨1080,1049⟩,⟨1080,1139⟩]

def Result := ∀ k, value 2 3 (180*k+181) = 0 →
  ∃ p ∈ tests, value 2 3 (p.atIndex k) = 0

def input (key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨180,181⟩,true⟩]
  else if key%8 = 1 then tests[key/8-1]?.map fun p => [⟨p,false⟩]
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

private theorem initial {k key : Nat} {c : Clause}
    (h : value 2 3 (180*k+181) = 0) (no : ¬∃ p ∈ tests, value 2 3 (p.atIndex k) = 0)
    (he : input key = some c) : UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · cases he
    exact ⟨_,List.mem_singleton_self _,h⟩
  split at he
  · cases e : tests[key/8-1]? with
    | none => simp [e] at he
    | some p =>
      simp [e] at he
      subst c
      exact ⟨_,List.mem_singleton_self _,fun z => no ⟨p,List.mem_of_getElem? e,z⟩⟩
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 2 3; unfold Rank.Star; omega) he

theorem sound {data : List Step} (ok : UnitProof.check input data = true) : Result := by
  intro k h
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ he => initial h no he) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end IMark.Long.Branch23.Check
