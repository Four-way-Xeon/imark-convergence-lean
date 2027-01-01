import IMark.Research.LaneCheck

/-!
# Direct passage from a left hit at 10m-1

If 3 does not divide m, the original heap 10m is either 30k+10 or
30k+20. The seven possible target heaps are affine in the same k.
-/

namespace IMark.Long.Branch23.Low.Check

open ResidueHits

private def game : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

def tests (r : Nat) : List Point :=
  [⟨540,18*r+1⟩,⟨1620,54*r-1⟩,⟨1620,54*r+1⟩,⟨1080,36*r-31⟩,
    ⟨3240,108*r-1⟩,⟨6480,216*r-211⟩,⟨6480,216*r-1⟩]

def Result (r : Nat) := ∀ k, value 2 3 (30*k+(r-1)) = 0 →
  ∃ p ∈ tests r, value 2 3 (p.atIndex k) = 0

def input (r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨30,r-1⟩,true⟩]
  else if key%8 = 1 then (tests r)[key/8-1]?.map fun p => [⟨p,false⟩]
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

private theorem initial {r k key : Nat} {c : Clause}
    (h : value 2 3 (30*k+(r-1)) = 0) (no : ¬∃ p ∈ tests r, value 2 3 (p.atIndex k) = 0)
    (he : input r key = some c) : UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · cases he
    exact ⟨_,List.mem_singleton_self _,h⟩
  split at he
  · cases e : (tests r)[key/8-1]? with
    | none => simp [e] at he
    | some p =>
      simp [e] at he
      subst c
      exact ⟨_,List.mem_singleton_self _,fun z => no ⟨p,List.mem_of_getElem? e,z⟩⟩
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 2 3; unfold Rank.Star; omega) he

theorem sound {r : Nat} {data : List Step} (ok : UnitProof.check (input r) data = true) : Result r := by
  intro k h
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ he => initial h no he) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end IMark.Long.Branch23.Low.Check
