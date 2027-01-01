import IMark.Research.LaneCheck
import IMark.Research.SmoothDrop

/-!
# An unconditional change of outcome on each smooth grid

Write x = k+4. Compare outcomes at 6*a*x-19 and 6*a*x-offset u
for nine or seven choices of a. For a contradiction suppose each pair
agrees. Each such equality gives two clauses. All remaining input
clauses come directly from the rules of the actual game.
-/

namespace IMark.Long.Pulse.Difference

open ScaleChange (offset)
open SmoothDrop (Z)

def tests (u : Nat) : List Nat :=
  if u = 1 then [2,3,4,6,8,9,12,18,36] else [9,12,18,24,36,54,72]

def Change (u x : Nat) : Prop :=
  4 ≤ x ∧ ¬ (Z u (6*x-offset u) ↔ Z u (6*x-19))

instance (u : Nat) : DecidablePred (Change u) := fun _ => by unfold Change; infer_instance

namespace Check

open ResidueHits

private def game (u : Nat) : LaneGrid.Check.Spec := ⟨u,5-u,0,0,0⟩

private def equal (u a : Nat) (dir : Bool) : Option Clause :=
  if a ∈ tests u then some [⟨⟨6*a,24*a-offset u⟩,dir⟩,⟨⟨6*a,24*a-19⟩,!dir⟩]
  else none

def input (u r : Nat) : Option Clause :=
  if r%8 = 1 then equal u (r/8) false
  else if r%8 = 7 then equal u (r/8) true
  else LaneGrid.Check.standard (game u) (point (r/8)) (r%8)

variable {u a k r : Nat} {dir : Bool} {c : Clause}

private theorem same (no : ¬ ∃ m ∈ tests u, Change u (m*(k+4)))
    (he : equal u a dir = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game u) k) c := by
  unfold equal at he
  split at he <;> try contradiction
  rename_i ha
  cases he
  have pos : 0 < a := by unfold tests at ha; split at ha <;> simp at ha <;> omega
  have eq : Z u (6*(a*(k+4))-offset u) ↔ Z u (6*(a*(k+4))-19) := by
    apply Classical.byContradiction
    exact fun bad => no ⟨a,ha,by rw [Nat.mul_add]; omega,bad⟩
  rw [Nat.mul_add a, Nat.mul_add 6, ← Nat.mul_assoc 6 a,
    show 6*(a*4) = 24*a by omega,
    show 6*a*k+24*a-offset u = 6*a*k+(24*a-offset u) by unfold offset; omega,
    show 6*a*k+24*a-19 = 6*a*k+(24*a-19) by omega] at eq
  cases dir <;>
    simp [UnitProof.Holds,LaneGrid.Check.truth,Point.atIndex,game,Z] at eq ⊢ <;> grind

private theorem initial (g : u = 1 ∨ u = 2) (no : ¬ ∃ m ∈ tests u, Change u (m*(k+4)))
    (he : input u r = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game u) k) c := by
  unfold input at he
  split at he
  · exact same no he
  split at he
  · exact same no he
  exact LaneGrid.Check.standard_sound (s := game u)
    (by change Rank.Star u (5-u); unfold Rank.Star; omega) he

theorem sound (g : u = 1 ∨ u = 2) (k : Nat) {data : List Step}
    (ok : UnitProof.check (input u) data = true) :
    ∃ m ∈ tests u, Change u (m*(k+4)) := by
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ he => initial g no he) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end Check
end IMark.Long.Pulse.Difference
