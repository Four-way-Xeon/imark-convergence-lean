import IMark.Research.RayExitBase
import IMark.Research.LaneCheck

/-!
# Finite forward windows for intrinsic exceptions

Write x = 30*k + (30+r). A point (a,b) names a*k+b. We add only
the root outcome and absence of intrinsic exceptions in (x,6x]
to the existing game clauses. The arbitrary k is never enumerated.
-/

namespace IMark.Long.Rank.Phase14.Exit

def Next (x : Nat) := ∃ y, x < y ∧ y ≤ 6*x ∧ Bad y

namespace Check

open ResidueHits

def Advance (r : Nat) := ∀ k, Z (30*k+(30+r)) → Next (30*k+(30+r))

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def blocked (r : Nat) (p : Point) : Option Clause :=
  if 30 ≤ p.a ∧ 30+r < p.b ∧ p.a ≤ 180 ∧ p.b ≤ 6*(30+r) ∧
    ((5 ∣ p.a ∧ (p.b%5=0 ∨ p.b%5=2)) ∨ (10 ∣ p.a ∧ p.b%10=8))
  then some [⟨p,false⟩] else none

def input (r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨30,30+r⟩,true⟩]
  else if key%8 = 7 then blocked r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {k r key : Nat} {p : Point} {c : Clause}

private theorem absent (no : ¬ Next (30*k+(30+r))) (eq : blocked r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold blocked at eq
  split at eq <;> try contradiction
  rename_i ok
  cases eq
  obtain ⟨lo,lt,hi,le,dv⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change ¬Z (p.a*k+p.b)
  intro z
  apply no
  have low := Nat.mul_le_mul_right k lo
  have high := Nat.mul_le_mul_right k hi
  refine ⟨p.a*k+p.b,by omega,by omega,z,?_⟩
  rcases dv with ⟨d,e⟩|⟨d,e⟩ <;>
    have := Nat.dvd_mul_right_of_dvd d k <;> omega

private theorem initial (hit : Z (30*k+(30+r))) (no : ¬ Next (30*k+(30+r)))
    (eq : input r key = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at eq
  split at eq
  · cases eq
    exact ⟨_,List.mem_singleton_self _,hit⟩
  split at eq
  · exact absent no eq
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) eq

theorem sound {data : List Step} (ok : UnitProof.check (input r) data = true) :
    Advance r := by
  intro k hit
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ e => initial hit no e) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end Check
end IMark.Long.Rank.Phase14.Exit
