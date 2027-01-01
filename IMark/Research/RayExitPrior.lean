import IMark.Research.RayExitBase
import IMark.Research.LaneCheck

/-!
# A sparse predecessor check for the first game

All candidate earlier heaps are in the familiar affine coordinates.
Two isolated congruences allow a factor four. Away from residue 18
modulo 30 the factor is three with additive term four.
-/

namespace IMark.Long.Rank.Phase14.Exit

def Link (y x : Nat) :=
  x ≤ 3*y+4 ∨ (x%30=18 ∧ x ≤ 3*y+54) ∨
  (x%360=48 ∧ x = 4*y+20) ∨ (x%360=228 ∧ x+40 = 4*y)

def Earlier (x : Nat) := ∃ y, y < x ∧ Bad y ∧ Link y x

namespace Prior

open ResidueHits

def Back (d r : Nat) := ∀ k, Z (d*k+(d+r)) → Earlier (d*k+(d+r))

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def blocked (d r : Nat) (p : Point) : Option Clause :=
  if p.a ≤ d ∧ p.b < d+r ∧
    ((5 ∣ p.a ∧ (p.b%5=0 ∨ p.b%5=2)) ∨ (10 ∣ p.a ∧ p.b%10=8)) ∧
    ((d ≤ 3*p.a ∧ d+r ≤ 3*p.b+4) ∨
     (30 ∣ d ∧ r%30=18 ∧ d ≤ 3*p.a ∧ d+r ≤ 3*p.b+54) ∨
     (d=360 ∧ r=48 ∧ d=4*p.a ∧ d+r=4*p.b+20) ∨
     (d=360 ∧ r=228 ∧ d=4*p.a ∧ d+r+40=4*p.b))
  then some [⟨p,false⟩] else none

def input (d r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨d,d+r⟩,true⟩]
  else if key%8 = 7 then blocked d r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {d k r key : Nat} {p : Point} {c : Clause}

private theorem absent (no : ¬ Earlier (d*k+(d+r))) (eq : blocked d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold blocked at eq
  split at eq <;> try contradiction
  rename_i ok
  cases eq
  obtain ⟨le,lt,res,link⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change ¬ Z (p.a*k+p.b)
  intro z
  apply no
  refine ⟨p.a*k+p.b,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ le) lt,
    ⟨z,?_⟩,?_⟩
  · rcases res with ⟨a,b⟩|⟨a,b⟩ <;>
      have := Nat.dvd_mul_right_of_dvd a k <;> omega
  unfold Link
  rcases link with ⟨a,b⟩|⟨dv,m,a,b⟩|⟨e,m,a,b⟩|⟨e,m,a,b⟩
  · have cmp := Nat.mul_le_mul_right k a
    rw [Nat.mul_assoc] at cmp
    exact .inl (by omega)
  · have cmp := Nat.mul_le_mul_right k a
    rw [Nat.mul_assoc] at cmp
    have := Nat.dvd_mul_right_of_dvd dv k
    exact .inr (.inl ⟨by omega,by omega⟩)
  · have f := congrArg (· * k) a
    rw [Nat.mul_assoc] at f
    have := Nat.dvd_mul_right_of_dvd (show 360 ∣ d by omega) k
    exact .inr (.inr (.inl ⟨by omega,by omega⟩))
  have f := congrArg (· * k) a
  rw [Nat.mul_assoc] at f
  have := Nat.dvd_mul_right_of_dvd (show 360 ∣ d by omega) k
  exact .inr (.inr (.inr ⟨by omega,by omega⟩))

private theorem initial (hit : Z (d*k+(d+r))) (no : ¬ Earlier (d*k+(d+r)))
    (eq : input d r key = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at eq
  split at eq
  · cases eq
    exact ⟨_,List.mem_singleton_self _,hit⟩
  split at eq
  · exact absent no eq
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) eq

theorem sound {data : List Step} (ok : UnitProof.check (input d r) data = true) :
    Back d r := by
  intro k hit
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ e => initial hit no e) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end Prior
end IMark.Long.Rank.Phase14.Exit
