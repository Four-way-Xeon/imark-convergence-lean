import IMark.Research.RayExitBase
import IMark.Research.LaneCheck

/-!
# New starts on odd ternary rays

A rise is a losing heap y = 5n−2, n odd, with no inherited loss at
5(n/3)−2. We test for such a rise near one of twelve fixed multiples of
a losing centre divisible by 60. No absence of other losses is assumed.
-/

namespace IMark.Long.Rank.Phase14.Exit

def Rise (y : Nat) :=
  y%10=3 ∧ Z y ∧ (3 ∣ y-4 → ¬Z ((y-4)/3))

def slopes : List Nat := [3,4,6,8,9,12,16,18,24,36,48,72]

/-- Exact directional slacks used by the input certificates, in
units of one eighteenth of a heap. -/
def lowerSlack (s : Nat) : Nat := match s with
  | 3 => 126 | 4 => 186 | 6 => 126 | 8 => 126
  | 9 => 306 | 12 => 486 | 16 => 126 | 18 => 486
  | 24 => 306 | 36 => 1026 | 48 => 306 | 72 => 846
  | _ => 0

def upperSlack (s : Nat) : Nat := match s with
  | 3 => 54 | 4 => 174 | 6 => 414 | 8 => 294
  | 9 => 234 | 12 => 594 | 16 => 234 | 18 => 774
  | 24 => 594 | 36 => 774 | 48 => 414 | 72 => 594
  | _ => 0

def NearRise (x : Nat) :=
  ∃ y, Rise y ∧ x ≤ 6*y+42 ∧ y ≤ 4*x+33 ∧
    ∃ s ∈ slopes, s*x ≤ 18*y+lowerSlack s ∧ 18*y ≤ s*x+upperSlack s

namespace RiseCheck

open ResidueHits

def Force (r : Nat) := ∀ k, Z (540*k+(540+r)) → NearRise (540*k+(540+r))

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def close (r : Nat) (p : Point) :=
  (30 ∣ p.a ∧ p.b%10=3 ∧ 4 ≤ p.b) ∧
  (90 ≤ p.a ∧ p.a ≤ 2160 ∧ 540+r ≤ 6*p.b+42 ∧ p.b ≤ 4*(540+r)+33) ∧
  (p.a/30 ∈ slopes ∧ (p.a/30)*(540+r) ≤ 18*p.b+lowerSlack (p.a/30) ∧
    18*p.b ≤ (p.a/30)*(540+r)+upperSlack (p.a/30))

private instance (r : Nat) (p : Point) : Decidable (close r p) := by
  unfold close
  infer_instance

/-- With no nearby rise, a loss here requires a genuine third
at the heap four places earlier. -/
private def exclude (r : Nat) (p : Point) : Option Clause :=
  if close r p then
    if 3 ∣ p.b-4 then some [⟨p,false⟩,⟨⟨p.a/3,(p.b-4)/3⟩,true⟩]
    else some [⟨p,false⟩]
  else none

def input (r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨540,540+r⟩,true⟩]
  else if key%8 = 7 then exclude r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {r key k : Nat} {p : Point} {c : Clause}

private theorem project (np : ¬NearRise (540*k+(540+r))) (h : close r p)
    (z : Z (p.a*k+p.b)) : 3 ∣ p.b-4 ∧ Z (p.a/3*k+(p.b-4)/3) := by
  obtain ⟨⟨d,odd,b⟩,⟨lo,hi,small,large⟩,s,near,far⟩ := h
  have hd := Nat.dvd_mul_right_of_dvd d k
  have yes : 3 ∣ p.a*k+p.b-4 ∧ Z ((p.a*k+p.b-4)/3) := by
    apply Classical.byContradiction
    intro none
    apply np
    refine ⟨p.a*k+p.b,⟨by omega,z,fun a c => none ⟨a,c⟩⟩,?_,?_,p.a/30,s,?_⟩
    · have := Nat.mul_le_mul_right k lo
      omega
    · have := Nat.mul_le_mul_right k hi
      omega
    have mul : p.a/30*(540*k)=18*(p.a*k) := by
      rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm (p.a/30),
        show 540 = 18*30 by decide,Nat.mul_assoc 18 30,Nat.mul_div_cancel' d]
    rw [Nat.mul_add (p.a/30),mul]
    omega
  refine ⟨by omega,?_⟩
  have a := Nat.mul_div_cancel' (show 3 ∣ p.a by omega)
  have m := congrArg (· * k) a
  rw [Nat.mul_assoc] at m
  rw [show p.a/3*k+(p.b-4)/3=(p.a*k+p.b-4)/3 by omega]
  exact yes.2

private theorem absent (no : ¬NearRise (540*k+(540+r))) (e : exclude r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold exclude at e
  split at e <;> try contradiction
  rename_i h
  split at e
  · cases e
    by_cases z : Z (p.a*k+p.b)
    · exact ⟨_,List.mem_cons.mpr (.inr (List.mem_singleton_self _)),(project no h z).2⟩
    exact ⟨_,List.mem_cons_self,z⟩
  rename_i d
  cases e
  exact ⟨_,List.mem_singleton_self _,fun z => d (project no h z).1⟩

private theorem initial (root : Z (540*k+(540+r))) (no : ¬NearRise (540*k+(540+r)))
    (e : input r key = some c) : UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at e
  split at e
  · cases e
    exact ⟨_,List.mem_singleton_self _,root⟩
  split at e
  · exact absent no e
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) e

theorem sound {data : List Step} (ok : UnitProof.check (input r) data = true) :
    Force r := by
  intro k root
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ e => initial root no e) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end RiseCheck
end IMark.Long.Rank.Phase14.Exit
