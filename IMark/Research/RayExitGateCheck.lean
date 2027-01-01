import IMark.Research.RayExitWindow

/-!
# Gates immediately below a potential endpoint

The root is d*k+(d+r) and the secondary heap is a*k+b. Hint 1
asserts that the root is a loss. Hint 9 fixes the secondary bit.
Tag 7 excludes an intrinsic exception in the proven test interval.
-/

namespace IMark.Long.Rank.Phase14.Exit.Gate

open ResidueHits

def Reject (d r a b : Nat) (v : Bool) :=
  ∀ k, Last (d*k+(d+r)) → ¬ (if v then Z (a*k+b) else ¬ Z (a*k+b))

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def blocked (d r : Nat) (p : Point) : Option Clause :=
  if d ≤ p.a ∧ d+r < p.b ∧ p.a ≤ 4*d ∧ p.b ≤ 4*(d+r)+20 ∧
      ((5 ∣ p.a ∧ (p.b%5=0 ∨ p.b%5=2)) ∨ (10 ∣ p.a ∧ p.b%10=8))
  then some [⟨p,false⟩] else none

def input (d r a b : Nat) (v : Bool) (key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨d,d+r⟩,true⟩]
  else if key = 9 then some [⟨⟨a,b⟩,v⟩]
  else if key%8 = 7 then blocked d r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {d r a b k x key : Nat} {v : Bool} {p : Point} {c : Clause}

private theorem absent (h : Last (d*k+(d+r))) (e : blocked d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold blocked at e
  split at e <;> try contradiction
  rename_i ok
  cases e
  obtain ⟨lo,lt,hi,le,dv⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change ¬Z (p.a*k+p.b)
  have low := Nat.mul_le_mul_right k lo
  have high := Nat.mul_le_mul_right k hi
  rw [Nat.mul_assoc] at high
  intro z
  apply interval_test.mp h.clear _ (by omega : d*k+(d+r) < p.a*k+p.b) (by omega)
  refine ⟨z,?_⟩
  rcases dv with ⟨u,w⟩|⟨u,w⟩ <;> have := Nat.dvd_mul_right_of_dvd u k <;> omega

private theorem initial (h : Last (d*k+(d+r))) (other : if v then Z (a*k+b) else ¬Z (a*k+b))
    (e : input d r a b v key = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at e
  split at e
  · cases e
    exact ⟨_,List.mem_singleton_self _,h.hit.1⟩
  split at e
  · cases e
    exact ⟨_,List.mem_singleton_self _,other⟩
  split at e
  · exact absent h e
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) e

theorem sound {data : List Step} (ok : UnitProof.check (input d r a b v) data = true) :
    Reject d r a b v := by
  intro k h other
  exact UnitProof.sound (fun _ _ e => initial h other e) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

theorem Reject.at (q : Reject d r a b v) (h : Last x) (pos : 0 < d) (lo : d ≤ x)
    (rem : x%d=r) : ¬ (if v then Z (a*(x/d-1)+b) else ¬ Z (a*(x/d-1)+b)) := by
  have base := Nat.mod_add_div x d
  have div : 1 ≤ x/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have high := Nat.mul_le_mul_left d div
  have root : x = d*(x/d-1)+(d+r) := by
    rw [Nat.mul_sub,Nat.mul_one]
    rw [Nat.mul_one] at high
    omega
  exact q (x/d-1) (root ▸ h)

end IMark.Long.Rank.Phase14.Exit.Gate
