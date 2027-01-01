import IMark.Research.PulseAfter
import IMark.Research.LaneCheck

/-!
# Checking two nearby permanent marks

For a last losing multiple L of five, assume that no two events
in the open interval (L,3L) are at distance at most 160. Along one
affine row, two such event positions are represented by the same
slope and by intercepts that differ by a positive multiple of ten.
-/

namespace IMark.Long.Pulse.After

def Pair (L : Nat) := ∃ x y, L < x ∧ x < y ∧ y < 3*L ∧ y ≤ x+160 ∧ Hit x ∧ Hit y

namespace Check

open ResidueHits

def Reject (d r : Nat) :=
  ∀ k, Sparse.LastFive 2 3 (d*k+(64*d+r)) → Pair (d*k+(64*d+r))

private def game : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

private def centre (d r : Nat) (p : Point) : Option Clause :=
  if d ≤ p.a ∧ 64*d+r < p.b ∧ 5 ∣ p.a ∧ 5 ∣ p.b
  then some [⟨p,false⟩]
  else none

private def two (d r : Nat) (p : Point) (gap : Nat) : Option Clause :=
  if d ≤ p.a ∧ 64*d+r < p.b ∧ p.a ≤ 3*d ∧ p.b+gap < 3*(64*d+r) ∧
      0 < gap ∧ gap ≤ 160 ∧ 10 ∣ gap ∧ 10 ∣ p.a ∧ 10 ∣ p.b+1
  then some [⟨p,false⟩,⟨⟨p.a,p.b+gap⟩,false⟩]
  else none

def input (d r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨d,64*d+r⟩,true⟩]
  else if key%8 = 1 then two d r (point (key/256)) (10*(key/8%32))
  else if key%8 = 7 then centre d r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {d r key k gap : Nat} {p : Point} {c : Clause}

private theorem cleared (h : Sparse.LastFive 2 3 (d*k+(64*d+r)))
    (he : centre d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold centre at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  obtain ⟨lo,lt,a,b⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change value 2 3 (p.a*k+p.b) ≠ 0
  exact h.2.2 _ (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ lo) lt)
    (Nat.dvd_add (Nat.dvd_mul_right_of_dvd a k) b)

private theorem separated (no : ¬ Pair (d*k+(64*d+r))) (he : two d r p gap = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold two at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  obtain ⟨lo,lt,up,le,small,big,dg,a,b⟩ := ok
  by_cases z : value 2 3 (p.a*k+p.b) = 0
  · refine ⟨⟨⟨p.a,p.b+gap⟩,false⟩,by simp,?_⟩
    change value 2 3 (p.a*k+(p.b+gap)) ≠ 0
    intro w
    have ex : 10 ∣ p.a*k+p.b+1 := by
      rw [Nat.add_assoc]
      exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd a k) b
    have second : 10 ∣ p.a*k+(p.b+gap)+1 := by omega
    have l := Nat.mul_le_mul_right k lo
    have high := Nat.mul_le_mul_right k up
    rw [Nat.mul_assoc] at high
    exact no ⟨p.a*k+p.b,p.a*k+(p.b+gap),by omega,by omega,by omega,by omega,⟨ex,z⟩,second,w⟩
  exact ⟨⟨p,false⟩,by simp,z⟩

private theorem initial (h : Sparse.LastFive 2 3 (d*k+(64*d+r)))
    (no : ¬ Pair (d*k+(64*d+r))) (he : input d r key = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · cases he
    exact ⟨_,List.mem_singleton_self _,h.2.1⟩
  split at he
  · exact separated no he
  split at he
  · exact cleared h he
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 2 3; unfold Rank.Star; omega) he

theorem sound {data : List Step} (ok : UnitProof.check (input d r) data = true) :
    Reject d r := by
  intro t h
  apply Classical.byContradiction
  intro no
  exact UnitProof.sound (fun _ _ he => initial h no he) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

theorem Reject.apply {x : Nat} (h : Reject d r) (pos : 0 < d) (lo : 64*d ≤ x)
    (rem : x%d = r) (m : Sparse.LastFive 2 3 x) : Pair x := by
  have mult := Nat.mod_add_div x d
  have div : 64 ≤ x/d := (Nat.le_div_iff_mul_le pos).mpr lo
  have eq : x = d*(x/d-64)+(64*d+r) := by
    rw [Nat.mul_sub, Nat.mul_comm d 64]
    have := Nat.mul_le_mul_left d div
    rw [Nat.mul_comm d 64] at this
    omega
  have larger := h (x/d-64) (eq ▸ m)
  rwa [← eq] at larger

end Check
end IMark.Long.Pulse.After
