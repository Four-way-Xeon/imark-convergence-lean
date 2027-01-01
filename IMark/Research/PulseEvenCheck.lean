import IMark.Research.LaneCheck

/-!
# The next event on the even-indexed subsequence in game 2,3

A mark is a losing multiple of five or a losing heap congruent
to 19 modulo 20. For x = d*(k+32)+r, each test excludes a mark at
x with no further mark through 3*x+3. The variable k is arbitrary.
-/

namespace IMark.Long.Pulse.Even

def Mark (x : Nat) := value 2 3 x = 0 ∧ (5 ∣ x ∨ 20 ∣ x+1)

def Later (x : Nat) := ∃ y, x < y ∧ y ≤ 3*x+3 ∧ Mark y

namespace Check

open ResidueHits

def Reject (d r : Nat) :=
  ∀ k, Mark (d*k+(32*d+r)) → Later (d*k+(32*d+r))

private def game : LaneGrid.Check.Spec := ⟨2,3,0,0,0⟩

private def nearby (d r : Nat) (p : Point) : Option Clause :=
  if d ≤ p.a ∧ 32*d+r < p.b ∧ p.a ≤ 3*d ∧ p.b ≤ 3*(32*d+r)+3 ∧
      ((5 ∣ p.a ∧ 5 ∣ p.b) ∨ (20 ∣ p.a ∧ 20 ∣ p.b+1))
  then some [⟨p,false⟩]
  else none

def input (d r key : Nat) : Option Clause :=
  if key%8 = 1 then some [⟨⟨d,32*d+r⟩,true⟩]
  else if key%8 = 7 then nearby d r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {d r key k : Nat} {p : Point} {c : Clause}

private theorem absent (no : ¬ Later (d*k+(32*d+r))) (he : nearby d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold nearby at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change value 2 3 (p.a*k+p.b) ≠ 0
  intro z
  obtain ⟨lo,lt,up,le,dv⟩ := ok
  apply no
  refine ⟨p.a*k+p.b,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ lo) lt,?_,z,?_⟩
  · have b := Nat.mul_le_mul_right k up
    rw [Nat.mul_assoc] at b
    omega
  rcases dv with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (Nat.dvd_add (Nat.dvd_mul_right_of_dvd a k) b)
  right
  rw [Nat.add_assoc]
  exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd a k) b

private theorem initial (h : Mark (d*k+(32*d+r))) (no : ¬ Later (d*k+(32*d+r)))
    (he : input d r key = some c) : UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · cases he
    exact ⟨_,List.mem_singleton_self _,h.1⟩
  split at he
  · exact absent no he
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

theorem Reject.apply {x : Nat} (h : Reject d r) (lo : 32*d ≤ x)
    (rem : x%d = r) (m : Mark x) : Later x := by
  by_cases zero : d = 0
  · subst d
    simp only [Nat.mod_zero] at rem
    subst r
    simpa using h 0 (by simpa using m)
  have mult := Nat.mod_add_div x d
  have div : 32 ≤ x/d := (Nat.le_div_iff_mul_le (by omega)).mpr lo
  have eq : x = d*(x/d-32)+(32*d+r) := by
    rw [Nat.mul_sub, Nat.mul_comm d 32]
    have := Nat.mul_le_mul_left d div
    rw [Nat.mul_comm d 32] at this
    omega
  have larger := h (x/d-32) (eq ▸ m)
  rwa [← eq] at larger

end Check
end IMark.Long.Pulse.Even
