import IMark.Research.SparseFrontier
import IMark.Research.LaneCheck

/-!
# Testing for an odd left mark with at most one factor of three

The affine cells and move clauses use the LaneGrid checker. As in
PulseAfterCheck, a possible last centre is d*(k+64)+r for arbitrary k.
Here a single forbidden cell suffices if its tripled centre clears
the cutoff and its index is not divisible by nine.
-/

namespace IMark.Long.FirstEvent14.Mark

def Hit (x : Nat) := x%10 = 3 ∧ value 1 4 x = 0

def Found (L : Nat) := ∃ x, 2*L < 3*x+1 ∧ ¬ 45 ∣ x+2 ∧ Hit x

namespace Check

open ResidueHits

def Reject (d r : Nat) :=
  ∀ k, Sparse.LastFive 1 4 (d*k+(64*d+r)) → Found (d*k+(64*d+r))

private def game : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

private def centre (d r : Nat) (p : Point) : Option Clause :=
  if d ≤ p.a ∧ 64*d+r < p.b ∧ 5 ∣ p.a ∧ 5 ∣ p.b
  then some [⟨p,false⟩]
  else none

private def marked (d r : Nat) (p : Point) : Option Clause :=
  if 2*d ≤ 3*p.a ∧ 2*(64*d+r) < 3*p.b+1 ∧ 10 ∣ p.a ∧ p.b%10 = 3 ∧
      ((15 ∣ p.a ∧ ¬ 15 ∣ p.b+2) ∨ (45 ∣ p.a ∧ ¬ 45 ∣ p.b+2))
  then some [⟨p,false⟩]
  else none

def input (d r key : Nat) : Option Clause :=
  if key = 1 then some [⟨⟨d,64*d+r⟩,true⟩]
  else if key%8 = 1 then marked d r (point (key/8))
  else if key%8 = 7 then centre d r (point (key/8))
  else LaneGrid.Check.standard game (point (key/8)) (key%8)

variable {d r key k : Nat} {p : Point} {c : Clause}

private theorem cleared (h : Sparse.LastFive 1 4 (d*k+(64*d+r)))
    (he : centre d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold centre at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  obtain ⟨lo,lt,a,b⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change value 1 4 (p.a*k+p.b) ≠ 0
  exact h.2.2 _ (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ lo) lt)
    (Nat.dvd_add (Nat.dvd_mul_right_of_dvd a k) b)

private theorem readable (no : ¬ Found (d*k+(64*d+r))) (he : marked d r p = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold marked at he
  split at he <;> try contradiction
  rename_i ok
  cases he
  obtain ⟨lo,lt,a,b,dv⟩ := ok
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change value 1 4 (p.a*k+p.b) ≠ 0
  intro z
  apply no
  have l := Nat.mul_le_mul_right k lo
  rw [Nat.mul_assoc,Nat.mul_assoc] at l
  have q := Nat.dvd_mul_right_of_dvd a k
  refine ⟨_,by omega,?_,by omega,z⟩
  rcases dv with ⟨d₁,d₂⟩ | ⟨d₁,d₂⟩ <;>
    have := Nat.dvd_mul_right_of_dvd d₁ k <;> omega

private theorem initial (h : Sparse.LastFive 1 4 (d*k+(64*d+r)))
    (no : ¬ Found (d*k+(64*d+r))) (he : input d r key = some c) :
    UnitProof.Holds (LaneGrid.Check.truth game k) c := by
  unfold input at he
  split at he
  · cases he
    exact ⟨_,List.mem_singleton_self _,h.2.1⟩
  split at he
  · exact readable no he
  split at he
  · exact cleared h he
  exact LaneGrid.Check.standard_sound (s := game)
    (by change Rank.Star 1 4; unfold Rank.Star; omega) he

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
    (rem : x%d = r) (m : Sparse.LastFive 1 4 x) : Found x := by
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
end IMark.Long.FirstEvent14.Mark
