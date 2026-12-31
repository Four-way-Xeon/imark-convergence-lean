import IMark.Research.LaneCheck

/-!
# Halving a centre in the first game

Write the even centre as 144*k + 148 + 2*i with 0 ≤ i < 72.
The assumptions are a zero at its half and a gap in the two residues
at offsets ±2. The remaining clauses are the ordinary game clauses.
The parameter k is symbolic throughout.
-/

namespace IMark.Long.FlankHalf

open Tracks ResidueHits

def spec : LaneGrid.Check.Spec := ⟨1,4,0,0,0⟩

def Gap (m : Nat) : Prop :=
  ∀ x, m ≤ x+128 → x ≤ m+128 → flank 2 x m → value 1 4 x ≠ 0

private def absent (i : Nat) (p : Point) : Prop :=
  p.a = 144 ∧ 148+2*i ≤ p.b+128 ∧ p.b ≤ 148+2*i+128 ∧ flank 2 p.b (148+2*i)

private instance (i : Nat) (p : Point) : Decidable (absent i p) := by
  unfold absent flank
  infer_instance

private def input (i ref : Nat) : Option Clause :=
  let p : Point := ⟨ref/8/4096,ref/8%4096⟩
  if ref%8 = 1 then
    if absent i p then some [⟨p,false⟩] else none
  else if ref%8 = 7 then some [⟨⟨72,74+i⟩,true⟩]
  else LaneGrid.Check.standard spec p (ref%8)

def test (i : Nat) := UnitProof.check (input i)

theorem sound {i k : Nat} {steps : List Step}
    (hz : value 1 4 (72*k+(74+i)) = 0) (gap : Gap (144*k+(148+2*i)))
    (ok : test i steps = true) : False := by
  have initial : ∀ ref c, input i ref = some c →
      UnitProof.Holds (LaneGrid.Check.truth spec k) c := by
    intro ref c he
    simp only [input] at he
    split at he
    · split at he <;> try contradiction
      rename_i hp
      cases he
      unfold absent at hp
      refine ⟨⟨_,false⟩,List.mem_singleton_self _,?_⟩
      simp only [LaneGrid.Check.truth,spec,Point.atIndex,ite_false,Bool.false_eq_true]
      simp only at hp
      apply gap
      all_goals rw [hp.1]
      all_goals unfold flank at * <;> omega
    split at he
    · cases he
      exact ⟨⟨_,true⟩,List.mem_singleton_self _,by
        simpa [LaneGrid.Check.truth,spec,Point.atIndex] using hz⟩
    exact LaneGrid.Check.standard_sound (.inl ⟨rfl,rfl⟩) he
  exact UnitProof.sound initial (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp_all) ok

end IMark.Long.FlankHalf
