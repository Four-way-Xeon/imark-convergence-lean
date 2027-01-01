import IMark.Research.RayInterlace14
import IMark.Research.SparseGenerate

/-!
# The exact four-centre table

The two division edges exclude a double loss within either pair of
centres. The interlacing theorem excludes four wins. All eight outcomes
left by those restrictions actually occur in the initial segment.
-/

namespace IMark.Long.FirstEvent14.Interlace

open Tracks
open Drift (Z)

/-- True means a losing heap. The coordinates are in the order of
the four alternatives in `collision`. -/
def Occurs (a b c d : Bool) : Prop :=
  ∃ x, Pair x ∧ (Z ((3*x+1)/2) ↔ a) ∧ (Z (3*x+1) ↔ b) ∧
    (Z (2*x+4) ↔ c) ∧ (Z (6*x+12) ↔ d)

private def rows : List Sparse.Line :=
  (sparse% 1 4 from 147456 length 12 seeds 0,0).1

private def prefixRow := Sparse.get rows (rows.length-1)

private def readAt (x : Nat) := prefixRow.bits.testBit x

private theorem read_iff (x : Nat) (hx : x ≤ 21390) : Z x ↔ readAt x := by
  have h : Sparse.Known 1 4 prefixRow :=
    Sparse.checked_sound (ls := rows) (by decide) (by decide) (by decide +kernel) _
  have start : prefixRow.start = 0 := by decide +kernel
  have size : 21390 < prefixRow.size := by decide +kernel
  have q := h x (by omega)
  rw [start,Nat.zero_add] at q
  exact q.symm

private def exampleAt (a b c d : Bool) : Nat :=
  [0,243,133,0,373,83,63,0,3563,403,123,0,0,0,0,0][
    8*a.toNat+4*b.toNat+2*c.toNat+d.toNat]?.getD 0

private theorem examples :
    ∀ a b c d : Bool, ((a ∨ b ∨ c ∨ d) ∧ ¬(a ∧ b) ∧ ¬(c ∧ d)) →
      let x := exampleAt a b c d
      x ≤ 3563 ∧ x%10=3 ∧ readAt x ∧ readAt (2*x-3) ∧
        readAt ((3*x+1)/2)=a ∧ readAt (3*x+1)=b ∧
        readAt (2*x+4)=c ∧ readAt (6*x+12)=d := by decide +kernel

theorem exact_table (a b c d : Bool) :
    Occurs a b c d ↔ (a ∨ b ∨ c ∨ d) ∧ ¬(a ∧ b) ∧ ¬(c ∧ d) := by
  constructor
  · rintro ⟨x,p,ha,hb,hc,hd⟩
    have res := p.1.1
    rw [← ha,← hb,← hc,← hd]
    refine ⟨collision p,?_,?_⟩
    · rintro ⟨l,r⟩
      apply quotient_ne (d := 2) (.inl rfl) (by omega) _ l
      rwa [show 2*((3*x+1)/2)=3*x+1 by omega]
    · rintro ⟨l,r⟩
      apply quotient_ne (d := 3) (.inr rfl) (by omega) _ l
      rwa [show 3*(2*x+4)=6*x+12 by omega]
  · intro h
    obtain ⟨le,r,u,v,wa,wb,wc,wd⟩ := examples a b c d h
    refine ⟨exampleAt a b c d,
      ⟨⟨r,(read_iff _ (by omega)).mpr u⟩,(read_iff _ (by omega)).mpr v⟩,?_,?_,?_,?_⟩
    · exact (read_iff _ (by omega)).trans (Bool.eq_iff_iff.mp wa)
    · exact (read_iff _ (by omega)).trans (Bool.eq_iff_iff.mp wb)
    · exact (read_iff _ (by omega)).trans (Bool.eq_iff_iff.mp wc)
    · exact (read_iff _ (by omega)).trans (Bool.eq_iff_iff.mp wd)

end IMark.Long.FirstEvent14.Interlace
