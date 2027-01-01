import IMark.Research.RayRead14
import IMark.Research.RaySample23
import IMark.Research.SparseGenerate

/-!
# A common numerical example for the two primitive-label bounds

These two true centre values are checked with the sparse recurrence.
The catalogue inequalities, not extrapolation of the finite prefix,
then exclude every catalogue with all its labels at most 100000.
-/

namespace IMark.Long.SparseWaves.Sample

open Sparse (Line)

private def rows14 : List Line :=
  (sparse% 1 4 from 4500050 length 12 seeds 0,0).1

private def rows23 : List Line :=
  (sparse% 2 3 from 18000010 length 12 seeds 0,0).1

private def point14 := Sparse.get rows14 0
private def point23 := Sparse.get rows23 0

theorem first_value : value 1 4 2250025 = 0 := by
  have known : Sparse.Known 1 4 point14 :=
    Sparse.checked_sound (ls := rows14) (by decide) (by decide) (by decide +kernel) 0
  have checked : point14.start ≤ 2250025 ∧ 2250025-point14.start < point14.size ∧
      point14.bits.testBit (2250025-point14.start) = true := by decide +kernel
  have h := (known _ checked.2.1).mp checked.2.2
  rwa [Nat.add_sub_cancel' checked.1] at h

theorem second_value : value 2 3 9000005 = 0 := by
  have known : Sparse.Known 2 3 point23 :=
    Sparse.checked_sound (ls := rows23) (by decide) (by decide) (by decide +kernel) 0
  have checked : point23.start ≤ 9000005 ∧ 9000005-point23.start < point23.size ∧
      point23.bits.testBit (9000005-point23.start) = true := by decide +kernel
  have h := (known _ checked.2.1).mp checked.2.2
  rwa [Nat.add_sub_cancel' checked.1] at h

theorem exclude14 {S : Nat → Prop} (h : RayCode14.Represents S (value 1 4)) :
    ∃ r, S r ∧ 100000 < r := by
  obtain ⟨r,L,e,lo,_,upper,_⟩ := RayCode14.Read.extrema h
  have low : 2250025 ≤ L := Nat.le_of_not_gt fun lt =>
    lo.2.2 _ lt (by decide) first_value
  exact ⟨r,e,by omega⟩

theorem exclude23 {S : Nat → Prop} (h : RayCode23.Represents S (value 2 3)) :
    ∃ r, S r ∧ 100000 < r := by
  obtain ⟨r,L,e,lo,_,upper,_⟩ := RayCode23.Read.extrema h
  have low : 9000005 ≤ L := Nat.le_of_not_gt fun lt =>
    lo.2.2 _ lt (by decide) second_value
  exact ⟨r,e,by omega⟩

end IMark.Long.SparseWaves.Sample
