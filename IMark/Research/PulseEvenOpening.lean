import IMark.Research.PulseEvenCheck
import IMark.Research.SparseGenerate

/-!
# The opening for the even-indexed mark test

The last node of a sparse certificate recomputes an opening from
heap zero. Its first 49152 bits contain the whole short chain below,
as well as all four possible marks in the interval from 8 to 24.
-/

namespace IMark.Long.Pulse.Even.Opening

open Sparse

private def rows : List Line :=
  (sparse% 2 3 from 150000 length 12 seeds 0,0).1

private def initialBits := get rows (rows.length-1)

private theorem known : Known 2 3 initialBits :=
  checked_sound (by decide) (by decide) (ls := rows) (by decide +kernel) (rows.length-1)

private def chain : List Nat := [25,65,185,539,1620,4855,14560,43635]

private theorem mark {x : Nat} (h : x ∈ chain) : Mark x := by
  have good : ∀ y ∈ chain, y < initialBits.size ∧ initialBits.bits.testBit y = true ∧
      (5 ∣ y ∨ 20 ∣ y+1) := by decide +kernel
  obtain ⟨small,b,m⟩ := good x h
  have z := (known x small).mp b
  rw [show initialBits.start = 0 by decide +kernel,Nat.zero_add] at z
  exact ⟨z,m⟩

theorem early {n : Nat} (lo : 9 ≤ n) (hi : n ≤ 23040) :
    ∃ x, n ≤ x ∧ x ≤ 3*n ∧ Mark x := by
  by_cases h25 : n ≤ 25
  · exact ⟨25,h25,by omega,mark (by decide)⟩
  by_cases h65 : n ≤ 65
  · exact ⟨65,h65,by omega,mark (by decide)⟩
  by_cases h185 : n ≤ 185
  · exact ⟨185,h185,by omega,mark (by decide)⟩
  by_cases h539 : n ≤ 539
  · exact ⟨539,h539,by omega,mark (by decide)⟩
  by_cases h1620 : n ≤ 1620
  · exact ⟨1620,h1620,by omega,mark (by decide)⟩
  by_cases h4855 : n ≤ 4855
  · exact ⟨4855,h4855,by omega,mark (by decide)⟩
  by_cases h14560 : n ≤ 14560
  · exact ⟨14560,h14560,by omega,mark (by decide)⟩
  exact ⟨43635,by omega,by omega,mark (by decide)⟩

theorem gap : ¬ ∃ x, 8 ≤ x ∧ x ≤ 24 ∧ Mark x := by
  rintro ⟨x,lo,hi,z,m⟩
  have hg : x ∈ [10,15,19,20] := by simp; omega
  have none : ∀ y ∈ [10,15,19,20], y < initialBits.size ∧
      initialBits.bits.testBit y = false := by decide +kernel
  obtain ⟨small,b⟩ := none x hg
  have h := known x small
  rw [show initialBits.start = 0 by decide +kernel,Nat.zero_add,b] at h
  exact Bool.false_ne_true (h.mpr z)

end IMark.Long.Pulse.Even.Opening
