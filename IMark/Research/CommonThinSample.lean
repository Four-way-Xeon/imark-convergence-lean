import IMark.Research.CommonThinCount
import IMark.Research.SparseGenerate
import IMark.Research.SparseWavesCount

/-!
# An exact 164-heap example

The common-win count meets the general lower endpoint. The interval
itself therefore contains the guaranteed run of simultaneous errors.
-/

namespace IMark.Long.CommonThin

open Sparse SevenGrid SevenGrid.Left

private def rows14 : List Line := (sparse% 1 4 from 192000 length 600 seeds 0,0).1
private def rows23 : List Line := (sparse% 2 3 from 192000 length 600 seeds 0,0).1

private def read (r : List Line) (x : Nat) :=
  let p := Sparse.get r 1
  p.bits.testBit (x-p.start)

private theorem valid {u v x : Nat} {r : List Line}
    (hu : 0 < u) (hv : u < v) (h : checked u v r=true)
    (q : let p := Sparse.get r 1
      p.start ≤ 64001 ∧ 64166 < p.start+p.size)
    (l : 64001 ≤ x) (m : x ≤ 64166) : value u v x=0 ↔ read r x := by
  obtain ⟨a,b⟩ := q
  have t := checked_sound hu hv h 1 (x-(Sparse.get r 1).start) (by omega)
  rw [Nat.add_sub_cancel' (by omega : (Sparse.get r 1).start ≤ x)] at t
  exact t.symm

private def measure (x : Nat) :=
  if read rows14 x = false ∧ read rows23 x = false then 1 else 0

private theorem same (x : Nat) (l : 64001 ≤ x) (m : x ≤ 64166) : bit x=measure x := by
  have a := valid (u := 1) (v := 4) (r := rows14) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) l m
  have b := valid (u := 2) (v := 3) (r := rows23) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) l m
  simp only [bit,measure,Win,Left.A,Left.B,a,b,Bool.not_eq_true]

set_option maxRecDepth 4096 in
theorem sample_count : wins 64002 164=32 := by
  have eq : wins 64002 164 = Density.total measure 64002 164 :=
    SparseWaves.total_same (fun x a b => same x (by omega) (by omega))
  rw [eq]
  decide +kernel

theorem extremal (A : Nat) : wins 64002 164 ≤ wins A 164 := by
  rw [sample_count]
  have := floor A 164
  omega

theorem sample_mistakes :
    ∃ a, 64002 ≤ a ∧ a+2+5*23 < 64166 ∧ Shared a 23 :=
  mistakes (N := 164) (by rw [sample_count]; decide)

end IMark.Long.CommonThin
