import IMark.Research.PulseRunsCheck
import IMark.Research.SparseGenerate

/-!
# Attained run lengths on heaps 6*n+5

The sparse graph is requested at twice the target coordinates.
Its first quotient window therefore covers the heaps of interest.
The checker verifies every node used by the graph and reads the
individual outcomes from that first window.
-/

namespace IMark.Long.Pulse.Sixth.Examples

open Sparse

private def Reads (u n len : Nat) (loss : Bool) (ls : List Line) :=
  let p := get ls 0
  checked u (5-u) ls = true ∧
    ∀ i ∈ List.range len, p.start ≤ 6*(n+i)+5 ∧ 6*(n+i)+5 < p.start+p.size ∧
      (p.bits.testBit (6*(n+i)+5-p.start) = true ↔ loss = true)

private instance (u n len : Nat) (loss : Bool) (ls : List Line) :
    Decidable (Reads u n len loss ls) := by unfold Reads; infer_instance

private theorem read {u n len : Nat} {loss : Bool} (g : u = 1 ∨ u = 2)
    (ls : List Line) (ok : Reads u n len loss ls) : Run u n len loss := by
  intro i hi
  let p := get ls 0
  obtain ⟨lo,up,e⟩ := ok.2 i (List.mem_range.mpr hi)
  have known : Known u (5-u) p := checked_sound (by omega) (by omega) ok.1 0
  have h := known (6*(n+i)+5-p.start) (by unfold p; omega)
  rw [show p.start+(6*(n+i)+5-p.start) = 6*(n+i)+5 by unfold p; omega] at h
  exact h.symm.trans e

private def loss14Data : List Line :=
  (sparse% 1 4 from 180948 length 24 seeds 0,0).1

set_option maxHeartbeats 4000000 in
theorem loss14 : Run 1 15079 2 true :=
  read (by decide) loss14Data (by decide +kernel)

private def win14Data : List Line :=
  (sparse% 1 4 from 25261020 length 108 seeds 0,0).1

set_option maxHeartbeats 4000000 in
theorem win14 : Run 1 2105085 9 false :=
  read (by decide) win14Data (by decide +kernel)

private def loss23Data : List Line :=
  (sparse% 2 3 from 357324 length 72 seeds 0,0).1

set_option maxHeartbeats 4000000 in
theorem loss23 : Run 2 29777 6 true :=
  read (by decide) loss23Data (by decide +kernel)

-- The requested interval starts at twelve times the sample index.
-- Its division by two contains all seven losing samples.
set_option maxHeartbeats 18000000 in
private def sevenData : List Line :=
  (sparse% 2 3 from 1045755322608 length 84 seeds 0,0).1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
theorem seven : Run 2 87146276884 7 true :=
  read (by decide) sevenData (by decide +kernel)

private def win23Data : List Line :=
  (sparse% 2 3 from 976596 length 72 seeds 0,0).1

set_option maxHeartbeats 4000000 in
theorem win23 : Run 2 81383 6 false :=
  read (by decide) win23Data (by decide +kernel)

end IMark.Long.Pulse.Sixth.Examples
