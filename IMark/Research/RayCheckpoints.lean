import IMark.Research.Sparse
import IMark.Research.CascadeBand

/-!
# Three finite checkpoints for the initial loss

The candidate word is formed inside Lean, then independently checked
against all legal moves by the sparse origin test. Only the first 5004
heaps are used, including the four heaps after its last window start.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density PhaseDensity Sparse

variable {u v x n N : Nat}

private def insert (u v x i : Nat) :=
  if (u ≤ i && x.testBit (i-u)) || (v ≤ i && x.testBit (i-v)) ||
     (2 ∣ i && x.testBit (i/2)) || (3 ∣ i && x.testBit (i/3)) then x else x ||| (1 <<< i)

private def build (u v i x : Nat) : Nat → Nat
  | 0 => if i < 5004 then insert u v x i else x
  | k+1 => build u v (i+2^k) (build u v i x k) k

private def cost (x i : Nat) :=
  2 - ((x.testBit i).toNat + (x.testBit (i+1)).toNat + (x.testBit (i+2)).toNat +
    (x.testBit (i+3)).toNat + (x.testBit (i+4)).toNat)

private def Valid (u v x : Nat) : Prop :=
  baseOK u v 5004 x = true ∧ 70 ≤ total (cost x) 0 243 ∧
  77 ≤ total (cost x) 0 729 ∧ 1300 ≤ total (cost x) 0 5000

private instance (u v x : Nat) : Decidable (Valid u v x) := by unfold Valid; infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private theorem check (g : Star u v) : Valid u v (build u v 0 0 13) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem count_bits (h : Known u v ⟨0,5004,x⟩) (size : n+N ≤ 5000) :
    total (cost x) n N = total (deficit u v) n N := by
  have bits (i : Nat) (hi : i < 5004) : (x.testBit i).toNat = mark u v i := by
    have eq := h i hi
    change x.testBit i = true ↔ value u v (0+i) = 0 at eq
    rw [Nat.zero_add] at eq
    unfold mark
    simp only [← eq]
    cases x.testBit i <;> decide
  induction N generalizing n with
  | zero => rfl
  | succ N ih =>
    rw [total,total,ih (by omega),cost,bits _ (by omega),bits _ (by omega),
      bits _ (by omega),bits _ (by omega),bits _ (by omega)]
    simp [deficit,window,count,total,Nat.add_assoc]

theorem checkpoints (g : Star u v) :
    70 ≤ total (deficit u v) 0 243 ∧ 77 ≤ total (deficit u v) 0 729 ∧
    1300 ≤ total (deficit u v) 0 5000 := by
  obtain ⟨proof,lo,mid,hi⟩ := check g
  have valid := base_sound g.pos.1 g.pos.2 proof
  rw [count_bits valid (by decide : 0+243 ≤ 5000)] at lo
  rw [count_bits valid (by decide : 0+729 ≤ 5000)] at mid
  rw [count_bits valid (by decide : 0+5000 ≤ 5000)] at hi
  exact ⟨lo,mid,hi⟩

end IMark.Long.OutcomeLoss.Direction
