import IMark.Research.SparseRayResults
import IMark.Research.SparseRange23
import IMark.Research.IndependentGaps
import IMark.Research.GapExpansionStars

/-!
# A short reset projecting deep into a long reset-free interval

The two previously certified windows near T and 3T yield a comparison
without any convergence assumption. Set x = T - 766994. The zero
outcomes merge after exactly 11 steps at 3x, but need 1712026 at x.
For the width-28 reset signal the nearest hits around x are 1437481
steps to the left and 1711998 steps to the right.

The closed interval between the consecutive reset hits near 3T
projects strictly inside the open gap between the hits near T.
-/

namespace IMark.Long.Sparse.Nested

open Rank IMark.Gaps

abbrev signal := resetBit 2 3 0

def x := rayCenter - 766994

private theorem star : Star 2 3 := .inr ⟨rfl,rfl⟩

private theorem eqx : x = rayStart+1437480 := by decide +kernel
private theorem eq3 : 3*x = tripleStart-1 := by decide +kernel

/-- Three exact delays at two starts related by a legal division. -/
theorem delays (c : Nat) :
    (LocalBound 2 3 (3*x) c ↔ 11 ≤ c) ∧
    (LocalBound 2 3 x c ↔ 1712026 ≤ c) ∧
    (FullBound 2 3 x c ↔ 1712028 ≤ c) := by
  rw [eq3,eqx]
  exact ⟨(triple_adjacent23 c).1,ray_interval23 _ (by decide) c,
    ray_full_interval23 _ (by decide) c⟩

private theorem bit {n : Nat} (hn : 3 ≤ n) :
    signal n = true ↔ LocalBound 2 3 n 28 := by
  rw [signal,resetBit,resets_iff star,reset_iff star,local_iff star hn]
  rfl

def Consecutive (l h : Nat) := signal l = true ∧ signal h = true ∧
  ∀ n, l < n → n < h → signal n = false

theorem base : Consecutive (rayStart-1) (rayStart+3149478) := by
  have large : 4 ≤ rayStart := by decide +kernel
  refine ⟨(bit (by omega)).mpr ((ray_adjacent23 _).1.mpr (by decide)),
    (bit (by omega)).mpr ((ray_interval23 _ (by decide) _).mpr (by decide)),?_⟩
  intro n lo hi
  have low : rayStart ≤ n := by omega
  apply Bool.eq_false_iff.mpr
  intro hit
  have fail := (bit (by omega)).mp hit
  have t := ray_interval23 (n-rayStart) (by omega) 28
  rw [Nat.add_sub_of_le low] at t
  have := t.mp fail
  omega

theorem top : Consecutive (3*x) (tripleStart+3926073) := by
  have large : 4 ≤ tripleStart := by decide +kernel
  rw [eq3]
  refine ⟨(bit (by omega)).mpr ((triple_adjacent23 _).1.mpr (by decide)),
    (bit (by omega)).mpr ((triple_interval23 _ (by decide) _).mpr (by decide)),?_⟩
  intro n lo hi
  have low : tripleStart ≤ n := by omega
  apply Bool.eq_false_iff.mpr
  intro hit
  have fail := (bit (by omega)).mp hit
  have t := triple_interval23 (n-tripleStart) (by omega) 28
  rw [Nat.add_sub_of_le low] at t
  have := t.mp fail
  omega

/-- Even the two successful endpoints map to unsuccessful positions. -/
theorem projection {n : Nat} (lo : 3*x ≤ n) (hi : n ≤ tripleStart+3926073) :
    rayStart+1437480 ≤ n/3 ∧ n/3 ≤ rayStart+2746171 ∧ signal (n/3) = false := by
  rw [eqx] at lo
  have first : rayStart+1437480 ≤ n/3 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by rwa [Nat.mul_comm])
  have last : n/3 ≤ rayStart+2746171 := Nat.le_trans (Nat.div_le_div_right hi) (by decide +kernel)
  exact ⟨first,last,base.2.2 _ (by omega) (by omega)⟩

theorem exact_forward (K : Nat) :
    (∃ m, x ≤ m ∧ m ≤ x+K ∧ signal m = true) ↔ 1711998 ≤ K := by
  rw [eqx]
  constructor
  · rintro ⟨m,lo,hi,hit⟩
    by_cases far : rayStart+3149478 ≤ m
    · omega
    rw [base.2.2 _ (by omega) (by omega)] at hit
    contradiction
  exact fun le => ⟨_,by omega,by omega,base.2.1⟩

theorem exact_backward (K : Nat) :
    (∃ m, m ≤ x ∧ x ≤ m+K ∧ signal m = true) ↔ 1437481 ≤ K := by
  have pos : 0 < rayStart := by decide +kernel
  rw [eqx]
  constructor
  · rintro ⟨m,lo,hi,hit⟩
    by_cases far : m ≤ rayStart-1
    · omega
    rw [base.2.2 _ (by omega) (by omega)] at hit
    contradiction
  exact fun le => ⟨_,by omega,by omega,base.1⟩

theorem lower_close {K : Nat} (h : Close signal 3 K) : 1437481 ≤ K := by
  obtain ⟨m,hit,lo,hi⟩ := h _ top.1
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at lo hi
  by_cases left : m ≤ x
  · exact (exact_backward K).mp ⟨m,left,lo,hit⟩
  have := (exact_forward K).mp ⟨m,by omega,hi,hit⟩
  omega

theorem lower_projects {K : Nat} (h : Projects signal 3 K) : 1711998 ≤ K := by
  obtain ⟨m,lo,hi,hit⟩ := h _ top.1
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at lo hi
  exact (exact_forward K).mp ⟨_,lo,hi,hit⟩

end IMark.Long.Sparse.Nested
