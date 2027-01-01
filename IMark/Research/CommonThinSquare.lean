import IMark.Research.CommonThinShell
import IMark.Research.RayScaleSquare

/-!
# A square-law test for at least one pointwise game

The same common winning sequence distinguishes two failures from
pointwise convergence in either game. The additive endpoint loss in
the general count estimate disappears after the first sixteen heaps.
-/

namespace IMark.Long.CommonThin

open Density Rank Cascade.ScaleCost

variable {k j N : Nat}

private theorem tight {u v : Nat} (g : Star u v) (h : 16 ≤ N) :
    5*count u v 0 N ≤ 2*N := by
  have b : count u v 0 16=5 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have p := count_le g 16 (N-16)
  have e := total_add (mark u v) 0 16 (N-16)
  rw [Nat.add_sub_of_le h,Nat.zero_add] at e
  unfold count at *
  omega

theorem lower14 (p : Pointwise 1 4) (hk : 1 ≤ k) (big : 3^(58*k) ≤ N) :
    N+k*k ≤ 5*wins 0 N := by
  have lo : 16 ≤ N := Nat.le_trans (by decide : 16 ≤ 3^3) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)) big)
  have := tight (.inr ⟨rfl,rfl⟩ : Star 2 3) lo
  have := square14 p hk big
  have := joint_lower 0 N
  omega

theorem lower23 (p : Pointwise 2 3) (hk : 1 ≤ k) (big : 3^(82*k) ≤ N) :
    N+k*k ≤ 5*wins 0 N := by
  have lo : 16 ≤ N := Nat.le_trans (by decide : 16 ≤ 3^3) (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)) big)
  have := tight (.inl ⟨rfl,rfl⟩ : Star 1 4) lo
  have := square23 p hk big
  have := joint_lower 0 N
  omega

theorem square (p : Pointwise 1 4 ∨ Pointwise 2 3) (hk : 1 ≤ k) (big : 3^(82*k) ≤ N) :
    N+k*k ≤ 5*wins 0 N := by
  rcases p with p|p
  · exact lower14 p hk (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) big)
  · exact lower23 p hk big

theorem either_iff :
    (Pointwise 1 4 ∨ Pointwise 2 3) ↔
      ∀ k, 1 ≤ k → 3^(82*k)+k*k ≤ 5*wins 0 (3^(82*k)) := by
  refine ⟨fun p k hk => square p hk (Nat.le_refl _),?_⟩
  intro law
  apply Classical.byContradiction
  intro no
  have s := failure_iff.mp ⟨fun p => no (.inl p),fun p => no (.inr p)⟩
  obtain ⟨C,h⟩ := s.prefix
  let k := C*82+1
  have l := law k (by unfold k;omega)
  have b := h (82*k)
  rw [← Nat.mul_assoc] at b
  have more := Nat.mul_lt_mul_of_pos_right (by unfold k;omega : C*82<k) (by unfold k;omega : 0<k)
  omega

/-- No convergence hypothesis is needed for a logarithmic lower bound. -/
theorem usual (big : 3^j ≤ N) : N+100*j ≤ 5*wins 0 N+102914 := by
  have := unconditional (.inl ⟨rfl,rfl⟩ : Star 1 4) big
  have := unconditional (.inr ⟨rfl,rfl⟩ : Star 2 3) big
  have := joint_lower 0 N
  omega

end IMark.Long.CommonThin
