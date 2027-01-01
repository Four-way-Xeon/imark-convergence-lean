import IMark.Research.SmoothDropModel
import IMark.Research.ShiftCoverCount
import IMark.Research.GrowthSamples
import IMark.Research.ScaleChange

/-!
# A two-offset directed change test for unbounded projection weights

For x = 5*n the first and second tests use sample numbers n and n+2
in the first game, n and n+1 in the second. The general test takes
any positive x. A square of order N examines x times 2^i*3^j for
0 ≤ i,j < N. Arbitrarily large squares with no directed changes at
the two offsets characterize unbounded projection weights.

A paper bound gives an explicit density estimate on all progressions
of multiples, independent of the positive step.
-/

namespace IMark.Long.SmoothDrop

open GrowthSquare MultipleDensity ShiftCover Rank

variable {u v A B D c x n : Nat}

theorem seen_five (u n : Nat) : Seen u (5*n) ↔ ScaleChange.Rare u n := by
  unfold Seen ScaleChange.Rare ScaleChange.Bit
  rw [show 6*(5*n) = 30*n by omega]

theorem arrow_five (u n : Nat) : Arrow u (5*n) ↔ ScaleChange.Drop u n := by
  unfold Arrow ScaleChange.Drop
  rw [show 2*(5*n) = 5*(2*n) by omega,show 3*(5*n) = 5*(3*n) by omega,
    seen_five,seen_five,seen_five]

theorem pair_five (u n : Nat) :
    Pair u (5*n) ↔ ScaleChange.Drop u n ∨ ScaleChange.Drop u (n+(3-u)) := by
  unfold Pair step
  rw [← Nat.mul_add,arrow_five,arrow_five]

theorem rectangle (g : Star u v) (h : RectCover u v A B) :
    Cover (Pair u) (cap u * (2^A*3^B)) := by
  intro x hx
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  have hv : 5-u = v := by unfold Star at g; omega
  have hp : 0 < source u := by rcases hu with rfl|rfl <;> decide
  obtain ⟨i,hi,j,hj,z⟩ := h (source u*x) (Nat.mul_pos hp hx)
  have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨a,b,ab,p⟩ := of_anchor hu (Nat.mul_pos pos hx)
    (by unfold Z; rw [hv,Nat.mul_comm (2^i*3^j),← Nat.mul_assoc]; exact z)
  refine ⟨a+i,b+j,?_⟩
  rw [Nat.pow_add,Nat.pow_add,show 2^a*2^i*(3^b*3^j) = 2^a*3^b*(2^i*3^j) by ac_rfl]
  exact ⟨Nat.mul_le_mul ab (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right (by decide) hj)),by rwa [Nat.mul_assoc]⟩

theorem uniform (g : Star u v) (hc : PaperBound u v c) :
    Cover (Pair u) (cap u * (2*(scale v c)^2)) := by
  obtain ⟨a,b,up,rect⟩ := small_rectangle g.pos.1 g.pos.2 (by unfold Star at g; omega) hc
  intro x hx
  obtain ⟨i,j,le,z⟩ := rectangle g rect x hx
  exact ⟨i,j,Nat.le_trans le (Nat.mul_le_mul_left _ up),z⟩

theorem count_lower (g : Star u v) (hc : PaperBound u v c) (hd : 0 < D) (N : Nat) :
    N/(6 * cap u * (scale v c)^2) ≤ ShiftCover.count (Pair u) D N := by
  rw [show 6 * cap u * (scale v c)^2 = cap u * (2*(scale v c)^2)*3 by
    rw [show 6 = 2*3 by decide]; ac_rfl]
  exact (uniform g hc).count hd N

/-- Quantitative information directly on the sample numbers n. -/
theorem count_samples (g : Star u v) (hc : PaperBound u v c) (hd : 0 < D) (N : Nat) :
    N/(6 * cap u * (scale v c)^2) ≤ ShiftCover.count
      (fun m => ScaleChange.Drop u m ∨ ScaleChange.Drop u (m+(3-u))) D N := by
  have result := count_lower g hc (Nat.mul_pos (by decide : 0 < 5) hd) N
  unfold ShiftCover.count at *
  simp only [Nat.mul_assoc 5 D,pair_five] at result
  exact result

/-- In the unbounded case even a prescribed finite list of offsets
can be simultaneously free of marked samples in the square. -/
theorem blank (g : Star u v) (h : OffsetGrid.Unbounded u v) (N W : Nat) :
    ∃ x, 0 < x ∧ Everywhere (fun m => ∀ t, t ≤ W → ¬ Seen u (m+5*t)) x N := by
  obtain ⟨x,hx,all⟩ := ordinary_square g h (N+1) (30*6^N+30*W) 0
  refine ⟨x+5,by omega,?_⟩
  intro i j hi hj t ht
  let d := 2^i*3^j
  have lo : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have up : d ≤ 6^N := by
    unfold d
    rw [show 6 = 2*3 by decide,Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  let a := 30*d+30*t-ScaleChange.offset u
  have small : a ≤ 30*6^N+30*W := by unfold a; omega
  have side : place x (i+1) (j+1) = 6*(d*x) := by
    unfold place d
    rw [Nat.pow_succ,Nat.pow_succ,show 6 = 2*3 by decide]
    ac_rfl
  have eq : 6*(place (x+5) i j+5*t)-ScaleChange.offset u =
      place x (i+1) (j+1)+a := by
    rw [side]
    change 6*(d*(x+5)+5*t)-ScaleChange.offset u = _
    rw [Nat.mul_add d,Nat.mul_comm d 5]
    unfold a ScaleChange.offset
    omega
  have laws := all (i+1) (j+1) (by omega) (by omega) a small
  unfold Seen
  rw [eq]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ite_eq_left rfl]
    exact fun z => (by have := laws.mp z; unfold a ScaleChange.offset at *; omega)
  rw [ite_eq_right (by decide : ¬ 2 = 1)]
  exact fun z => z (laws.mpr (by unfold a ScaleChange.offset; omega))

def Quiet (u m : Nat) := ¬ Pair u m

theorem quiet_iff (g : Star u v) : Thick (Quiet u) ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro q
    apply Classical.byContradiction
    intro bounded
    have notDeep : ¬ Grid.Deep u v := by
      intro deep
      apply bounded
      apply OffsetGrid.deep_iff_unbounded.mp
      exact (OffsetGrid.deep_iff_exact g.pos.1 g.pos.2 (by unfold Star at g; omega)).mpr deep
    obtain ⟨k,box⟩ := covered_iff.mpr notDeep
    let M := cap u * (2^k*3^k)
    obtain ⟨x,hx,all⟩ := q (M+1)
    obtain ⟨i,j,le,z⟩ := rectangle (A := k) (B := k) g box x hx
    obtain ⟨hi,hj⟩ := exponents le
    exact all i j (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj) z
  intro h N
  obtain ⟨x,hx,all⟩ := blank g h N (3-u)
  refine ⟨x,hx,?_⟩
  intro i j hi hj z
  rcases z with z|z
  · exact all i j hi hj 0 (by omega) (by simpa using z.1)
  exact all i j hi hj (3-u) (Nat.le_refl _) z.1

theorem consequences (g : Star u v) (h : Thick (Quiet u)) :
    (¬ ∃ c, PaperBound u v c) ∧
    (∀ W, W^2 ≤ 540^2 * Complexity.factorCount u v W) ∧
    ∀ b, 1 < b → ¬ Complexity.Automatic b (value u v) :=
  GrowthWeight.unbounded_consequences g ((quiet_iff g).mp h)

end IMark.Long.SmoothDrop
