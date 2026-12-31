import IMark.Research.SparseAlignedBox
import IMark.Research.FiveTest

/-!
# Balanced samples and convergence

A uniform bound implies a bounded tail of weights, hence the
sub-square-root condition. In the other direction the two starred
games only need cheap weights on arbitrarily late balanced samples
in the smooth orbit of five to force pointwise convergence.
-/

namespace IMark.Long.Aligned

open Rank OffsetGrid

variable {u v n c : Nat}

theorem paper_weight (g : Star u v) (hc : PaperBound u v c) (hn : c+4 ≤ n) :
    weight u v n ≤ (c-v)/5+1 := by
  have h₅ : u+v = 5 := by unfold Star at g; omega
  have hv := hc.1
  by_cases good : weight u v n ≤ (c-v)/5+1
  · exact good
  have := OffsetGrid.bound g.pos.1 g.pos.2 h₅ hc (Nat.lt_of_not_ge good) (by omega)
  omega

theorem subroot_of_paper (g : Star u v) (hc : PaperBound u v c) : Subroot u v := by
  let r := (c-v)/5+1
  intro K
  refine ⟨K*(r*r)+c+4,?_⟩
  intro n hn
  have hw : weight u v n ≤ r := paper_weight g hc (by omega)
  have := Nat.mul_le_mul_left K (Nat.mul_le_mul hw hw)
  omega

/-- The smooth ray through five alone suffices. Only arbitrarily
late annuli are tested, with no condition on the intervening ones. -/
theorem pointwise_of_samples (g : Star u v)
    (cheap : ∀ B, ∃ R, B ≤ R ∧ ∀ a b, R*R < 3*(2^a*3^b) →
      2^a*3^b ≤ 2*(R*R) → weight u v (2^a*3^b*5) < R) :
    Pointwise u v := by
  apply (Stars.pointwise_iff_five g).mpr
  intro N
  obtain ⟨R,hr,low⟩ := cheap (6*N+1)
  rcases peak_or_hit u v 5 (show 0 < R by omega) with ⟨a,b,lo,hi,peak⟩|⟨i,j,lo,_,hit⟩
  · exact False.elim (Nat.not_lt_of_ge peak (low a b lo hi))
  exact ⟨5*(2^i*3^j),by omega,Nat.dvd_mul_right _ _,hit⟩

/-- It is enough to check the rate 2*w² < 2^a*3^b on this orbit. -/
theorem pointwise_of_orbit_rate (g : Star u v) {A : Nat}
    (rate : ∀ a b, A ≤ 2^a*3^b →
      2*(weight u v (2^a*3^b*5)*weight u v (2^a*3^b*5)) < 2^a*3^b) :
    Pointwise u v := by
  apply pointwise_of_samples g
  intro B
  let R := B+3*A+1
  refine ⟨R,by unfold R; omega,?_⟩
  intro a b lo hi
  have hR : 3*A < R := by unfold R; omega
  have := Nat.le_mul_of_pos_left R (show 0 < R by omega)
  by_cases h : weight u v (2^a*3^b*5) < R
  · exact h
  have le := Nat.le_of_not_lt h
  exact False.elim (Nat.not_le_of_lt (rate a b (by omega)) (Nat.le_trans hi
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul le le))))

theorem Subroot.pointwise (h : Subroot u v) (g : Star u v) : Pointwise u v := by
  apply (Stars.pointwise_iff_five g).mpr
  intro N
  obtain ⟨i,j,_,_,lo,hz⟩ := h.multiples (by decide : 0 < 5) 0 N
  exact ⟨5*(2^i*3^j),by omega,Nat.dvd_mul_right _ _,hz⟩

end IMark.Long.Aligned
