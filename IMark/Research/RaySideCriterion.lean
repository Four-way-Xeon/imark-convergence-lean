import IMark.Research.RaySideFirst
import IMark.Research.PlusSeven14Test

/-!
# A constant-one tail is equivalent to pointwise failure

The existing test at 30n+7 supplies the converse: under pointwise
convergence, arbitrarily late entries of that progression are zero.
In the other direction the constant-one theorem holds on the entire
residue class modulo five, not just this subprogression.
-/

namespace IMark.Long.Rank.Phase14.Tail

theorem two_iff :
    ¬Pointwise 1 4 ↔ ∃ B, ∀ m, B ≤ m → value 1 4 (5*m+2)=1 := by
  refine ⟨eventual_one,?_⟩
  rintro ⟨B,all⟩ yes
  obtain ⟨k,lo,hit⟩ := PlusSeven14.pointwise_iff.mp yes B
  have one := all (6*k+1) (by omega)
  rw [show 5*(6*k+1)+2=30*k+7 by omega] at one
  exact Nat.zero_ne_one ((show value 1 4 (30*k+7)=0 from hit).symm.trans one)

theorem seven_iff :
    ¬Pointwise 1 4 ↔ ∃ B, ∀ k, B ≤ k → value 1 4 (30*k+7)=1 := by
  constructor
  · intro fail
    obtain ⟨B,all⟩ := eventual_one fail
    refine ⟨B,?_⟩
    intro k lo
    rw [show 30*k+7=5*(6*k+1)+2 by omega]
    exact all _ (by omega)
  rintro ⟨B,all⟩ yes
  obtain ⟨k,lo,hit⟩ := PlusSeven14.pointwise_iff.mp yes B
  exact Nat.zero_ne_one ((show value 1 4 (30*k+7)=0 from hit).symm.trans (all k lo))

/-- A single finite interval without a zero gives a tail of exact ones. -/
theorem after_gap (N : Nat)
    (gap : ∀ k, N ≤ k → k ≤ PlusSeven14.last N → value 1 4 (30*k+7) ≠ 0) :
    ∃ B, ∀ m, B ≤ m → value 1 4 (5*m+2)=1 := by
  apply eventual_one
  intro yes
  obtain ⟨k,lo,hi,hit⟩ := PlusSeven14.bounded_iff.mp yes N
  exact gap k lo hi hit

end IMark.Long.Rank.Phase14.Tail
