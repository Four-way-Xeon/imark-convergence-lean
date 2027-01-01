import IMark.Research.RayWeightSeparation
import IMark.Research.RayWeightBlocks

/-!
# Frequent errors in any automatic predictor separating one and two

Any high weight yields an interval whose length grows with the square
root of the weight. Throughout this interval the distance to the next
error of a fixed N-state predictor is at most 5(2n²+54n), n=275bN+1.
This applies to any output map f separating game values one and two,
even if only a single bit is predicted.
-/

namespace IMark.Long.OffsetGrid.WeightAccuracy

open Rank GrowthWeight Complexity ConePhase

variable {u v b N L x r : Nat} {f F : Nat → Nat}

def gap (b N : Nat) := 5*span (scale b N)

/-- All errors can be taken in the same residue class as the large
weight x. The witness interval and the errors lie strictly below x. -/
theorem window (g : Star u v) (M : DigitMachine b N F) (hb : 1 < b)
    (sep : f 1 ≠ f 2) (len : span (scale b N) ≤ L)
    (high : 20000000*L^2 ≤ weight u v x) :
    ∃ a, 5*L < a ∧ a+5*L < x ∧ ∀ y, a ≤ y → y+gap b N ≤ a+5*L →
      ∃ z, y < z ∧ z ≤ y+gap b N ∧ z%5=x%5 ∧ F z ≠ f (value u v z) := by
  let n := scale b N
  have hn : 0 < n := Nat.succ_pos _
  have lt : 0 < L := by change span n ≤ L at len;unfold span at len;omega
  obtain ⟨a,lo,hi,res,word⟩ := word_of_weight g lt high
  refine ⟨a,lo,hi,?_⟩
  intro y start stop
  let i := (y-a)/5
  have large : 108*n ≤ a+i := by change span n ≤ L at len;unfold span at len;omega
  obtain ⟨t,pos,bound,bad⟩ := mismatch M hb sep rfl large (a+5*i)
  change y+5*span n ≤ a+5*L at stop
  change t ≤ span n at bound
  refine ⟨a+5*i+5*t,by unfold i;omega,by change _ ≤ y+5*span n;unfold i;omega,by omega,?_⟩
  have eq := word (i+t) (by omega) (by unfold i;omega)
  rw [show a+5*(i+t)=a+5*i+5*t by omega,← Nat.add_assoc] at eq
  rw [eq]
  exact bad

theorem errors (g : Star u v) (M : DigitMachine b N F) (hb : 1 < b)
    (sep : f 1 ≠ f 2) (high : Heavy u v r) (A T : Nat) :
    ∃ a, A ≤ a ∧ ∀ y, a ≤ y → y ≤ a+T →
      ∃ z, y < z ∧ z ≤ y+gap b N ∧ z%5=r ∧ F z ≠ f (value u v z) := by
  let L := A+T+span (scale b N)
  obtain ⟨x,res,hw⟩ := high (20000000*L^2)
  obtain ⟨a,lo,_,all⟩ := window g M hb sep (L := L) (by unfold L;omega) (Nat.le_of_lt hw)
  refine ⟨a,by unfold L at lo;omega,?_⟩
  intro y left right
  obtain ⟨z,l,h,e,bad⟩ := all y left (by unfold L gap;omega)
  exact ⟨z,l,h,e.trans res,bad⟩

/-- The same residue r works for *all* bases, machines, and codings
that separate one from two. -/
theorem repeated (g : Star u v) (high : Unbounded u v) :
    ∃ r, r < 5 ∧ ∀ b N (F f : Nat → Nat), 1 < b → DigitMachine b N F → f 1 ≠ f 2 →
      ∀ A T, ∃ a, A ≤ a ∧ ∀ y, a ≤ y → y ≤ a+T →
        ∃ z, y < z ∧ z ≤ y+gap b N ∧ z%5=r ∧ F z ≠ f (value u v z) := by
  obtain ⟨r,h⟩ := WeightPrefix.heavy_of_unbounded high
  exact ⟨r,h.small,fun _ _ _ _ hb M sep => errors g M hb sep h⟩

end IMark.Long.OffsetGrid.WeightAccuracy
