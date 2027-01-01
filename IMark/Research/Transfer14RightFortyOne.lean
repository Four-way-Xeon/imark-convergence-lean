import IMark.Research.Transfer14RightFortyOneBook
import IMark.Research.Transfer14RightFortyOneModel
import IMark.Research.Transfer14Single60Window
import IMark.Research.TernarySamples23

/-!
# A single progression of true zeros decides the pointwise criterion

In the second game, arbitrarily late zeros at 60m+41 are equivalent
to pointwise convergence. A finite empty sample window suffices for
permanent disagreement. This does not assert that such a window occurs.
-/

namespace IMark.Long.RightFortyOne

open Rank IMark.Ternary

variable {n m N b : Nat}

private theorem star : Star 2 3 := .inr ⟨rfl,rfl⟩

/-- The locator uses the divisors of 288 and bounded additive errors. -/
theorem locate (hn : 29 ≤ n) (z : value 2 3 (5*n) = 0) : Located n := by
  apply Classical.byContradiction
  intro no
  let w : Attempt := ⟨(5*n-144)/144,144+(5*n-144)%144,n,by omega,
    by omega,by omega,z,no⟩
  exact impossible w.models

/-- A late right hit would require the even left event indexed by
3m+2. The ray law requires divisibility by three. -/
theorem excluded (h : Rays.Law b) (hm : b ≤ m) : ¬ Hit m := by
  intro hit
  have right : Waves23.R (5*(12*m+8)) := by
    change value 2 3 (5*(12*m+8)+1) = 0
    rw [show 5*(12*m+8)+1 = 60*m+41 by omega]
    exact hit
  have left := ((h.right _ (by omega)).mp right).2
  rw [show 5*((12*m+8)/2) = 10*(3*m+2) by omega] at left
  have := ((h.even (3*m+2) (by omega)).mp left).1
  omega

theorem eventual (failure : ¬ Pointwise 2 3) : ∃ B, ∀ m, B ≤ m → ¬ Hit m := by
  obtain ⟨b,h⟩ := Phase23.failure_iff_rays.mp failure
  exact ⟨b,fun _ hm => excluded h hm⟩

/-- The cutoff is in the original heap coordinate. -/
def cutoff (N : Nat) := 5*(144*N+12)

/-- The inclusive endpoint is in sample indices. -/
def endpoint (N : Nat) := 6912*N+1148

private theorem zero : Hit 0 := by
  have opening := Sparse.base_sound (u := 2) (v := 3) (n := 64) (x := 0xc606318c6230863)
    (by decide) (by decide) (by decide +kernel)
  exact (opening 41 (by decide)).mp (by decide +kernel)

/-- One centre anywhere beyond the cutoff supplies a sample inside
the specified finite window. -/
theorem window (exists_center : ∃ x, cutoff N ≤ x ∧ 5 ∣ x ∧ value 2 3 x = 0) :
    ∃ m, N ≤ m ∧ m ≤ endpoint N ∧ Hit m := by
  by_cases small : N = 0
  · subst N
    exact ⟨0,by decide,by decide,zero⟩
  obtain ⟨_,lo,hi,⟨n,rfl⟩,z⟩ := (Predecessor.window23 _).mp exists_center
  unfold cutoff at lo hi
  obtain ⟨d,m,_,pos,cap,below,above,hit⟩ := locate (by omega) z
  have high := Nat.mul_le_mul_right m cap
  have low := Nat.le_mul_of_pos_left m pos
  exact ⟨m,by omega,by unfold endpoint; omega,hit⟩

theorem next (p : Pointwise 2 3) (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ endpoint N ∧ Hit m :=
  window ((Stars.pointwise_iff_five star).mp p _)

theorem pointwise_iff :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ value 2 3 (60*m+41) = 0 := by
  constructor
  · intro p N
    obtain ⟨m,lo,_,hit⟩ := next p N
    exact ⟨m,lo,hit⟩
  intro many
  apply Classical.byContradiction
  intro no
  obtain ⟨B,absent⟩ := eventual no
  obtain ⟨m,hm,hit⟩ := many B
  exact absent m hm hit

theorem bounded_iff :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ m ≤ 6912*N+1148 ∧ value 2 3 (60*m+41) = 0 := by
  refine ⟨next,fun h => pointwise_iff.mpr ?_⟩
  intro N
  obtain ⟨m,lo,_,z⟩ := h N
  exact ⟨m,lo,z⟩

theorem empty_window (absent : ∀ m, N ≤ m → m ≤ endpoint N → ¬ Hit m) :
    ∀ x, cutoff N ≤ x → 5 ∣ x → value 2 3 x ≠ 0 := by
  intro x lo dv z
  obtain ⟨m,a,b,hit⟩ := window (N := N) ⟨x,lo,dv,z⟩
  exact absent m a b hit

theorem persistent_iff : (∃ a, Sparse.Persistent 2 3 a) ↔
    ∃ N, ∀ m, N ≤ m → m ≤ 6912*N+1148 → value 2 3 (60*m+41) ≠ 0 := by
  rw [← Sparse.not_pointwise_iff star]
  constructor
  · intro failure
    obtain ⟨B,absent⟩ := eventual failure
    exact ⟨B,fun m hm _ => absent m hm⟩
  rintro ⟨N,absent⟩ p
  obtain ⟨m,lo,hi,hit⟩ := next p N
  exact absent m lo hi hit

/-- On the positive branch the sample has a whole interval of
ternary accumulation points. -/
theorem interior (p : Pointwise 2 3) : Interior Hit := by
  have full : IMark.GrowthScale.Interior 3 (fun n => value 2 3 (5*n) = 0) :=
    (Stars.pointwise_iff_interior star).mp p
  apply full.rational (N := 29) (D := 288) (E := 316) (by decide)
  intro x hx z
  obtain ⟨d,m,_,lo,hi,left,right,hit⟩ := locate hx z
  exact ⟨2,d,m,by decide,by decide,lo,hi,hit,by omega,right⟩

theorem interior_iff : Pointwise 2 3 ↔ Interior Hit :=
  ⟨interior,fun p => pointwise_iff.mpr (Train.visits_late p)⟩

end IMark.Long.RightFortyOne
