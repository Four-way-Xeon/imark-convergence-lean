import IMark.Research.Transfer14RightTwentyBook
import IMark.Research.Transfer14RightTwentyModel
import IMark.Research.Transfer14RightCriterion
import IMark.Research.Transfer14LeftStepWindows
import IMark.Research.Later23

/-!
# Unconditional occurrences at 20j+1 and the resulting period test

Any special zero from Later23.interval forces a nearby hit on the
single progression. Thus for D dividing 20 the right sample cannot
have an ordinary tail. If this sample is ultimately periodic, the
positive branch of the period criterion is the only one possible.
-/

namespace IMark.Long.RightTwenty

open Neighbours23 Neighbours23.Reverse
open SamplePeriod (Tail)

variable {x D A p : Nat}

/-- Both possible kinds of marked zero use the same table. -/
theorem locate (hx : 36 ≤ x) (marked : Later23.Marked x) : Near x := by
  apply Classical.byContradiction
  intro no
  rcases marked with ⟨z,dv|last⟩
  · let b := (x-36)/36
    let t := 2*(36+(x-36)%36)
    have live : enabled t := by unfold enabled t; omega
    have align : b%5 = phase t := by unfold phase t b; omega
    have eq : x = 36*b+(t/2-t%2) := by unfold t b; omega
    let w : Attempt := ⟨b,t,x,live,align,eq,z,no⟩
    exact impossible w.models
  let b := (x-35)/36
  let t := 2*(36+(x-35)%36)+1
  have live : enabled t := by unfold enabled t; omega
  have align : b%5 = phase t := by unfold phase t b; omega
  have eq : x = 36*b+(t/2-t%2) := by unfold t b; omega
  let w : Attempt := ⟨b,t,x,live,align,eq,z,no⟩
  exact impossible w.models

/-- Every interval of these sample indices contains a losing heap.
There is no convergence or weight assumption. -/
theorem interval (N : Nat) : ∃ j, N ≤ j ∧ j ≤ 72*N+284 ∧ Z (20*j+1) := by
  obtain ⟨x,lo,hi,hit⟩ := Later23.interval (N := 20*N+65) (by omega)
  obtain ⟨j,a,b,z⟩ := locate (by omega) hit
  exact ⟨j,by omega,by omega,z⟩

/-- A common form of the bound for every divisor of twenty. -/
theorem divisor_interval (dv : D ∣ 20) (N : Nat) :
    ∃ j, N ≤ j ∧ j ≤ (20/D)*(72*N+284) ∧ Z (D*j+1) := by
  have eq := Nat.mul_div_cancel' dv
  have pos := Nat.pos_of_mul_pos_left (by omega : 0 < D*(20/D))
  obtain ⟨j,lo,hi,z⟩ := interval N
  refine ⟨20/D*j,Nat.le_trans lo (Nat.le_mul_of_pos_left _ pos),
    Nat.mul_le_mul_left _ hi,?_⟩
  rwa [← Nat.mul_assoc,eq]

/-- Unbounded weights rule out every ultimate period of this sample. -/
theorem bounded (dv : D ∣ 20) (h : Tail 2 3 D 1 A p) (hp : 0 < p) :
    ¬ OffsetGrid.Unbounded 2 3 := by
  intro high
  have hd := Nat.pos_of_dvd_of_pos dv (by decide)
  have eq := Nat.mul_div_cancel' dv
  have pos := Nat.pos_of_mul_pos_left (by omega : 0 < D*(20/D))
  obtain ⟨j,lo,_,z⟩ := interval A
  have later := Nat.le_trans lo (Nat.le_mul_of_pos_left j pos)
  have normal := h.ordinary (.inr ⟨rfl,rfl⟩) high hd hp later
  rw [← Nat.mul_assoc,eq] at normal
  have := normal.mp z
  omega

/-- Ultimate periodicity is already periodicity without a transient.
The original game then has the explicit full numerical bound. -/
theorem periodic (dv : D ∣ 20) (h : Tail 2 3 D 1 A p) (hp : 0 < p) :
    Tail 2 3 D 1 0 p ∧ RightAll (D*p) ∧ PrefixBound (D*p) ∧
      Toeplitz ∧ PaperBound 2 3 (2*earlySpan (D*p)+689) := by
  have hd := Nat.pos_of_dvd_of_pos dv (by decide)
  have late := Nat.le_mul_of_pos_left A hp
  rcases Period.dichotomy h hd hp late with
    ⟨hit,pure,pre,bound⟩|⟨_,high,_⟩
  · exact ⟨pure,(Period.strict h hd hp late hit).2,pre,pre.toeplitz,bound⟩
  exact (bounded dv h hp high).elim

/-- The two certified windows exclude short periods even when the
period or the sample step is divisible by five. -/
theorem period_size (dv : D ∣ 20) (h : Tail 2 3 D 1 A p) (hp : 0 < p) :
    (D*p%3 = 0 → 163587 < D*p) ∧ (D*p%3 = 1 → 107002 < D*p) ∧
      (D*p%3 = 2 → 81797 < D*p) := by
  have hd := Nat.pos_of_dvd_of_pos dv (by decide)
  have pos := Nat.mul_pos hd hp
  have right := (periodic dv h hp).2.1
  have low := right.bounded pos
  have empty := right.empty pos
  have out : ¬ Early.InRange (D*p) := by
    intro size
    have freq := (Early.dichotomy pos size).resolve_left fun ex => low ex.2
    exact (frequent_iff pos (.inr low)).mp freq empty
  unfold Early.InRange at out
  omega

/-- Zeros occur indefinitely, and so do nonzeros, for every divisor. -/
theorem nonzero (dv : D ∣ 20) (N : Nat) :
    ∃ j, N ≤ j ∧ ¬ Z (D*j+1) := by
  apply Classical.byContradiction
  intro no
  have tail : Tail 2 3 D 1 N 1 := by
    have hit (n : Nat) (hn : N ≤ n) : Z (D*n+1) :=
      Classical.byContradiction fun miss => no ⟨n,hn,miss⟩
    exact fun n hn => iff_of_true (hit _ (by omega)) (hit _ hn)
  have small := Nat.le_of_dvd (by decide : 0 < 20) dv
  have := period_size dv tail (by decide)
  omega

end IMark.Long.RightTwenty
