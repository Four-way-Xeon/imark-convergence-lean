import IMark.Research.RaySideBalance
import IMark.Research.OutcomeDichotomy
import IMark.Research.RayMinimum

/-!
# A two-condition numerical test and the exact count of fours

Both tests in the reverse implication are one-sided. New fours may not
appear at scale three without a parent. Each late five-cell block must
be able to pay its deficit from two specified four letters. The forward
implication proves equality in both tests.
-/

namespace IMark.Long.Rank.Phase14.Tail

open Density

variable {b x n B k : Nat}

def Inherited (B : Nat) :=
  ∀ x, B ≤ x → value 1 4 (3*x+24)=4 → value 1 4 x=4

def Covered (B : Nat) :=
  ∀ n, B ≤ n → 2 ≤ count 1 4 (5*n-1) 5 + fourMark (10*n-12) + fourMark (5*n-7)

private theorem first_le (a w : Nat) : fourMark a ≤ fours a (w+1) := by
  rw [fours,total]
  omega

theorem Covered.sum (f : Covered B) (large : B ≤ n) (pos : 2 ≤ n) (k : Nat) :
    2*k ≤ count 1 4 (5*n-1) (5*k) + fours (10*n-12) (10*k) + fours (5*n-7) (5*k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have next := ih (n := n+1) (by omega) (by omega)
    have start := f n large
    have a := first_le (10*n-12) 9
    have d := first_le (5*n-7) 4
    unfold count fours at *
    simp only [Nat.reduceAdd] at a d
    rw [Nat.mul_succ 5,Nat.mul_succ 10,Nat.add_comm (5*k),Nat.add_comm (10*k),
      total_add,total_add fourMark,total_add fourMark (5*n-7),
      show 5*n-1+5=5*(n+1)-1 by omega,show 10*n-12+10=10*(n+1)-12 by omega,
      show 5*n-7+5=5*(n+1)-7 by omega]
    omega

private theorem down (h : Inherited B) (late : B ≤ x) :
    total fourMark (3*x+24) 3 ≤ fourMark x := by
  have a : value 1 4 (3*x+24+1) ≠ 4 := fun hit => by
    have := six_of_four (by omega) hit
    omega
  have d : value 1 4 (3*x+24+1+1) ≠ 4 := fun hit => by
    have := six_of_four (by omega) hit
    omega
  by_cases e : value 1 4 (3*x+24)=4
  · simp [total,fourMark,a,d,e,h x late e]
  simp [total,fourMark,a,d,e]

theorem Inherited.cap (h : Inherited B) (late : B ≤ x) :
    fours x (2*x+24) ≤ fours B (2*B+24) := by
  suffices aux : ∀ i, fours (B+i) (2*(B+i)+24) ≤ fours B (2*B+24) by
    simpa [Nat.add_sub_of_le late] using aux (x-B)
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [← Nat.add_assoc]
    let y := B+i
    apply Nat.le_trans _ ih
    change fours (y+1) (2*(y+1)+24) ≤ fours y (2*y+24)
    unfold fours
    rw [show 2*(y+1)+24=2*y+23+3 by omega,total_add,
      show y+1+(2*y+23)=3*y+24 by omega,show 2*y+24=2*y+23+1 by omega,total.eq_2 _ y]
    have := down (x := y) h (by unfold y;omega)
    omega

theorem prescribed (h : Law b) (size : 2500*b ≤ n) :
    count 1 4 (5*n-1) 5 + fourMark (10*n-12) + fourMark (5*n-7)=2 := by
  have := h.pos
  have a := h.block_count (n := n) (by omega)
  have left := h.ten_tile size
  have right := h.five_tile size
  rw [h.four_isolated (w := 9) (by omega) (by intros;omega)] at left
  rw [h.four_isolated (w := 4) (by omega) (by intros;omega)] at right
  unfold deficit at a
  omega

/-- Eventual one-sided restrictions are already equivalent to failure. -/
theorem failure_iff_fours :
    ¬Pointwise 1 4 ↔ ∃ B, Inherited B ∧ Covered B := by
  constructor
  · intro fail
    obtain ⟨b,h⟩ := failure_iff.mp fail
    exact ⟨12000*b,fun _ size => (h.four_triple size).mp,
      fun _ size => Nat.le_of_eq (prescribed h (by omega)).symm⟩
  rintro ⟨B,downscale,paid⟩
  apply (Stars.failure_iff_aligned (Or.inl ⟨rfl,rfl⟩) 5 1 (by decide) (by decide)).mpr
  let R := fours B (2*B+24)
  refine ⟨B+2,10*R,?_⟩
  intro n size
  have balance := paid.sum (n := n) (by omega) (by omega) (2*n)
  have ten := downscale.cap (x := 10*n-12) (by omega)
  have five := downscale.cap (x := 5*n-7) (by omega)
  have sub : fours (5*n-7) (5*(2*n)) ≤ fours (5*n-7) (2*(5*n-7)+24) :=
    GrowthCloud.within _ (Nat.le_refl _) (by omega)
  rw [show 2*(10*n-12)+24=10*(2*n) by omega] at ten
  rw [show 2*(5*n)=5*(2*n) by omega]
  unfold R
  omega

/-- Each moving window contains at least one hundred fours, with a
common exact count. The same count also measures the zero deficit. -/
theorem four_rate (fail : ¬Pointwise 1 4) :
    ∃ r N, 100 ≤ r ∧ OutcomeLoss.Linear 1 4 (10*r) ∧
      ∀ x, N ≤ x → fours x (2*x+24)=r ∧
        count 1 4 (5*x-1) (10*x)+2*fours x (2*x+24)=4*x := by
  obtain ⟨b,h⟩ := failure_iff.mp fail
  have lin := OutcomeLoss.Direction.rate14 h
  obtain ⟨r,low,eq⟩ := OutcomeLoss.minimum14 lin
  refine ⟨Tail.seeds b,12000*b,by omega,lin,?_⟩
  intro x large
  rw [h.four_count large]
  exact ⟨rfl,h.exact (by omega)⟩

end IMark.Long.Rank.Phase14.Tail
