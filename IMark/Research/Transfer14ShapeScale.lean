import IMark.Research.Transfer14Shape

/-!
# A finite-interval tradeoff across a factor of twelve

Let C count losing heaps x in an interval of N indices, and let S
count indices in the same interval for which 12x is losing.
Then 2N ≤ 5C + 140S + 138. No alignment, convergence or asymptotic
assumption occurs in this inequality.
-/

namespace IMark.Long.Train.Twelve.Scale

open Tracks Density

variable {A B i j r N k : Nat}

def samples (A N : Nat) := total (fun i => mark 2 3 (12*i)) A N

/-- Every seven consecutive heaps contain a zero. One of the last four
is coprime to six, so it or one of its subtraction options must be zero. -/
private theorem seven (A N : Nat) : N/7 ≤ Density.count 2 3 A N := by
  apply FlankCounts.blocks
  intro a
  let m := if (a+3)%6 = 1 ∨ (a+3)%6 = 5 then a+3
    else if (a+4)%6 = 1 ∨ (a+4)%6 = 5 then a+4
    else if (a+5)%6 = 1 ∨ (a+5)%6 = 5 then a+5 else a+6
  have good : a+3 ≤ m ∧ m ≤ a+6 ∧ (m%6 = 1 ∨ m%6 = 5) := by
    unfold m
    repeat' split
    all_goals omega
  by_cases z : value 2 3 m = 0
  · exact ⟨m,by omega,by omega,mark_iff.mpr z⟩
  rcases GrowthLadder23.win (by omega) good.2.2 z with h|h
  · exact ⟨m-2,by omega,by omega,mark_iff.mpr h⟩
  exact ⟨m-3,by omega,by omega,mark_iff.mpr h⟩

private theorem two (hi : i < j) (hj : j < 5)
    (p : value 2 3 (A+i) = 0) (q : value 2 3 (A+j) = 0) :
    2 ≤ Density.count 2 3 A 5 := by
  unfold Density.count
  rw [show 5 = i+((j-i-1+(5-j-1+1))+1) by omega,total_add,total,
    total_add _ (A+i+1),show A+i+1+(j-i-1) = A+j by omega,total]
  have := mark_iff.mpr p
  have := mark_iff.mpr q
  omega

private theorem blocks (pat : Pattern 2 3 A B r) (size : A+5*k ≤ B+1) :
    2*k ≤ Density.count 2 3 A (5*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ] at size
    let a := A+5*k
    let i := (r+8-a%5)%5
    let j := (r+7-a%5)%5
    have bounds : i < 5 ∧ j < 5 ∧ i ≠ j := by unfold i j; omega
    have endpt : a+5 ≤ B+1 := by unfold a; omega
    have p := pat (a+i) (by unfold a; omega) (by omega) (by unfold flank i; omega)
    have q := pat (a+j) (by unfold a; omega) (by omega) (by unfold flank j; omega)
    have last : 2 ≤ Density.count 2 3 a 5 := by
      by_cases lt : i < j
      · exact two lt bounds.2.1 p q
      exact two (by omega) bounds.1 q p
    have prev := ih (by omega)
    unfold a Density.count at last
    unfold Density.count at prev ⊢
    rw [Nat.mul_succ 5 k,total_add]
    omega

/-- A run with no sampled zeros has a uniformly bounded total deficit
from density two fifths, regardless of its length. -/
theorem dry_count (dry : ∀ i, A ≤ i → i < A+N → value 2 3 (12*i) ≠ 0) :
    2*N ≤ 5*Density.count 2 3 A N + 138 := by
  by_cases short : N ≤ 104
  · have := seven A N
    omega
  obtain ⟨r,_,_,pat⟩ := Shape.pattern (A := A) (B := A+N-1) (by omega)
    (fun i l u => dry i l (by omega))
  let k := (N-100)/5
  let tail := N-50-5*k
  have lengths : 50 + (5*k+tail) = N ∧ 50 ≤ tail ∧ tail ≤ 54 := by unfold tail k; omega
  have mid := blocks (k := k) pat (by omega)
  have left := seven A 50
  have right := seven (A+50+5*k) tail
  unfold Density.count at mid left right ⊢
  have big := total_add (mark 2 3) A 50 (5*k+tail)
  rw [lengths.1,total_add _ (A+50)] at big
  omega

/-- Each sampled zero splits a run in two and costs at most 140 units. -/
theorem tradeoff (A N : Nat) :
    2*N ≤ 5*Density.count 2 3 A N + 140*samples A N + 138 := by
  induction N using Nat.strongRecOn generalizing A with
  | ind N ih =>
    by_cases hit : ∃ i, A ≤ i ∧ i < A+N ∧ value 2 3 (12*i) = 0
    · obtain ⟨i,l,u,z⟩ := hit
      let a := i-A
      let b := A+N-i-1
      have cut : N = a+(b+1) ∧ A+a = i := by unfold a b; omega
      have left := ih a (by omega) A
      have right := ih b (by omega) (i+1)
      have decomp (f : Nat → Nat) :
          total f A N = total f A a + (f i + total f (i+1) b) := by
        rw [cut.1,total_add,cut.2,total]
      unfold Density.count samples at left right ⊢
      rw [decomp,decomp (fun i => mark 2 3 (12*i)),mark_iff.mpr z]
      omega
    have := dry_count (A := A) (N := N) (fun i l u z => hit ⟨i,l,u,z⟩)
    omega

/-- A density near three tenths on the original positions forces a
positive density on the sampled ones in the very same interval. -/
theorem low {E : Nat} (small : 10*Density.count 2 3 A N ≤ 3*N+E) :
    N ≤ 280*samples A N + E + 276 := by
  have := tradeoff A N
  omega

end IMark.Long.Train.Twelve.Scale
