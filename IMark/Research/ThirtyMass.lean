import IMark.Research.ThirtyShape
import IMark.Research.AdjacentCounts

/-!
# Window counts and consequences of simultaneous low-score periods

The count is exact on any complete collection of thirty-heap
periods, without a restriction on its initial residue.
-/

namespace IMark.Long.ThirtyPattern

open Matching Density Stars

variable {u v a b q p A N : Nat}

def mass (q : Nat) := if q < 5 then 9 else 12

private def digit (u v q x : Nat) := if pattern u v q x then 1 else 0

private theorem card (g : Row u v) (q : Fin 10) :
    total (digit u v q.val) 0 30 = mass q.val := by
  revert q
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem periods (g : Row u v) (hq : q < 10) (A N : Nat) :
    total (digit u v q) A (30*N) = mass q*N := by
  have one (x : Nat) : total (digit u v q) x 30 = mass q := by
    induction x with
    | zero => exact card g ⟨q,hq⟩
    | succ x ih =>
      have h := slide (digit u v q) x 30
      have eq : digit u v q (x+30) = digit u v q x := by
        unfold digit
        rw [pattern_congr hq (show (x+30)%30 = x%30 by omega)]
      rw [eq,ih] at h
      omega
  induction N with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.mul_succ,total_add,one,ih,Nat.mul_succ]

private theorem tally (s : Shape u v a b q) (lo : a ≤ A) (hi : A+N ≤ b+1) :
    count u v A N = total (digit u v q) A N := by
  unfold count
  induction N generalizing A with
  | zero => rfl
  | succ n ih =>
    have head : mark u v A = digit u v q A := by
      simp only [mark,digit,s A lo (by omega)]
    rw [total,total,head,ih (by omega) (by omega)]

theorem Shape.count_blocks (s : Shape u v a b q) (g : Row u v) (hq : q < 10)
    (lo : a ≤ A) (hi : A+30*N ≤ b+1) :
    count u v A (30*N) = mass q*N :=
  (tally s lo hi).trans (periods g hq A N)

/-- The frequency is fixed by a single choice for the whole segment. -/
theorem counts (g : Row u v) (h : Segment u v a b 30) (long : a+2734 ≤ b) :
    ∃ m, (m = 9 ∨ m = 12) ∧
      ∀ A N, a ≤ A → A+30*N ≤ b+1 → count u v A (30*N) = m*N := by
  obtain ⟨q,hq,s⟩ := classify g h long
  exact ⟨mass q,by unfold mass;split <;> omega,fun _ _ lo hi => s.count_blocks g hq lo hi⟩

/-- With both low layers periodic only the low-density case is possible. -/
theorem nine (g : Row u v) (h : Segment u v a b 30) (h₁ : Level u v a b 30 1)
    (long : a+1774 ≤ b) (lo : a ≤ A) (hi : A+30*N ≤ b+1) :
    count u v A (30*N) = 9*N := by
  obtain ⟨q,hq,s⟩ := low g h h₁ long
  rw [s.count_blocks g (by omega) lo hi,mass,ite_eq_left hq]

def Both (u v : Nat) : Prop :=
  ∀ n, ∃ a b, a+n ≤ b ∧ Segment u v a b 30 ∧ Level u v a b 30 1

theorem sharp_of_both (g : Row u v) (h : Both u v) : Floor.Sharp u v := by
  intro K M _
  obtain ⟨a,b,long,h₀,h₁⟩ := h (30*M+1774)
  refine ⟨a,30*M,by omega,?_⟩
  have end₁ := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1774 (30*M)) a) long
  have end₂ := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (30*M) 1774) a) long
  rw [nine (A := a) (N := M) g h₀ h₁ end₁ (Nat.le_refl _) (Nat.le_succ_of_le end₂)]
  exact Nat.le_trans (by omega : 10*(9*M) ≤ 3*(30*M)) (Nat.le_add_right _ _)

theorem pointwise_not_uniform (g : Row u v) (h : Both u v) :
    Rank.Pointwise u v ∧ ¬ ∃ c, PaperBound u v c :=
  AdjacentCounts.sharp_consequences g (sharp_of_both g h)

end IMark.Long.ThirtyPattern
