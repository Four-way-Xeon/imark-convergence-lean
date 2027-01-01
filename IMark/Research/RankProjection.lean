import IMark.Research.RankWindow
import IMark.Research.GapProjection
import IMark.Research.ComplexityDriverGame

/-!
# A rank descent criterion for every finite i-Mark rule

Start at rank M and width zero, where M counts entering memories.
At rank r+1 test only the starting positions of width-(W+1) intervals
whose rank is at most r. Arbitrarily late hits and bounded waits at
the two rounded projections advance the descent to rank r.

This gives M-1 stages without an automaton hypothesis on the driver.
Each stage still quantifies over all positions. A failure has a stage
with either a tail of constant rank or unbounded waits after one fixed
division. The same results apply to arbitrary finite transformation
streams.
-/

namespace IMark.Driven.RankWindow

open Endo IMark.Gaps

variable {M r W t : Nat} {F : Nat → Endo M}

inductive Descent (F : Nat → Endo M) : Nat → Nat → Prop
  | start : Descent F M 0
  | lower {r W K L : Nat} (hr : 0 < r) (prev : Descent F (r+1) W)
      (late : Late (dropBit F r W))
      (two : Projects (dropBit F r W) 2 K) (three : Projects (dropBit F r W) 3 L) :
      Descent F r (W+1+projectionBound K L)

theorem Descent.cap (h : Descent F r W) : Cap F r W := by
  induction h with
  | start => exact fun _ => rank_le _
  | lower _ _ late two three ih =>
    exact (ih.lower_iff _).mpr (bounded_of_projections late two three)

theorem Descent.reset (h : Descent F 1 W) (n : Nat) : Reset F n W :=
  (rank_one _).mp (h.cap n)

/-- Reaching a rank at most r by any uniform method guarantees that
the corresponding stage of the descent admits finite budgets. -/
theorem Cap.wait (cap : Cap F (r+1) W) (lower : Cap F r t) :
    Bounded (dropBit F r W) t := by
  apply (cap.lower_iff _).mp
  intro n
  exact Nat.le_trans (rank_inside F (Nat.le_refl n) (by omega : n+t ≤ n+(W+1+t))) (lower n)

theorem Descent.advance (h : Descent F (r+1) W) (hr : 0 < r)
    (wait : ∃ k, Bounded (dropBit F r W) k) : ∃ W', Descent F r W' := by
  obtain ⟨late,⟨_,two⟩,⟨_,three⟩⟩ := bounded_iff_projections.mp wait
  exact ⟨_,.lower hr h late two three⟩

theorem Descent.width_lower (h : Descent F r W) : M ≤ W+r := by
  induction h with
  | start => omega
  | lower _ _ _ _ _ ih => omega

/-- Use the true remaining time as both trial projection budgets.
The factor 3/2 is paid only once, not once per rank. -/
theorem Descent.finish {L : Nat} (h : Descent F (r+1) W)
    (all : ∀ n, Reset F n L) :
    ∃ w, Descent F 1 w ∧ w ≤ max W (3*L/2)+r := by
  induction r generalizing W with
  | zero => exact ⟨W,h,by omega⟩
  | succ r ih =>
    let q := L-(W+1)
    have bounded : Bounded (dropBit F (r+1) W) q := by
      apply (h.cap.lower_iff _).mp
      intro n
      have len : n+L ≤ n+(W+1+q) := by unfold q; omega
      have low := (rank_one _).mpr (all n)
      exact Nat.le_trans (rank_inside _ (Nat.le_refl n) len) (Nat.le_trans low (by omega))
    have late := (bounded_iff_projections.mp ⟨q,bounded⟩).1
    have path := h.lower (Nat.succ_pos _) late (bounded.projects 2) (bounded.projects 3)
    obtain ⟨w,done,le⟩ := ih path
    refine ⟨w,done,?_⟩
    unfold projectionBound q at le
    omega

/-- Width overhead for a known uniform reset length, starting with
no information beyond the number of memories. -/
theorem width_upper (hm : 0 < M) {L : Nat} (all : ∀ n, Reset F n L) :
    ∃ w, Descent F 1 w ∧ w ≤ 3*L/2+(M-1) := by
  have first : Descent F (M-1+1) 0 := by rw [Nat.sub_add_cancel hm]; exact .start
  obtain ⟨w,h,le⟩ := first.finish all
  exact ⟨w,h,by omega⟩

def Stuck (F : Nat → Endo M) := ∃ r W, 0 < r ∧ Descent F (r+1) W ∧
  (¬ Late (dropBit F r W) ∨ Far (dropBit F r W) 2 ∨ Far (dropBit F r W) 3)

private theorem analyze (h : Descent F (r+1) W) :
    (∃ w, Descent F 1 w) ∨ Stuck F := by
  induction r generalizing W with
  | zero => exact .inl ⟨_,h⟩
  | succ r ih =>
    by_cases good : ∃ k, Bounded (dropBit F (r+1) W) k
    · obtain ⟨w,step⟩ := h.advance (Nat.succ_pos _) good
      exact ih step
    refine .inr ⟨r+1,W,Nat.succ_pos _,h,?_⟩
    by_cases late : Late (dropBit F (r+1) W)
    · exact .inr (late_unbounded_iff_far.mp ⟨late,good⟩)
    exact .inl late

theorem Stuck.no_uniform (h : Stuck F) : ¬ Uniform F := by
  rintro syn
  obtain ⟨r,W,hr,path,miss⟩ := h
  obtain ⟨k,small⟩ := Cap.of_uniform syn hr W
  have wait := (path.cap.lower_iff k).mp small
  rcases miss with no|bad
  · exact no (bounded_iff_projections.mp ⟨_,wait⟩).1
  exact (late_unbounded_iff_far.mpr bad).2 ⟨_,wait⟩

theorem success_or_stuck (hm : 0 < M) : (∃ w, Descent F 1 w) ∨ Stuck F := by
  have first : Descent F (M-1+1) 0 := by rw [Nat.sub_add_cancel hm]; exact .start
  exact analyze first

theorem uniform_iff (hm : 0 < M) : Uniform F ↔ ∃ W, Descent F 1 W := by
  constructor
  · intro syn
    exact (success_or_stuck hm).resolve_right fun h => h.no_uniform syn
  rintro ⟨_,path⟩
  exact path.cap.uniform

theorem failure_iff (hm : 0 < M) : ¬ Uniform F ↔ Stuck F := by
  refine ⟨fun no => ?_,Stuck.no_uniform⟩
  exact (success_or_stuck hm).resolve_left fun done => no ((uniform_iff hm).mpr done)

/-- When drop windows stop, every sufficiently long interval in the
remaining tail has exactly the previous rank. -/
theorem Cap.flat_tail (h : Cap F (r+1) W) (miss : ¬ Late (dropBit F r W)) :
    ∃ A, ∀ n, A ≤ n → ∀ t, W ≤ t → rank (steps F n t) = r+1 := by
  obtain ⟨A,bad⟩ := Classical.not_forall.mp miss
  refine ⟨A,?_⟩
  intro n hn t ht
  have upper := Nat.le_trans (rank_inside F (Nat.le_refl n)
    (by omega : n+W ≤ n+t)) (h n)
  have lower : ¬ rank (steps F n t) ≤ r := by
    intro le
    have low := Nat.le_trans (rank_inside F (Nat.le_refl n)
      (by omega : n+t ≤ n+(W+1+t))) le
    obtain ⟨a,ha,_,yes⟩ := (localize h n t).mp low
    exact bad ⟨a,by omega,yes⟩
  omega

end IMark.Driven.RankWindow

namespace IMark.Driven.Rules

open RankWindow

variable {R : Rules} {W : Nat}

/-- A successful descent supplies an explicit legal-window bound. -/
theorem bound_of_descent (path : Descent R.update 1 W) : R.PaperBound (max R.w W) :=
  R.bound_of_reset (fun n _ => path.reset n)

/-- All finite subtraction lists with a positive maximum and all
finite lists of exact divisors greater than one. -/
theorem descent_iff (R : Rules) : (∃ c, R.PaperBound c) ↔ ∃ W, Descent R.update 1 W :=
  R.uniform_iff.symm.trans (RankWindow.uniform_iff (Nat.pow_pos R.radix_pos))

/-- A paper bound controls the size of a complete descent. -/
theorem descent_width {c : Nat} (h : R.PaperBound c) :
    ∃ W, Descent R.update 1 W ∧ W ≤ 3*(R.w+(c+R.w))/2+(R.memories-1) := by
  apply width_upper (Nat.pow_pos R.radix_pos)
  intro n
  exact reset_inside (R.reset_of_bound h (n := n+R.w) (by omega)) (by omega) (by omega)

theorem stuck_iff (R : Rules) : (¬ ∃ c, R.PaperBound c) ↔ Stuck R.update := by
  rw [← R.uniform_iff]
  exact RankWindow.failure_iff (F := R.update) (Nat.pow_pos R.radix_pos)

end IMark.Driven.Rules
