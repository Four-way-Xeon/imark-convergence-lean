import IMark.Research.RankLift
import IMark.Research.Transfer14Phase
import IMark.Research.PredecessorBounds
import IMark.Research.SparseIntervals

/-!
# Pointwise convergence and the multiples of five

The zero set on multiples of five is either infinite with explicit
multiplicative gap bounds or finite. The latter alternative is equivalent
to a legal guess with a permanent error. The former does not by itself
give a uniform bound across starting heaps.
-/

namespace IMark.Long.Stars

open Rank

variable {u v a b c n : Nat}

/-- An inclusive right endpoint for the finite test at N. -/
def horizon (u N : Nat) : Nat :=
  if u = 1 then max 669 (108*(N-1)+525) else max 953 (24*(N-1)+665)

/-- Evaluate a finite interval of the true game. -/
def five (u v N : Nat) : Bool :=
  (List.range (horizon u N + 1 - N)).any fun j =>
    (N+j)%5 == 0 && value u v (N+j) == 0

set_option maxRecDepth 2600 in
theorem five_iff (g : Star u v) (N : Nat) :
    five u v N = true ↔ ∃ m, N ≤ m ∧ 5 ∣ m ∧ value u v m = 0 := by
  have eq : (∃ m, N ≤ m ∧ 5 ∣ m ∧ value u v m = 0) ↔
      ∃ m, N ≤ m ∧ m ≤ horizon u N ∧ 5 ∣ m ∧ value u v m = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Predecessor.window14 N
    · exact Predecessor.window23 N
  rw [eq]
  simp only [five, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j,hj,hd,he⟩
    exact ⟨N+j,by omega,by omega,by omega,he⟩
  · rintro ⟨m,hm,ht,hd,he⟩
    exact ⟨m-N,by omega,by omega,by rwa [Nat.add_sub_cancel' hm]⟩

theorem pointwise_iff_five (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N ≤ m ∧ 5 ∣ m ∧ value u v m = 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Phase14.pointwise_iff
  · exact Phase23.pointwise_iff

theorem pointwise_iff_tests (g : Star u v) :
    Pointwise u v ↔ ∀ N, five u v N = true := by
  simp only [five_iff g, pointwise_iff_five g]

theorem persistent_iff (g : Star u v) :
    (∃ a, Sparse.Persistent u v a) ↔ ∃ N, five u v N = false := by
  rw [← Sparse.not_pointwise_iff g, pointwise_iff_tests g]
  constructor
  · intro h
    obtain ⟨N,hN⟩ := Classical.not_forall.mp h
    exact ⟨N, Bool.eq_false_iff.mpr hN⟩
  · rintro ⟨N,hN⟩ h
    exact Bool.false_ne_true (hN.symm.trans (h N))

/-- Two mutually exclusive mechanisms for failure of a uniform bound.
The first is witnessed by one finite interval. The second requires
arbitrarily large jumps between finite local waiting times. -/
theorem no_uniform_iff (g : Star u v) :
    (¬ ∃ c, PaperBound u v c) ↔ (∃ N, five u v N = false) ∨ Sparse.LargeJumps u v := by
  rw [Sparse.no_bound_iff g, persistent_iff g, or_comm]

theorem uniform_needs_five (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    five u v N = true := by
  by_cases h : five u v N = true
  · exact h
  exact False.elim (((no_uniform_iff g).mpr (.inl ⟨N,Bool.eq_false_iff.mpr h⟩)) ⟨c,hc⟩)

end IMark.Long.Stars
