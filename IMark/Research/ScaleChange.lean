import IMark.Research.ScaleChangeModel
import IMark.Research.Mirror17

/-!
# Directed changes detect pointwise convergence

The first sample of the first game is heap 17. The first sample of
the second is heap 23. A marked sample is losing in the first game
and winning in the second. If n is marked, one of eleven indices m
is marked but at least one of 2*m, 3*m is unmarked.

This detects pointwise convergence, without settling whether it
actually holds.
-/

namespace IMark.Long.ScaleChange

open Rank

variable {u v n m : Nat}

def scales : List Nat := [1,2,3,4,8,9,16,18,36,48]

def Test (n m : Nat) := m = 144*n+1 ∨ ∃ a, a ∈ scales ∧ m = a*n

/-- A directed change. Only indices starting at one are used. -/
def Drop (u m : Nat) := Rare u m ∧ (¬ Rare u (2*m) ∨ ¬ Rare u (3*m))

instance (u : Nat) : DecidablePred (Drop u) := fun m => by unfold Drop; infer_instance

theorem Drop.diff (h : Drop u m) : Diff u m := by
  unfold Drop Rare at h
  unfold Diff
  split at h <;> grind

theorem Test.bounds (h : Test n m) : n ≤ m ∧ m ≤ 144*n+1 := by
  rcases h with rfl | ⟨a,ha,rfl⟩
  · omega
  have e := (show ∀ d ∈ scales, 1 ≤ d ∧ d ≤ 48 by decide) a ha
  have := Nat.le_mul_of_pos_left n e.1
  have := Nat.mul_le_mul_right n e.2
  omega

/-- Ten multiplication tests followed by one forced change. -/
theorem detect (g : u = 1 ∨ u = 2) (hn : 1 ≤ n) (hit : Rare u n) :
    ∃ m, Test n m ∧ Drop u m := by
  apply Classical.byContradiction
  intro no
  have step (a : Nat) (ha : a ∈ scales) (z : Rare u (a*n)) :
      Rare u ((2*a)*n) ∧ Rare u ((3*a)*n) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    have never : ¬ Drop u (a*n) := fun e => no ⟨a*n,.inr ⟨a,ha,rfl⟩,e⟩
    unfold Drop at never
    grind
  obtain ⟨a2,a3⟩ := step 1 (by decide) (by simpa using hit)
  obtain ⟨a4,a6⟩ := step 2 (by decide) a2
  have a9 := (step 3 (by decide) a3).2
  obtain ⟨a8,a12⟩ := step 4 (by decide) a4
  obtain ⟨a16,a24⟩ := step 8 (by decide) a8
  obtain ⟨a18,a27⟩ := step 9 (by decide) a9
  obtain ⟨a32,a48⟩ := step 16 (by decide) a16
  obtain ⟨a36,a54⟩ := step 18 (by decide) a18
  obtain ⟨a72,a108⟩ := step 36 (by decide) a36
  obtain ⟨a96,a144⟩ := step 48 (by decide) a48
  have pins (a : Nat) (ha : a ∈ powers u) : Rare u (a*n) := by
    rcases g with rfl|rfl <;> simp [powers] at ha
    · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals assumption
    · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals assumption
  obtain ⟨yes,noMore⟩ := force g hn pins
  refine no ⟨144*n+1,.inl rfl,yes,?_⟩
  rcases g with rfl|rfl
  · exact Or.inr noMore
  · exact Or.inl noMore

@[simp] theorem first (n : Nat) : Rare 1 (n+1) ↔ value 1 4 (30*n+17) = 0 := by
  change value 1 4 (30*(n+1)-13) = 0 ↔ _
  rw [show 30*(n+1)-13 = 30*n+17 by omega]

@[simp] theorem second (n : Nat) : Rare 2 (n+1) ↔ value 2 3 (30*n+23) ≠ 0 := by
  change value 2 3 (30*(n+1)-7) ≠ 0 ↔ _
  rw [show 30*(n+1)-7 = 30*n+23 by omega]

def stop (u N : Nat) :=
  144*((if u = 1 then Mirror17.last_index N else Sample30.last 23 N)+1)+1

theorem next (g : Star u v) (pw : Pointwise u v) (N : Nat) :
    ∃ m, N < m ∧ m ≤ stop u N ∧ Drop u m := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨n,lo,hi,z⟩ := Mirror17.next pw N
    obtain ⟨m,check,drop⟩ := detect (.inl rfl) (Nat.succ_pos n) ((first n).mpr z)
    obtain ⟨_,_⟩ := check.bounds
    exact ⟨m,by omega,by change m ≤ 144*(Mirror17.last_index N+1)+1; omega,drop⟩
  · obtain ⟨n,lo,hi,z⟩ := Sample30.next (Or.inr rfl : 23 = 17 ∨ 23 = 23) pw N
    obtain ⟨m,check,drop⟩ := detect (.inr rfl) (Nat.succ_pos n) ((second n).mpr z)
    obtain ⟨_,_⟩ := check.bounds
    exact ⟨m,by omega,by change m ≤ 144*(Sample30.last 23 N+1)+1; omega,drop⟩

private theorem of_late (g : Star u v) (h : ∀ N, ∃ n, N < n ∧ Rare u n) :
    Pointwise u v := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply Mirror17.pointwise_iff_17.mpr
    intro N
    obtain ⟨_|n,lo,e⟩ := h N
    · omega
    exact ⟨n,by omega,(first n).mp e⟩
  · apply Sample30.pointwise_iff_23.mpr
    intro N
    obtain ⟨_|n,lo,e⟩ := h N
    · omega
    exact ⟨n,by omega,(second n).mp e⟩

theorem pointwise_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N < m ∧ Drop u m := by
  constructor
  · intro pw N
    obtain ⟨m,lo,_,h⟩ := next g pw N
    exact ⟨m,lo,h⟩
  · intro many
    apply of_late g
    intro N
    obtain ⟨m,lo,h⟩ := many N
    exact ⟨m,lo,h.1⟩

theorem pointwise_iff_bounded (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N < m ∧ m ≤ stop u N ∧ Drop u m := by
  refine ⟨next g,fun h => (pointwise_iff g).mpr ?_⟩
  intro N
  obtain ⟨m,l,_,e⟩ := h N
  exact ⟨m,l,e⟩

theorem pointwise_iff_diff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N < m ∧ Diff u m := by
  constructor
  · intro pw N
    obtain ⟨m,lo,_,h⟩ := next g pw N
    exact ⟨m,lo,h.diff⟩
  · intro many
    apply of_late g
    intro N
    obtain ⟨m,lo,h⟩ := many N
    by_cases e : Rare u m
    · exact ⟨m,lo,e⟩
    by_cases f : Rare u (2*m)
    · exact ⟨2*m,by omega,f⟩
    by_cases q : Rare u (3*m)
    · exact ⟨3*m,by omega,q⟩
    unfold Rare at e f q
    unfold Diff at h
    by_cases hu : u = 1 <;> simp [hu] at e f q <;> grind

/-- Eventual closure under just two dilations forces eventual emptiness. -/
theorem closed_iff_empty (g : u = 1 ∨ u = 2) (N : Nat) :
    (∀ m, N < m → Rare u m → Rare u (2*m) ∧ Rare u (3*m)) ↔
    (∀ m, N < m → ¬ Rare u m) := by
  refine ⟨?_,fun empty m hm z => (empty m hm z).elim⟩
  intro closed n hn hit
  obtain ⟨m,check,z,bad⟩ := detect g (by omega) hit
  have e := closed m (Nat.lt_of_lt_of_le hn check.bounds.1) z
  exact bad.elim (fun a => a e.1) (fun a => a e.2)

end IMark.Long.ScaleChange
