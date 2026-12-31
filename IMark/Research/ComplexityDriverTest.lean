import IMark.Research.ComplexityDriverFixed

/-!
# Deciding a prescribed convergence bound for divisors in one base

With H the history-state bound, a closed prefix must occur among
lengths (2c+1)b^j for 0 ≤ j ≤ H. Every failure of closure exhibits a
genuinely new signature at the next level. The checker can stop at the
first counterexample or the first successful closed prefix. No candidate
digit automaton or regularity hypothesis is needed.

The cutoff is large and the evaluator here favors a transparent proof
over speed. Iterating c yields a positive semidecision procedure, not a
termination claim for the search over all c in a negative instance.
-/

namespace IMark.Driven.Rules

variable (R : Rules) {b E c L k : Nat}

/-- Closure must be reached. Each failed level adds at least one new
history-state signature, independently of whether c is a valid bound. -/
theorem closure_level (hb : 1 < b) (E c L : Nat) :
    ∃ j ≤ R.historyCount b E c, R.Closed b E c (L*b^j) := by
  let K := R.historyCount b E c
  apply Classical.byContradiction
  intro hn
  have pick (j : Nat) : ∃ n, j ≤ K →
      n < b*(L*b^j) ∧ ∀ m < L*b^j, ¬ R.History b E c m n := by
    by_cases hj : j ≤ K
    · have he : ¬ R.Closed b E c (L*b^j) := fun h => hn ⟨j,hj,h⟩
      unfold Closed at he
      simp only [Classical.not_forall,not_exists,not_and] at he
      obtain ⟨n,h₁,h₂⟩ := he
      exact ⟨n,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨0,fun h => False.elim (hj h)⟩
  let f := fun j => Classical.choose (pick j)
  obtain ⟨i,j,hij,hj,he⟩ := Gaps.collision (N := K) (fun j => R.index hb E c (f j))
  have hi : f i < b*(L*b^i) := (Classical.choose_spec (pick i) (by omega)).1
  have hle : b*(L*b^i) ≤ L*b^j := by
    rw [Nat.mul_left_comm,← Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
  exact (Classical.choose_spec (pick j) hj).2 (f i) (Nat.lt_of_lt_of_le hi hle)
    ((R.index_iff hb).mp he)

/-- An explicit bound on the first failing start, when there is one. -/
def firstLimit (b E c : Nat) := (2*c+1)*b^(R.historyCount b E c+1)

theorem prefix_iff (hb : 1 < b) (hd : R.Powers b E) (hc : R.w ≤ c) :
    R.PaperBound c ↔ ∀ a < R.firstLimit b E c, R.AtStart c a := by
  constructor
  · exact fun h a _ => h.2 a
  · intro h
    obtain ⟨j,hj,hcl⟩ := R.closure_level hb E c (2*c+1)
    have hp : 2*c < (2*c+1)*b^j :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    refine R.bound_of_closed hb hd hc hp hcl ?_
    intro a ha
    apply (R.merge_iff hc).mpr
    apply h
    apply Nat.lt_of_lt_of_le ha
    unfold firstLimit
    rw [Nat.mul_left_comm,← Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- Grow L by one base-b digit when closure is inconclusive. -/
def sweep (b E c : Nat) : Nat → Nat → Bool
  | 0, L => decide ((∀ a < b*L, R.MergeAt c a) ∧ R.Closed b E c L)
  | k+1, L =>
    if ∀ a < b*L, R.MergeAt c a then
      if R.Closed b E c L then true else sweep b E c k (b*L)
    else false

theorem sweep_sound (hb : 1 < b) (hd : R.Powers b E) (hc : R.w ≤ c)
    (hl : 2*c < L) (h : R.sweep b E c k L = true) : R.PaperBound c := by
  induction k generalizing L with
  | zero =>
    rw [sweep,decide_eq_true_eq] at h
    exact R.bound_of_closed hb hd hc hl h.2 h.1
  | succ k ih =>
    rw [sweep] at h
    split at h
    · rename_i ht
      split at h
      · rename_i hcl
        exact R.bound_of_closed hb hd hc hl hcl ht
      · exact ih (Nat.lt_of_lt_of_le hl (Nat.le_mul_of_pos_left L (by omega))) h
    · contradiction

theorem sweep_complete (hc : R.PaperBound c) (hex : ∃ j ≤ k, R.Closed b E c (L*b^j)) :
    R.sweep b E c k L = true := by
  have ht (L : Nat) : ∀ a < b*L, R.MergeAt c a :=
    fun a _ => (R.merge_iff hc.1).mpr (hc.2 a)
  induction k generalizing L with
  | zero =>
    obtain ⟨j,hj,he⟩ := hex
    rw [show j = 0 by omega,Nat.pow_zero,Nat.mul_one] at he
    rw [sweep,decide_eq_true_eq]
    exact ⟨ht _,he⟩
  | succ k ih =>
    rw [sweep,ite_eq_left (ht L)]
    split
    · rfl
    · rename_i hn
      obtain ⟨j,hj,he⟩ := hex
      cases j with
      | zero => exact False.elim (hn (by simpa using he))
      | succ j =>
        refine ih ⟨j,by omega,?_⟩
        rwa [Nat.pow_succ',Nat.mul_left_comm,← Nat.mul_assoc] at he

/-- Total Boolean test for a specific proposed bound. No external
certificate or user-provided search depth occurs in this definition. -/
def checkBound (b E c : Nat) : Bool :=
  decide (R.w ≤ c) && R.sweep b E c (R.historyCount b E c) (2*c+1)

theorem checkBound_iff (hb : 1 < b) (hd : R.Powers b E) (c : Nat) :
    R.checkBound b E c = true ↔ R.PaperBound c := by
  rw [checkBound,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => R.sweep_sound hb hd h.1 (by omega) h.2
  · exact fun h => ⟨h.1,R.sweep_complete h (R.closure_level hb E c _)⟩

theorem checkSingle_iff (hb : 1 < b) (hd : R.D = [b]) (c : Nat) :
    R.checkBound b 0 c = true ↔ R.PaperBound c := by
  apply R.checkBound_iff hb
  unfold Powers
  rw [hd]
  intro d h
  exact ⟨0,Nat.le_refl _,by rw [List.mem_singleton.mp h,Nat.pow_one]⟩

end IMark.Driven.Rules
