import IMark.Research.Transfer14PairTestClause
import IMark.Research.Transfer14Twelve
import IMark.Research.ThreeBridge23

/-!
# Actual heaps for the two-row test

Each group has ten positive observations across the rows 4x and 6x.
The phase at row 9 is expressed in columns relative to 18b.
-/

namespace IMark.Long.Train.Twelve.PairTest

open Rank.Transfer.Check ThreeBridge23.Local Tracks

variable {r i q b k n d : Nat}

def position (x i : Nat) :=
  if i < 4 then 4*x+four i else 6*x+six i

def Group (x : Nat) : Prop := ∀ i, i < 10 → value 2 3 (position x i) = 0

def Missing (b d : Nat) : Prop :=
  ∀ t, 20 ≤ t → t ≤ 24 → flank 1 t d → value 2 3 (18*b+t) ≠ 0

def Bad (b q : Nat) : Prop :=
  if q < 6 then
    Dry (18*b+1) (18*b+42) ∧ Missing b (3*q+12) ∧ ¬ Group (18*b+(3*q+12))
  else
    let x := 18*b+3*(q-6)
    Group x ∧ Group (x+15) ∧ ¬ Dry (x+2) (x+27)

def model (b q a : Nat) : Bool :=
  if 8200 ≤ a then decide (q = a-8200) else env b a

private theorem agree (b q : Nat) (hr : r < 16) (hi : i < 512) :
    model b q (atom r i) = env b (atom r i) := by
  rw [model,ite_eq_right (by unfold atom; omega)]

private theorem at_bit (b q : Nat) (hr : r < 16) (hi : i < 512) :
    model b q (atom r i) = decide (value 2 3 (heap b r i) = 0) := by
  rw [agree b q hr hi,env,show (atom r i-1)/512 = r by unfold atom; omega,
    show (atom r i-1)%512 = i by unfold atom; omega]

private theorem at_tag (b q i : Nat) : model b q (tag i) = decide (q = i) := by
  simp [model,tag]

/-- In all game clauses, including those on boundary rows, the tags are absent. -/
private theorem play_model (b q r i j : Nat) : Holds (model b q) (rule r i j) := by
  have h := play b r i j
  unfold rule at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    dsimp only at h ⊢
    repeat' split
    all_goals
      simp (disch := omega) only [ite_eq_left,ite_eq_right,holds_union,holds_pos,
        holds_neg,holds_empty,holds_top,agree] at h ⊢
      all_goals assumption
  exact holds_top

private theorem site_ok (b q : Nat) (hd : d ≤ 30) (hi : i < 10) :
    model b q (site d i) = decide (value 2 3 (position (18*b+d) i) = 0) := by
  unfold site position
  split
  · rw [at_bit b q (r := 1) (i := 4*d+four i) (by decide)
      (by unfold four; split <;> omega)]
    have e : heap b 1 (4*d+four i) = 4*(18*b+d)+four i := by
      change 72*b+(4*d+four i) = _
      omega
    rw [e]
  rw [at_bit b q (r := 4) (i := 6*d+six i) (by decide)
    (by unfold six; split <;> omega)]
  have e : heap b 4 (6*d+six i) = 6*(18*b+d)+six i := by
    change 108*b+(6*d+six i) = _
    omega
  rw [e]

private theorem tagged (b : Nat) (hq : q < n) : Holds (model b q) (someTag n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [someTag,holds_union,holds_pos,at_tag,decide_eq_true_eq]
    by_cases e : q = n
    · exact .inl e
    exact .inr (ih (by omega))

private theorem guard {c : Clause} (h : q = i → Holds (model b q) c) :
    Holds (model b q) (neg (tag i) ||| c) := by
  rw [holds_union,holds_neg,at_tag,decide_eq_false_iff_not]
  by_cases e : q = i
  · exact .inr (h e)
  exact .inl e

private theorem failure_ok (q : Nat) (hd : d ≤ 30) (hn : n ≤ 10) (hk : k < n)
    (bad : value 2 3 (position (18*b+d) k) ≠ 0) :
    Holds (model b q) (failure d n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [failure,holds_union]
    by_cases e : k = n
    · subst k
      rw [holds_neg,site_ok b q hd (by omega),decide_eq_false_iff_not]
      exact .inl bad
    exact .inr (ih (by omega) (by omega))

private theorem found_ok (q : Nat) (hd : d ≤ 15) (hn : n ≤ 26) (hk : k < n)
    (z : value 2 3 (12*(18*b+d+2+k)) = 0) :
    Holds (model b q) (found d n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [found,holds_union]
    by_cases e : k = n
    · subst k
      rw [holds_pos,at_bit b q (r := 0) (i := 12*(d+2+n)) (by decide)
        (by omega),decide_eq_true_eq]
      left
      change value 2 3 (216*b+12*(d+2+n)) = 0
      rwa [show 216*b+12*(d+2+n) = 12*(18*b+d+2+n) by omega]
    exact .inr (ih (by omega) (by omega))

private theorem forward (h : Bad b q) (hq : q < 6) :
    Dry (18*b+1) (18*b+42) ∧ Missing b (3*q+12) ∧ ¬ Group (18*b+(3*q+12)) := by
  rwa [Bad,ite_eq_left hq] at h

private theorem reverse (h : Bad b (q+6)) :
    Group (18*b+3*q) ∧ Group (18*b+3*q+15) ∧ ¬ Dry (18*b+3*q+2) (18*b+3*q+27) := by
  rwa [Bad,ite_eq_right (by omega),Nat.add_sub_cancel] at h

private theorem clause_ok (hq : q < 12) (bad : Bad b q) (r i j : Nat) :
    Holds (model b q) (clause r i j) := by
  unfold clause
  split
  · exact play_model _ _ _ _ _
  split
  · exact tagged b hq
  split
  · rename_i cond
    apply guard
    rintro rfl
    rw [holds_neg,at_bit b q (r := 0) (i := 12*i) (by decide) (by omega),
      decide_eq_false_iff_not]
    change value 2 3 (216*b+12*i) ≠ 0
    rw [show 216*b+12*i = 12*(18*b+i) by omega]
    exact (forward bad (by omega)).1 _ (by omega) (by omega)
  split
  · rename_i cond
    apply guard
    rintro rfl
    rw [holds_neg,at_bit b q (r := 9) (i := 20+j) (by decide) (by omega),
      decide_eq_false_iff_not]
    exact (forward bad (by omega)).2.1 (20+j) (by omega) (by omega) cond.2.2.2
  split
  · apply guard
    rintro rfl
    obtain ⟨k,hk⟩ := Classical.not_forall.mp (forward bad (by omega)).2.2
    obtain ⟨lt,z⟩ := Classical.not_imp.mp hk
    exact failure_ok _ (by omega) (by decide) lt z
  split
  · rename_i cond
    apply guard
    intro e
    subst q
    rw [holds_pos,site_ok b _ (by omega) (by omega),decide_eq_true_eq]
    by_cases small : i < 10
    · rw [show i/10 = 0 by omega]
      exact (reverse bad).1 _ (by omega)
    rw [show 18*b+(3*j+15*(i/10)) = 18*b+3*j+15 by omega]
    exact (reverse bad).2.1 _ (by omega)
  split
  · rename_i cond
    apply guard
    intro e
    subst q
    obtain ⟨x,hx⟩ := Classical.not_forall.mp (reverse bad).2.2
    obtain ⟨l,hx⟩ := Classical.not_imp.mp hx
    obtain ⟨u,z⟩ := Classical.not_imp.mp hx
    apply found_ok _ (k := x-(18*b+3*i+2)) (by omega) (by decide) (by omega)
    rw [Nat.add_sub_of_le l]
    exact Classical.byContradiction z
  exact holds_top

theorem models (hq : q < 12) (bad : Bad b q) (t : Nat) :
    Holds (model b q) (PairTest.input t) := clause_ok hq bad _ _ _

end IMark.Long.Train.Twelve.PairTest
