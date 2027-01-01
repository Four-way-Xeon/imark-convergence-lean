import IMark.Research.CrossBook
import IMark.Research.OneBitModel
import IMark.Research.SplitCountCore

/-!
# Joint mismatch patterns for the two starred games

A pair consists of two predictions in the same game. The two games
may have different starting heaps, initial values and aligned bases.
An error flag is true if the two predictions in that game disagree
about whether the heap is losing.

If the first pair has not merged by offset 62, the flags (1,0)
must occur among the 32 offsets 34 through 65. The second pair
has the symmetric property. If both pairs still disagree, then
(1,1) also occurs. These claims use the true division followers.
-/

namespace IMark.Long.Cross

open Rank SplitCount Tracks

structure Pair (u v : Nat) where
  start : Nat
  base : Nat
  large : 108 ≤ base
  aligned : 36 ∣ base
  after : start+v ≤ base
  f : Nat → Nat
  g : Nat → Nat
  left : Follows u v start f
  right : Follows u v start g

variable {u v : Nat} {p q : Bool}

def Pair.Stable (x : Pair u v) (t : Nat) := SameFrom x.f x.g (x.base+t)

def Pair.flag (x : Pair u v) (j : Nat) : Bool :=
  decide (¬ (x.f (x.base+34+j) = 0 ↔ x.g (x.base+34+j) = 0))

def Has (x : Pair 1 4) (y : Pair 2 3) (p q : Bool) :=
  ∃ j, j < 32 ∧ x.flag j = p ∧ y.flag j = q

private theorem Pair.diff (x : Pair u v) (g : Star u v) (late : ¬ x.Stable 62)
    (t : Nat) (ht : t ≤ 62) :
    ∃ k, k < v ∧ ¬ (x.f (x.base+t+k) = 0 ↔ x.g (x.base+t+k) = 0) := by
  have := x.after
  apply Classical.byContradiction
  intro no
  have agree : SameFrom x.f x.g (x.base+t) :=
    history g.pos.1 g.pos.2 x.left x.right (by omega)
      (fun k hk => Classical.byContradiction (fun bad => no ⟨k,hk,bad⟩))
  exact late (agree.later (by omega))

namespace Checks
open Rank.Transfer.Check

private def board (x : Pair u v) (g : Star u v) (late : ¬ x.Stable 62) :
    Panel (plan u v) where
  ok := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Spec.Valid plan <;> decide
  base := x.base
  aligned := x.aligned
  large := x.large
  f := x.f
  g := x.g
  rule := by
    rintro t ht _ (rfl|rfl)
    · exact zero_iff x.left (Nat.le_trans x.after ht)
    exact zero_iff x.right (Nat.le_trans x.after ht)
  diff := x.diff g late

private theorem holds_differ {w : Env} {i : Nat} :
    Holds w (differ p i) ↔ w i ≠ p := by
  cases p <;> simp [differ]

private theorem model (a : Panel (plan 1 4)) (b : Panel (plan 2 3))
    (miss : ∀ j, j < 32 →
      ¬ (decide (¬ (a.f (a.base+34+j) = 0 ↔ a.g (a.base+34+j) = 0)) = p ∧
         decide (¬ (b.f (b.base+34+j) = 0 ↔ b.g (b.base+34+j) = 0)) = q))
    (n : Nat) : Holds (a.extend (fun i => b.extend (fun _ => false) (i-1))) (input p q n) := by
  unfold input
  dsimp only
  split
  · exact a.play_ok _ _ _ _
  · exact OneBit.after_clause a (b.play_ok _ _ _ _)
  · exact a.compare_ok _ _ _
  · exact OneBit.after_clause a (b.compare_ok _ _ _)
  unfold exclude
  split
  · rename_i h
    have ha := a.large
    have hb := b.large
    rw [holds_union,holds_differ,holds_differ,OneBit.after,a.read_err _ (by omega),
      b.read_err _ (by omega)]
    specialize miss _ h
    generalize (n-1)%65536 = j at *
    rw [show a.base-4+(38+j) = a.base+34+j by omega,
      show b.base-4+(38+j) = b.base+34+j by omega]
    exact Classical.or_iff_not_imp_left.mpr fun z hq => miss ⟨Classical.byContradiction z,hq⟩
  exact holds_top

theorem three (x : Pair 1 4) (y : Pair 2 3)
    (hx : ¬ x.Stable 62) (hy : ¬ y.Stable 62) :
    Has x y false true ∧ Has x y true false ∧ Has x y true true := by
  let a := board x (.inl ⟨rfl,rfl⟩) hx
  let b := board y (.inr ⟨rfl,rfl⟩) hy
  refine ⟨?_,?_,?_⟩
  · exact Classical.byContradiction fun ne =>
      impossible1 (model a b (fun j h bad => ne ⟨j,h,bad⟩))
  · exact Classical.byContradiction fun ne =>
      impossible2 (model a b (fun j h bad => ne ⟨j,h,bad⟩))
  exact Classical.byContradiction fun ne =>
    impossible3 (model a b (fun j h bad => ne ⟨j,h,bad⟩))

end Checks

theorem Pair.clear (x : Pair u v) {t j : Nat} (h : x.Stable t) (hj : t ≤ 34+j) :
    x.flag j = false := by
  rw [flag,decide_eq_false_iff_not]
  exact fun n => n (h _ (by omega))

variable {x : Pair 1 4} {y : Pair 2 3}

/-- Failure in game one forces an error specific to game one. -/
theorem left_only (hx : ¬ x.Stable 62) (y : Pair 2 3) : Has x y true false := by
  by_cases hy : y.Stable 62
  · obtain ⟨k,hk,bad⟩ := x.diff (.inl ⟨rfl,rfl⟩) hx 62 (by decide)
    refine ⟨28+k,by omega,?_,y.clear hy (by omega)⟩
    rw [Pair.flag,decide_eq_true_eq,show x.base+34+(28+k) = x.base+62+k by omega]
    exact bad
  exact (Checks.three x y hx hy).2.1

/-- Failure in game two forces an error specific to game two. -/
theorem right_only (x : Pair 1 4) (hy : ¬ y.Stable 62) : Has x y false true := by
  by_cases hx : x.Stable 62
  · obtain ⟨k,hk,bad⟩ := y.diff (.inr ⟨rfl,rfl⟩) hy 62 (by decide)
    refine ⟨28+k,by omega,x.clear hx (by omega),?_⟩
    rw [Pair.flag,decide_eq_true_eq,show y.base+34+(28+k) = y.base+62+k by omega]
    exact bad
  exact (Checks.three x y hx hy).1

/-- Two failures force a simultaneous error. -/
theorem simultaneous (hx : ¬ x.Stable 62) (hy : ¬ y.Stable 62) : Has x y true true :=
  (Checks.three x y hx hy).2.2

/-- R lists the error patterns whose occurrence triggers an alarm. -/
def Quiet (R : Bool → Bool → Prop) (x : Pair 1 4) (y : Pair 2 3) :=
  ∀ j, j < 32 → ¬ R (x.flag j) (y.flag j)

/-- Logical meaning of a quiet joint observation. -/
def Reads (R : Bool → Bool → Prop) (A B : Prop) :=
  (R true false → A) ∧ (R false true → B) ∧ (R true true → A ∨ B)

variable {R : Bool → Bool → Prop}

theorem Quiet.rules (h : Quiet R x y) : Reads R (x.Stable 62) (y.Stable 62) := by
  have absent {p q : Bool} (bad : R p q) (seen : Has x y p q) : False := by
    obtain ⟨j,hj,rfl,rfl⟩ := seen
    exact h j hj bad
  refine ⟨fun bad => Classical.byContradiction (fun hx => absent bad (left_only hx y)),
    fun bad => Classical.byContradiction (fun hy => absent bad (right_only x hy)),?_⟩
  intro bad
  exact Classical.or_iff_not_imp_left.mpr fun hx =>
    Classical.byContradiction fun hy => absent bad (simultaneous hx hy)

theorem quiet_of_rules (good : ¬ R false false)
    (h : Reads R (x.Stable 34) (y.Stable 34)) : Quiet R x y := by
  intro j _ bad
  cases hx : x.flag j <;> cases hy : y.flag j <;> rw [hx,hy] at bad
  · exact good bad
  · exact Bool.noConfusion (hy.symm.trans (y.clear (h.2.1 bad) (by omega)))
  · exact Bool.noConfusion (hx.symm.trans (x.clear (h.1 bad) (by omega)))
  rcases h.2.2 bad with a|b
  · exact Bool.noConfusion (hx.symm.trans (x.clear a (by omega)))
  exact Bool.noConfusion (hy.symm.trans (y.clear b (by omega)))

end IMark.Long.Cross
