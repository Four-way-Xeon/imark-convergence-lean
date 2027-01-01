import IMark.Research.Edge23Book
import IMark.Research.Edge23Cells

/-!
# Soundness of the boundary test in the actual game

All five failures use the same centre n. The clauses access only
positions at or to its left. The clocks record genuine residues
of n and every selected quotient satisfies its own move rule.
-/

namespace IMark.Long.Edge23

open Rank.Transfer.Check

inductive Fault (n : Nat) : Nat → Prop
  | lost (z : Hit n 0 0 0) (off : ¬12 ∣ n) : Fault n 1
  | two (m : 6 ∣ n) (x : ¬Hit n 0 0 2) (y : ¬Hit n 1 0 2) : Fault n 2
  | three (m : 6 ∣ n) (x : ¬Hit n 0 0 3) (y : ¬Hit n 0 1 3) : Fault n 3
  | left (m : 6 ∣ n) (x : ¬Hit n 0 0 1) (y : Hit n 0 1 3) : Fault n 4
  | residue (m : 2 ∣ n) (r : n%3 = 1) (x : Hit n 0 0 1) : Fault n 5

structure Witness where
  n : Nat
  big : 512 ≤ n
  heavy : 36 ≤ W n
  mode : Nat
  bad : Fault n mode

namespace Witness

variable (w : Witness) {i j r t v l : Nat} {f : Nat → Nat → Nat}

def env (x : Nat) : Bool :=
  if x < 8 then decide (w.mode = x)
  else if x < 200 then decide (w.n%2^((x-8)/32) = (x-8)%32)
  else if x < 640 then decide (w.n%3^((x-200)/81) = (x-200)%81)
  else decide (Hit w.n ((x-640)/512/5) ((x-640)/512%5) ((x-640)%512))

private theorem read (hj : j ≤ 4) (ht : t < 512) :
    w.env (p i j t) = decide (Hit w.n i j t) := by
  unfold env p
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  let x := 640+512*(5*i+j)+t-640
  rw [show x/512/5 = i by unfold x; omega,
    show x/512%5 = j by unfold x; omega,show x%512 = t by unfold x; omega]

private theorem ca (hi : i ≤ 5) (t : Nat) :
    w.env (a i t) = decide (w.n%2^i = t%2^i) := by
  have h : 2^i ≤ 32 := Nat.pow_le_pow_right (by decide) hi
  have := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 2) (n := i))
  unfold env a
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  let x := 8+32*i+t%2^i-8
  rw [show x/32 = i by unfold x;omega,show x%32 = t%2^i by unfold x;omega]

private theorem cb (hi : i ≤ 4) (t : Nat) :
    w.env (b i t) = decide (w.n%3^i = t%3^i) := by
  have h : 3^i ≤ 81 := Nat.pow_le_pow_right (by decide) hi
  have := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 3) (n := i))
  unfold env b
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  let x := 200+81*i+t%3^i-200
  rw [show x/81 = i by unfold x;omega,show x%81 = t%3^i by unfold x;omega]

private theorem some_clock
    (read : ∀ i ≤ l, ∀ t, w.env (f i t) = decide (w.n%v^i = t%v^i))
    (hi : i ≤ l) (hr : w.n%v^i < r) : Holds w.env (someClock (f i) r) := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero _ hr)
  | succ r ih =>
    rw [someClock,holds_union,holds_pos,read i hi,decide_eq_true_eq]
    by_cases eq : w.n%v^i = r
    · exact .inr (by rw [← eq,Nat.mod_mod])
    exact .inl (ih (by omega))

private theorem clock_ok (hv : 0 < v)
    (read : ∀ i ≤ l, ∀ t, w.env (f i t) = decide (w.n%v^i = t%v^i))
    (hi : i ≤ l) (t q : Nat) : Holds w.env (clock v f i t q) := by
  unfold clock
  split
  · exact w.some_clock read hi (Nat.mod_lt _ (Nat.pow_pos hv))
  split
  · rw [holds_union,holds_neg,holds_pos,read i hi,read (i-1) (by omega),
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.n%v^i = t%v^i
    · have d : v^(i-1) ∣ v^i := Nat.pow_dvd_pow _ (by omega)
      exact .inr (by rw [← Nat.mod_mod_of_dvd w.n d,e,Nat.mod_mod_of_dvd _ d])
    exact .inl e
  exact holds_top

private theorem distinct_ok (read : ∀ i ≤ l, ∀ t, w.env (f i t) = decide (w.n%v^i = t%v^i))
    (hi : i ≤ l) (r s : Nat) : Holds w.env (distinct v f i r s) := by
  unfold distinct
  split
  · rename_i terms
    rw [holds_union,holds_neg,holds_neg,read i hi,read i hi,
      decide_eq_false_iff_not,decide_eq_false_iff_not,Nat.mod_eq_of_lt terms.2,
      Nat.mod_eq_of_lt (by omega : s < v^i)]
    omega
  exact holds_top

private theorem either {P Q : Prop} (h : P → Q) : ¬ P ∨ Q := by
  by_cases a : P
  · exact .inr (h a)
  exact .inl a

private theorem real_cell (i j t q : Nat) : Holds w.env (localRule i j t q) := by
  unfold localRule
  dsimp only
  split
  · exact holds_top
  have hi : i ≤ 5 := by omega
  have hj : j ≤ 4 := by omega
  have ht : t < 512 := by omega
  have big := w.big
  split
  · rw [holds_union,holds_union,holds_union,holds_union,holds_union,holds_union,
      holds_neg,holds_neg,holds_pos,holds_pos,holds_pos,holds_pos,holds_pos,
      w.ca hi,w.cb hj,w.read hj ht,w.read hj (by omega),w.read hj (by omega),w.read hj ht,
      w.read (by omega) ht]
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    have := rule (n := w.n) (i := i) (j := j) (t := t) (by omega)
    grind
  split
  · rw [holds_union,holds_neg,holds_neg,w.read hj ht,w.read hj (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    exact either fun h => h.no_sub (by omega) (by decide)
  split
  · rw [holds_union,holds_neg,holds_neg,w.read hj ht,w.read hj (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    exact either fun h => h.no_sub (by omega) (by decide)
  split
  · rw [holds_union,holds_neg,holds_neg,w.read hj ht,w.read hj ht,
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    exact either fun h => h.no_half (by omega)
  split
  · rw [holds_union,holds_neg,holds_neg,w.read hj ht,w.read (by omega) ht,
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    exact either fun h => h.no_third (by omega)
  split
  · rw [holds_neg,w.read hj ht,decide_eq_false_iff_not]
    exact cost (by omega) w.heavy (by omega) (by omega) (by omega)
  split
  · rw [holds_union,holds_neg,holds_pos,w.read hj ht,w.ca hi,decide_eq_false_iff_not,decide_eq_true_eq]
    exact either fun h => (h.clock (by omega)).1
  split
  · rw [holds_union,holds_neg,holds_pos,w.read hj ht,w.cb hj,decide_eq_false_iff_not,decide_eq_true_eq]
    exact either fun h => (h.clock (by omega)).2
  exact holds_top

private theorem selected (ht : t ≤ 5) : w.env t = decide (w.mode = t) := by
  rw [env,ite_eq_left (by omega)]

private theorem real_fault (t q : Nat) : Holds w.env (fault t q) := by
  have bad := w.bad
  have allowed : 1 ≤ w.mode ∧ w.mode ≤ 5 := by generalize hm : w.mode = m at bad ⊢; cases bad <;> decide
  unfold fault
  split
  · simp only [holds_union,holds_pos,w.selected (by decide : 1 ≤ 5),
      w.selected (by decide : 2 ≤ 5),w.selected (by decide : 3 ≤ 5),
      w.selected (by decide : 4 ≤ 5),w.selected (by decide : 5 ≤ 5),decide_eq_true_eq]
    omega
  split
  · split
    · rw [holds_union,holds_neg,holds_pos,w.selected (by decide),
        w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_true_eq]
      generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_neg,w.selected (by decide),
      w.ca (by decide),w.cb (by decide)]
    simp only [decide_eq_false_iff_not,Nat.reducePow]
    generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> omega
  split
  · have low : 2 ≤ t := by omega
    have ht : t ≤ 5 := by omega
    split
    · rw [holds_union,holds_neg,holds_pos,w.selected ht,w.ca (by decide),
        decide_eq_false_iff_not,decide_eq_true_eq]
      generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> omega
    split
    · rw [holds_union,holds_neg,holds_pos,w.selected ht,w.cb (by decide),
        decide_eq_false_iff_not,decide_eq_true_eq]
      split <;> generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> omega
    split
    · split <;> rw [holds_union,holds_neg,holds_neg,w.selected (by decide),
        w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
      all_goals generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
    split
    · split <;> rw [holds_union,holds_neg,holds_neg,w.selected (by decide),
        w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
      all_goals generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
    split
    · split
      · rw [holds_union,holds_neg,holds_neg,w.selected (by decide),
          w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
        generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
      rw [holds_union,holds_neg,holds_pos,w.selected (by decide),
        w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_true_eq]
      generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
    rw [holds_union,holds_neg,holds_pos,w.selected (by decide),
      w.read (by decide) (by decide),decide_eq_false_iff_not,decide_eq_true_eq]
    generalize hm : w.mode = m at bad ⊢ <;> cases bad <;> simp_all
  exact holds_top

private theorem real_row (k t q : Nat) : Holds w.env (row k t q) := by
  unfold row
  split
  · exact w.real_cell _ _ _ _
  split
  · exact w.clock_ok (by decide : 0 < 2) (fun _ => w.ca) (by omega : k-30 ≤ 5) _ _
  split
  · exact w.clock_ok (by decide : 0 < 3) (fun _ => w.cb) (by omega : k-36 ≤ 4) _ _
  split
  · exact w.real_fault _ _
  split
  · exact w.distinct_ok (fun _ => w.ca) (by omega : (k-44)%7 ≤ 5) _ _
  split
  · exact w.distinct_ok (fun _ => w.cb) (by omega : (k-44)%7 ≤ 4) _ _
  exact holds_top

include w in
theorem absurd : False :=
  impossible (f := w.env) (fun _ => w.real_row _ _ _)

end Witness

end IMark.Long.Edge23
