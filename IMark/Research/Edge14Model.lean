import IMark.Research.Edge14Book
import IMark.Research.Edge14Cells

/-!
# Soundness of the boundary test in the actual game

All fifteen failures use the same centre n. The clauses access only
positions at or to its left. The clocks record genuine residues
of n and every selected quotient satisfies its own move rule.
-/

namespace IMark.Long.Edge14

open Rank.Transfer.Check

open Edge23 (d someClock clock distinct)

structure Witness where
  n : Nat
  big : 1024 ≤ n
  heavy : 124 ≤ W n
  mode : Nat

namespace Witness

variable (w : Witness) {i j r t v l : Nat} {f : Nat → Nat → Nat}

def env (x : Nat) : Bool :=
  if x < 16 then decide (w.mode = x)
  else if x < 208 then decide (w.n%2^((x-16)/32) = (x-16)%32)
  else if x < 640 then decide (w.n%3^((x-208)/81) = (x-208)%81)
  else decide (Hit w.n ((x-640)/1024/5) ((x-640)/1024%5) ((x-640)%1024))

theorem read (hj : j ≤ 4) (ht : t < 1024) :
    w.env (p i j t) = decide (Hit w.n i j t) := by
  unfold env p
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  let x := 640+1024*(5*i+j)+t-640
  rw [show x/1024/5 = i by unfold x; omega,
    show x/1024%5 = j by unfold x; omega,show x%1024 = t by unfold x; omega]

theorem ca (hi : i ≤ 5) (t : Nat) :
    w.env (a i t) = decide (w.n%2^i = t%2^i) := by
  have h : 2^i ≤ 32 := Nat.pow_le_pow_right (by decide) hi
  have := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 2) (n := i))
  unfold env a
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  let x := 16+32*i+t%2^i-16
  rw [show x/32 = i by unfold x;omega,show x%32 = t%2^i by unfold x;omega]

private theorem cb (hi : i ≤ 4) (t : Nat) :
    w.env (b i t) = decide (w.n%3^i = t%3^i) := by
  have h : 3^i ≤ 81 := Nat.pow_le_pow_right (by decide) hi
  have := Nat.mod_lt t (Nat.pow_pos (by decide : 0 < 3) (n := i))
  unfold env b
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  let x := 208+81*i+t%3^i-208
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
  have ht : t < 1024 := by omega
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

private theorem selected (ht : t ≤ 15) : w.env t = decide (w.mode = t) := by
  rw [env,ite_eq_left (by omega)]

structure Trial : Prop where
  range : 1 ≤ w.mode ∧ w.mode ≤ 15
  assume : ∀ q, Holds w.env (req w.mode q)

private theorem real_fault (e : w.Trial) (t q : Nat) : Holds w.env (fault t q) := by
  unfold fault
  split
  · have := e.range
    simp only [holds_union,holds_pos,w.selected (by decide : 1 ≤ 15),
      w.selected (by decide : 2 ≤ 15),
      w.selected (by decide : 3 ≤ 15),
      w.selected (by decide : 4 ≤ 15),
      w.selected (by decide : 5 ≤ 15),
      w.selected (by decide : 6 ≤ 15),
      w.selected (by decide : 7 ≤ 15),
      w.selected (by decide : 8 ≤ 15),
      w.selected (by decide : 9 ≤ 15),
      w.selected (by decide : 10 ≤ 15),
      w.selected (by decide : 11 ≤ 15),
      w.selected (by decide : 12 ≤ 15),
      w.selected (by decide : 13 ≤ 15),
      w.selected (by decide : 14 ≤ 15),
      w.selected (by decide : 15 ≤ 15),decide_eq_true_eq]
    omega
  split
  · rw [holds_union,holds_neg,w.selected (by omega),decide_eq_false_iff_not]
    by_cases h : w.mode = t
    · subst t
      exact .inr (e.assume q)
    exact .inl h
  exact holds_top

private theorem real_row (e : w.Trial) (k t q : Nat) : Holds w.env (row k t q) := by
  unfold row
  split
  · exact w.real_cell _ _ _ _
  split
  · exact w.clock_ok (by decide : 0 < 2) (fun _ => w.ca) (by omega : k-30 ≤ 5) _ _
  split
  · exact w.clock_ok (by decide : 0 < 3) (fun _ => w.cb) (by omega : k-36 ≤ 4) _ _
  split
  · exact w.real_fault e _ _
  split
  · exact w.distinct_ok (fun _ => w.ca) (by omega : (k-44)%7 ≤ 5) _ _
  split
  · exact w.distinct_ok (fun _ => w.cb) (by omega : (k-44)%7 ≤ 4) _ _
  exact holds_top

theorem absurd (e : w.Trial) : False :=
  impossible (f := w.env) (fun _ => w.real_row e _ _ _)

end Witness

end IMark.Long.Edge14
