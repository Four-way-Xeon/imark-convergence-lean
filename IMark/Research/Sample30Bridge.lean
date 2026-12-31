import IMark.Research.Neighbours23Copy
import IMark.Research.Sample30Book17
import IMark.Research.Sample30Book23

/-!
# From losing multiples of five to two fixed sample progressions

One losing centre among the 36 heaps 180n, 180n+5, ..., 180n+175
forces a winning heap in each of two finite lists of samples. For
residue 17 there are at most 37 samples. For residue 23 there are at
most 122. The neighbourhoods are independent of the size of n.
-/

namespace IMark.Long.Sample30

open Neighbours23 (Z zero_rule)
open Rank.Transfer.Check

/-- At multiplier a, check indices a*n-1 through a*n+a inclusive. -/
def Found (h n : Nat) : Prop :=
  ∃ a, a ∈ scales h ∧ ∃ j, j ≤ a+1 ∧ ¬ Z (30*(a*n+j-1)+h)

structure Witness where
  h : Nat
  good : h = 17 ∨ h = 23
  n : Nat
  large : 8 ≤ n
  root : ∃ k, k < 36 ∧ Z (180*n+5*k)
  miss : ¬ Found h n

namespace Witness

variable (w : Witness) {r t : Nat}

def center (r : Nat) := coeff w.h r * w.n
def heap (r t : Nat) := w.center r+t-36
def env (u : Nat) : Bool := decide (Z (w.heap ((u-1)/2048) ((u-1)%2048)))

theorem read_cell (r : Nat) (ht : t < 2048) :
    w.env (p r t) = decide (Z (w.heap r t)) := by
  unfold env p
  rw [show (1+2048*r+t-1)/2048 = r by omega, show (1+2048*r+t-1)%2048 = t by omega]

private theorem height (r : Nat) : 40 ≤ w.center r := by
  have h : 5 ≤ coeff w.h r := by
    unfold coeff
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact Nat.mul_le_mul h w.large

private theorem first (m : Nat) (h : ∃ k, k < m ∧ k < 36 ∧ Z (180*w.n+5*k)) :
    Holds w.env (start w.h m) := by
  obtain ⟨k,hm,hk,hz⟩ := h
  induction m with
  | zero => omega
  | succ m ih =>
    rw [start,holds_union]
    by_cases e : k = m
    · subst m
      left
      rw [holds_pos,w.read_cell _ (by omega),decide_eq_true_eq,heap,center]
      have a : coeff w.h (target w.h) = 180 := by
        have := w.good
        rcases this with g|g <;> rw [g] <;> decide
      rwa [a, show 180*w.n + (36+5*k)-36 = 180*w.n+5*k by omega]
    exact Or.inr (ih (by omega))

private theorem half (eq : coeff w.h r = 2*coeff w.h (r-stride w.h)) (t : Nat) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-stride w.h) ((t+36)/2) := by
  have := w.height (r-stride w.h)
  have e : w.center r = 2*w.center (r-stride w.h) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem third (eq : coeff w.h r = 3*coeff w.h (r-1)) (t : Nat) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+72)/3) := by
  have := w.height (r-1)
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem sample (ht : 6 ≤ t)
    (ha : coeff w.h r / 30 ∈ scales w.h) (hd : coeff w.h r % 30 = 0)
    (hi : t ≤ coeff w.h r+66) (hm : (t+24)%30 = w.h) : Z (w.heap r t) := by
  let a := coeff w.h r / 30
  let j := (t+24)/30-1
  have ec : w.center r = 30*(a*w.n) := by
    unfold center
    rw [← Nat.mul_assoc,show 30*a = coeff w.h r by unfold a; omega]
  have := w.height r
  have := w.good
  have le : j ≤ a+1 := by unfold a j; omega
  have eq : w.heap r t = 30*(a*w.n+j-1)+w.h := by unfold heap j; omega
  exact Classical.byContradiction fun bad =>
    w.miss ⟨a, ha, j, le, by rwa [← eq]⟩

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (row w.h r t j) := by
  unfold row
  split
  · obtain ⟨k,lt,h⟩ := w.root
    exact w.first 36 ⟨k,lt,lt,h⟩
  split
  · rename_i ht
    have := w.height r
    have rule := zero_rule (show 3 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-2 = w.heap r (t-2) by unfold heap; omega,
        show w.heap r t-3 = w.heap r (t-3) by unfold heap; omega] at rule
    dsimp only
    split
    · rename_i ok
      apply expose
      rw [w.read_cell _ ht.2,w.read_cell _ (by omega),w.read_cell _ (by omega),
          w.read_cell _ (by omega),w.read_cell _ (by omega)]
      simp only [ne_eq,decide_eq_true_eq]
      rw [(w.half ok.2.1 t).1,(w.half ok.2.1 t).2,
          (w.third ok.2.2 t).1,(w.third ok.2.2 t).2] at rule
      exact rule
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap r t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap r t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.half hd.2.2 t
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.third hd.2.2 t
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hs
      rw [holds_pos,w.read_cell _ ht.2,decide_eq_true_eq]
      exact w.sample ht.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    exact holds_top
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs w.h i) := w.real_row _ _ _
  rcases w.good with h|h
  · rw [h] at ok
    exact Book17.impossible ok
  · rw [h] at ok
    exact Book23.impossible ok

end Witness

variable {n m h : Nat}

theorem at_group (hh : h = 17 ∨ h = 23) (large : 8 ≤ n)
    (root : ∃ k, k < 36 ∧ Z (180*n+5*k)) : Found h n :=
  Classical.byContradiction fun miss => Witness.impossible ⟨h, hh, n, large, root, miss⟩

theorem at_center (hh : h = 17 ∨ h = 23) (large : 288 ≤ m) (hit : Z (5*m)) :
    Found h (m/36) :=
  at_group hh (by omega) ⟨m%36, by omega, by rwa [show 180*(m/36)+5*(m%36) = 5*m by omega]⟩

end IMark.Long.Sample30
