import IMark.Research.PulseModularClause
import IMark.Research.PulsePeriod

/-!
# Soundness of the modular test

A match at n compares the first 21 positive samples with those at
each of the specified smooth multiples of n. The verified opening
bits come from a separate computation of the genuine recurrence.
-/

namespace IMark.Long.Pulse.Modular

open Rank.Transfer.Check Tracks
open AffineSample.Scheme (play)
open ScaleChange (Rare)

def Match (u n a b : Nat) : Prop :=
  ∀ i j, i ≤ a → j ≤ b → ∀ q, 1 ≤ q → q ≤ 21 →
    (Rare u q ↔ Rare u (2^i*3^j*n+q))

structure Witness (u δ : Nat) where
  n : Nat
  game : u = 1 ∨ u = 2
  test : Match u (origin δ n) 3 3

private theorem valid.down {r t s : Nat} (h : valid r t) (hs : s ≤ t) : valid r s :=
  ⟨h.1,fun hi => ⟨(h.2 (by omega)).1,Nat.lt_of_le_of_lt hs (h.2 (by omega)).2⟩⟩

namespace Witness

variable {u δ r t d : Nat} (w : Witness u δ)

def heap (r t : Nat) := coeff r*w.n+(base δ r+t)
def env (x : Nat) : Bool := decide (Z u (w.heap (index x) (slot x)))

private theorem read_p (r : Nat) (ht : valid r t) :
    w.env (p r t) = true ↔ Z u (w.heap r t) := by
  have hi : index (p r t) = r ∧ slot (p r t) = t := by
    unfold index slot p
    by_cases small : t < 208
    · rw [ite_eq_left small]
      have := ht.1
      split <;> omega
    rw [ite_eq_right small]
    obtain ⟨⟨_,_⟩,hi⟩ := ht.2 (by omega)
    have := ht.1
    split
    · omega
    dsimp only
    omega
  rw [env,hi.1,hi.2,decide_eq_true_eq]

private theorem read_neg (r : Nat) (ht : valid r t) :
    Holds w.env (neg (p r t)) ↔ ¬ Z u (w.heap r t) := by
  rw [holds_neg,Bool.eq_false_iff,ne_eq,w.read_p _ ht]

private theorem cell (ht : valid r t) (ok : marked u δ r t) :
    (initial u).testBit (opening u t) = true ↔ Z u (w.heap r t) := by
  have g := w.game
  have known := Sparse.base_sound (u := u) (v := 5-u) (n := 640) (x := initial u)
    (by omega) (by omega) (by rcases g with rfl|rfl <;> decide +kernel)
  obtain ⟨lo,hi,_,_,ha,hs,hb⟩ := ok
  have eq : w.heap r t = 30*(scale r * origin δ w.n) + opening u t := by
    rw [heap,hb,ha,show origin δ w.n = 7776*w.n + origin δ 0 by unfold origin; omega,
      Nat.mul_add (scale r), Nat.mul_add 30,
      Nat.mul_assoc 30 (scale r) (origin δ 0),← Nat.add_assoc]
    congr 2
    rw [show 233280 = 30*7776 by decide]
    ac_rfl
  have small : opening u t < 640 := by unfold opening; omega
  have first := known (opening u t) small
  change (initial u).testBit (opening u t) = true ↔ value u (5-u) (0+opening u t) = 0 at first
  rw [Nat.zero_add] at first
  have matchAt := w.test (r/10-6) (r%10-6) (by have := ht.1; omega) (by omega) _ lo hi
  rw [← hs] at matchAt
  have loc : w.heap r t = 30*(scale r * origin δ w.n + sample u t)-ScaleChange.offset u := by
    rw [eq,Nat.mul_add]
    unfold ScaleChange.offset opening
    omega
  rw [loc,first]
  unfold Rare ScaleChange.Bit at matchAt
  split at matchAt
  · exact matchAt
  exact Classical.byContradiction fun bad => bad (by
    change (Z u (30*sample u t-ScaleChange.offset u) ↔ _)
    grind)

private theorem prescribed (ht : valid r t) (ok : marked u δ r t) :
    Holds w.env (if (initial u).testBit (opening u t) then pos (p r t) else neg (p r t)) := by
  have eq := w.cell ht ok
  split
  · rw [holds_pos,w.read_p _ ht,← eq]
    assumption
  rw [w.read_neg _ ht,← eq]
  assumption

private theorem parent_cell (hd : d = 2 ∨ d = 3) (ok : gate δ r t d) :
    d ∣ w.heap r t ∧ (w.env (p (parent r d) (column δ r t d)) = true ↔
      Z u (w.heap r t/d)) := by
  obtain ⟨a,b,lo,hi⟩ := ok
  have hp : 0 < d := by omega
  rw [w.read_p _ hi]
  unfold heap
  rw [a,Nat.mul_assoc d,Nat.mul_add_div hp,column,Nat.add_sub_of_le lo]
  refine ⟨?_,Iff.rfl⟩
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) b

private theorem excluded (ht : valid r t) (big : 5 ≤ base δ r+t)
    (hd : d = 2 ∨ d = 3) (ok : gate δ r t d) :
    Holds w.env (neg (p r t) ||| neg (p (parent r d) (column δ r t d))) := by
  obtain ⟨dvd,read⟩ := w.parent_cell hd ok
  rw [holds_union,w.read_neg _ ht,holds_neg,Bool.eq_false_iff,ne_eq,read]
  by_cases h : Z u (w.heap r t)
  · right
    apply quotient_ne hd _ _
    · unfold heap
      rcases hd with rfl|rfl <;> omega
    · rwa [Nat.mul_div_cancel' dvd]
  exact Or.inl h

private theorem may_play (ht : valid r t) (big : 5 ≤ base δ r+t)
    (lo : 5-u ≤ t) (ha : 6 ∣ coeff r)
    (h₂ : 2 ∣ base δ r+t → gate δ r t 2) (h₃ : 3 ∣ base δ r+t → gate δ r t 3) :
    Holds w.env (play (p r t) (p r (t-u)) (p r (t-(5-u)))
      (p (parent r 2) (column δ r t 2)) (p (parent r 3) (column δ r t 3)) (base δ r+t)) := by
  have := w.game
  rw [play, holds_union,holds_union,holds_union,holds_union,holds_pos,holds_pos,holds_pos,
    w.read_p _ ht,w.read_p _ (ht.down (by omega)),w.read_p _ (ht.down (by omega))]
  by_cases a : Z u (w.heap r t)
  · exact Or.inl (Or.inl (Or.inl (Or.inl a)))
  by_cases b : Z u (w.heap r (t-u))
  · exact Or.inl (Or.inl (Or.inl (Or.inr b)))
  by_cases c : Z u (w.heap r (t-(5-u)))
  · exact Or.inl (Or.inl (Or.inr c))
  have g := gate_of_ne (by omega : 0 < u) (by omega : u < 5-u)
    (show 5-u ≤ w.heap r t by unfold heap; omega) a
    (by rwa [show w.heap r t-(5-u) = w.heap r (t-(5-u)) by unfold heap; omega])
    (by rwa [show w.heap r t-u = w.heap r (t-u) by unfold heap; omega])
  have div : 6 ∣ coeff r*w.n := Nat.dvd_mul_right_of_dvd ha _
  rcases gate_cases g with ⟨d,z⟩|⟨d,z⟩
  · have e : 2 ∣ base δ r+t := by unfold heap at d; omega
    left
    right
    rw [ite_eq_left e,holds_pos]
    exact (w.parent_cell (Or.inl rfl) (h₂ e)).2.mpr z
  · have e : 3 ∣ base δ r+t := by unfold heap at d; omega
    right
    rw [ite_eq_left e,holds_pos]
    exact (w.parent_cell (Or.inr rfl) (h₃ e)).2.mpr z

theorem real_row (r t j : Nat) : Holds w.env (row u δ r t j) := by
  unfold row
  split
  · rename_i ht
    have := w.game
    dsimp only
    split
    · rename_i ok
      exact w.may_play ht.1 ht.2 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2
    split
    · rename_i ok
      rw [holds_union,w.read_neg _ ht.1,w.read_neg _ (ht.1.down (by omega))]
      by_cases z : Z u (w.heap r t)
      · right
        rw [show w.heap r (t-u) = w.heap r t-u by unfold heap; omega]
        exact sub_u_ne (by omega) (by unfold heap; omega) z
      exact Or.inl z
    split
    · rename_i ok
      rw [holds_union,w.read_neg _ ht.1,w.read_neg _ (ht.1.down (by omega))]
      by_cases z : Z u (w.heap r t)
      · right
        rw [show w.heap r (t-(5-u)) = w.heap r t-(5-u) by unfold heap; omega]
        exact sub_v_ne (by omega) (by unfold heap; omega) z
      exact Or.inl z
    split
    · rename_i ok
      exact w.excluded ht.1 ht.2 (.inl rfl) ok.2
    split
    · rename_i ok
      exact w.excluded ht.1 ht.2 (.inr rfl) ok.2
    split
    · rename_i ok
      exact w.prescribed ht.1 ok.2
    exact holds_top
  exact holds_top

end Witness

theorem exclude {u δ : Nat} (g : u = 1 ∨ u = 2)
    (no : ∀ {f : Env}, (∀ z, Holds f (inputs u δ z)) → False) (k : Nat) :
    ¬ Match u (origin δ k) 3 3 := by
  intro h
  let w : Witness u δ := ⟨k,g,h⟩
  exact no (f := w.env) fun _ => w.real_row _ _ _

end IMark.Long.Pulse.Modular
