import IMark.Research.Baseline17Book1
import IMark.Research.Baseline17Book2
import IMark.Research.Tracks

/-!
# An unconditional sample with a bounded number of preimages

In either game the certificate supplies, for every k, a sample at
some m = a*k+b. The shift delta makes k recoverable from m and a.
A fixed sample can therefore be selected by at most as many starting
indices as there are distinct scales.
-/

namespace IMark.Long.Baseline17

open Rank.Transfer.Check Tracks
open AffineSample.Scheme (play)

abbrev Z (u x : Nat) := value u (5-u) x = 0

/-- Winning in the first game and losing in the second game. -/
def Typical (u m : Nat) : Prop :=
  if u = 1 then ¬ Z u (30*m+17) else Z u (30*m+17)

instance (u m : Nat) : Decidable (Typical u m) := by unfold Typical; infer_instance

def indices (u m : Nat) := (scales u).map fun a => (m+delta u a)/a-8

def Found (u n : Nat) : Prop :=
  ∃ m, n ≤ m ∧ m ≤ cap u*(n+8)+extra u ∧ Typical u m ∧ n ∈ indices u m

structure Witness (u : Nat) where
  n : Nat
  game : u = 1 ∨ u = 2
  miss : ¬ Found u n

namespace Witness

variable {u r t d : Nat} (w : Witness u)

def heap (r t : Nat) := coeff r*w.n+(base r+t)
def env (x : Nat) : Bool := decide (Z u (w.heap ((x-1)/512) ((x-1)%512)))

private theorem read_p (r : Nat) (ht : t < 512) :
    w.env (p r t) = true ↔ Z u (w.heap r t) := by
  unfold env p
  rw [show (1+512*r+t-1)/512 = r by omega, show (1+512*r+t-1)%512 = t by omega,
    decide_eq_true_eq]

private theorem read_neg (r : Nat) (ht : t < 512) :
    Holds w.env (neg (p r t)) ↔ ¬ Z u (w.heap r t) := by
  rw [holds_neg,Bool.eq_false_iff,ne_eq,w.read_p _ ht]

private theorem marked_cell (ok : marked u r t) :
    ¬ Typical u ((coeff r/30)*w.n+(base r+t)/30) := by
  intro found
  apply w.miss
  let a := coeff r/30
  let b := (base r+t)/30
  obtain ⟨_,ha,_,recover,upper⟩ := ok
  have bounds : 0 < a ∧ a ≤ cap u := by
    have small : 0 < coeff r/30 ∧ coeff r/30 ≤ cap u := by
      rcases w.game with h|h <;> rw [h] at ha ⊢ <;> simp [scales,cap] at ha ⊢ <;> omega
    exact small
  have le := Nat.le_mul_of_pos_left w.n bounds.1
  have hi := Nat.mul_le_mul_right (w.n+8) bounds.2
  rw [Nat.mul_add a, Nat.mul_comm a 8] at hi
  change b ≤ 8*a+extra u at upper
  refine ⟨a*w.n+b,by omega,by omega,found,?_⟩
  apply List.mem_map.mpr
  refine ⟨a,ha,?_⟩
  rw [Nat.add_assoc, Nat.mul_add_div bounds.1]
  change (b+delta u a)/a = 8 at recover
  rw [recover,Nat.add_sub_cancel]

private theorem sample (ht : t < 512) (ok : marked u r t) :
    Holds w.env (if u = 1 then pos (p r t) else neg (p r t)) := by
  have off := w.marked_cell ok
  obtain ⟨ha,_,hb,_,_⟩ := ok
  have eq : w.heap r t = 30*((coeff r/30)*w.n+(base r+t)/30)+17 := by
    unfold heap
    rw [Nat.mul_add 30,← Nat.mul_assoc 30, show 30*(coeff r/30) = coeff r by omega]
    omega
  unfold Typical at off
  split
  · rename_i e
    rw [ite_eq_left e] at off
    rw [holds_pos,w.read_p _ ht,eq]
    exact Classical.byContradiction off
  · rename_i e
    rw [ite_eq_right e] at off
    rwa [w.read_neg _ ht,eq]

private theorem parent_cell (hd : d = 2 ∨ d = 3) (ok : gate r t d) :
    d ∣ w.heap r t ∧ (w.env (p (parent r d) (column r t d)) = true ↔
      Z u (w.heap r t/d)) := by
  obtain ⟨a,b,lo,hi⟩ := ok
  have hp : 0 < d := by omega
  rw [w.read_p _ hi]
  unfold heap
  rw [a,Nat.mul_assoc d,Nat.mul_add_div hp,column,Nat.add_sub_of_le lo]
  refine ⟨?_,Iff.rfl⟩
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) b

private theorem excluded (ht : t < 512) (big : 5 ≤ base r+t)
    (hd : d = 2 ∨ d = 3) (ok : gate r t d) :
    Holds w.env (neg (p r t) ||| neg (p (parent r d) (column r t d))) := by
  obtain ⟨dvd,read⟩ := w.parent_cell hd ok
  rw [holds_union,w.read_neg _ ht,holds_neg,Bool.eq_false_iff,ne_eq,read]
  by_cases h : Z u (w.heap r t)
  · right
    apply quotient_ne hd _ _
    · unfold heap
      rcases hd with rfl|rfl <;> omega
    · rwa [Nat.mul_div_cancel' dvd]
  exact Or.inl h

private theorem may_play (ht : t < 512) (big : 5 ≤ base r+t)
    (lo : 5-u ≤ t) (ha : 6 ∣ coeff r)
    (h₂ : 2 ∣ base r+t → gate r t 2) (h₃ : 3 ∣ base r+t → gate r t 3) :
    Holds w.env (play (p r t) (p r (t-u)) (p r (t-(5-u)))
      (p (parent r 2) (column r t 2)) (p (parent r 3) (column r t 3)) (base r+t)) := by
  have := w.game
  rw [play, holds_union,holds_union,holds_union,holds_union,holds_pos,holds_pos,holds_pos,
    w.read_p _ ht,w.read_p _ (by omega),w.read_p _ (by omega)]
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
  · have e : 2 ∣ base r+t := by unfold heap at d; omega
    left
    right
    rw [ite_eq_left e,holds_pos]
    exact (w.parent_cell (Or.inl rfl) (h₂ e)).2.mpr z
  · have e : 3 ∣ base r+t := by unfold heap at d; omega
    right
    rw [ite_eq_left e,holds_pos]
    exact (w.parent_cell (Or.inr rfl) (h₃ e)).2.mpr z

theorem real_row (r t j : Nat) : Holds w.env (row u r t j) := by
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
      rw [holds_union,w.read_neg _ ht.1,w.read_neg _ (by omega)]
      by_cases z : Z u (w.heap r t)
      · right
        rw [show w.heap r (t-u) = w.heap r t-u by unfold heap; omega]
        exact sub_u_ne (by omega) (by unfold heap; omega) z
      exact Or.inl z
    split
    · rename_i ok
      rw [holds_union,w.read_neg _ ht.1,w.read_neg _ (by omega)]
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
      exact w.sample ht.1 ok.2
    exact holds_top
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs u i) := w.real_row _ _ _
  rcases w.game with rfl | rfl
  · exact Book1.impossible ok
  · exact Book2.impossible ok

end Witness

theorem cover {u : Nat} (hu : u = 1 ∨ u = 2) (k : Nat) : Found u k :=
  Classical.byContradiction fun miss => Witness.impossible ⟨k,hu,miss⟩

end IMark.Long.Baseline17
