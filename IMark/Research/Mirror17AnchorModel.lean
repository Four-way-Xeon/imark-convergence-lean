import IMark.Research.Mirror17AnchorBook
import IMark.Research.ScaleChangeModel

/-!
# Interpreting the anchor certificate

The proposition at the anchor is the genuine losing bit. The seventeen
other designated variables are genuine samples in the first game.
-/

namespace IMark.Long.Mirror17Anchor

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)
open ScaleChange (p coeff Rare)

abbrev Z (x : Nat) := value 1 4 x = 0

def Found (n : Nat) := ∃ a j, (a,j) ∈ tests ∧ Rare 1 (a*n+j)

structure Witness where
  n : Nat
  large : 1 ≤ n
  hit : Z (2160*n)
  miss : ¬ Found n

namespace Witness

variable (w : Witness) {r t : Nat}

private theorem zero_rule {x : Nat} (h : 4 ≤ x) :
    Z x ↔ ¬ Z (x-4) ∧ ¬ Z (x-1) ∧
      (2 ∣ x → ¬ Z (x/2)) ∧ (3 ∣ x → ¬ Z (x/3)) := by
  have hz := real_zero_iff (u := 1) (v := 4) (by omega) (by omega)
    (by omega : 4 ≤ x)
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b,c,d⟩
    apply hz.mpr
    exact ⟨a,b,fun g => (gate_cases g).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

def center (r : Nat) := coeff r * w.n
def heap (r t : Nat) := w.center r+t-120
def env (x : Nat) : Bool := decide (Z (w.heap ((x-1)/256) ((x-1)%256)))

theorem read_cell (r : Nat) (ht : t < 256) :
    w.env (p r t) = decide (Z (w.heap r t)) := by
  unfold env p
  rw [show (1+256*r+t-1)/256 = r by omega, show (1+256*r+t-1)%256 = t by omega]

private theorem half (eq : coeff r = 2*coeff (r-7)) (t : Nat) (ht : 125 ≤ coeff r+t) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-7) ((t+120)/2) := by
  have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
  have e : w.center r = 2*w.center (r-7) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem third (eq : coeff r = 3*coeff (r-1)) (t : Nat) (ht : 125 ≤ coeff r+t) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+240)/3) := by
  have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem sampled (ht : t < 256) (ok : marked r t) :
    Holds w.env (neg (p r t)) := by
  obtain ⟨eq,mem,loc⟩ := ok
  have start : w.heap r t = 30*((coeff r/30)*w.n+(t-107)/30)-13 := by
    unfold heap center
    rw [Nat.mul_add,← Nat.mul_assoc 30,← eq]
    omega
  rw [holds_neg,w.read_cell _ ht,decide_eq_false_iff_not,start]
  exact fun z => w.miss ⟨_,_,mem,z⟩

theorem anchor : Holds w.env (pos (p 31 120)) := by
  rw [holds_pos,w.read_cell _ (by decide),decide_eq_true_eq]
  change Z (2160*w.n+120-120)
  rw [Nat.add_sub_cancel]
  exact w.hit

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (row r t j) := by
  unfold row
  split
  · rename_i ht
    have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
    have rule := zero_rule (show 4 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-1 = w.heap r (t-1) by unfold heap; omega,
        show w.heap r t-4 = w.heap r (t-4) by unfold heap; omega] at rule
    dsimp only
    split
    · rename_i ok
      apply expose
      rw [w.read_cell _ ht.2.1,w.read_cell _ (by omega),w.read_cell _ (by omega),
          w.read_cell _ (by omega),w.read_cell _ (by omega)]
      simp only [ne_eq,decide_eq_true_eq]
      rw [(w.half ok.2.1 t ht.2.2).1,(w.half ok.2.1 t ht.2.2).2,
          (w.third ok.2.2 t ht.2.2).1,(w.third ok.2.2 t ht.2.2).2] at rule
      exact rule
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap r t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap r t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.half hd.2.2 t ht.2.2
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.third hd.2.2 t ht.2.2
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hs
      exact w.sampled ht.2.1 hs.2
    exact w.anchor
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs i) := w.real_row _ _ _
  exact Book.impossible ok

end Witness

theorem at_anchor {n : Nat} (hn : 1 ≤ n) (z : Z (2160*n)) : Found n :=
  Classical.byContradiction fun miss => Witness.impossible ⟨n,hn,z,miss⟩

end IMark.Long.Mirror17Anchor
