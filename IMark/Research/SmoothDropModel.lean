import IMark.Research.SmoothDropBook1
import IMark.Research.SmoothDropBook2
import IMark.Research.Tracks

/-!
# Semantics of the two-offset test

The variable x ranges over all positive integers. At x = 5*n the
predicate Seen is exactly the marked sample of ScaleChange. A change
is directed from a marked sample to an unmarked one on multiplication
by two or three.
-/

namespace IMark.Long.SmoothDrop

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)
open ScaleChange (offset)

abbrev Z (u x : Nat) := value u (5-u) x = 0

def Seen (u x : Nat) := if u = 1 then Z u (6*x-offset u) else ¬ Z u (6*x-offset u)

def Arrow (u x : Nat) := Seen u x ∧ (¬ Seen u (2*x) ∨ ¬ Seen u (3*x))

def Pair (u x : Nat) := Arrow u x ∨ Arrow u (x+step u)

instance (u : Nat) : DecidablePred (Seen u) := fun i => by unfold Seen; infer_instance
instance (u : Nat) : DecidablePred (Arrow u) := fun i => by unfold Arrow; infer_instance
instance (u : Nat) : DecidablePred (Pair u) := fun i => by unfold Pair; infer_instance

def Found (u n : Nat) := ∃ i j : Nat, 2^i*3^j ≤ cap u ∧ Pair u (2^i*3^j*n)

structure Witness (u : Nat) where
  game : u = 1 ∨ u = 2
  n : Nat
  large : 1 ≤ n
  root : Z u (source u*n)
  miss : ¬ Found u n

namespace Witness

variable {u : Nat} (w : Witness u) {r t : Nat}

private theorem zero_rule (hs : u = 1 ∨ u = 2) {x : Nat} (h : 4 ≤ x) :
    Z u x ↔ ¬ Z u (x-(5-u)) ∧ ¬ Z u (x-u) ∧
      (2 ∣ x → ¬ Z u (x/2)) ∧ (3 ∣ x → ¬ Z u (x/3)) := by
  have hz := real_zero_iff (u := u) (v := 5-u) (by omega) (by omega)
    (by omega : 5-u ≤ x)
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b,c,d⟩
    apply hz.mpr
    exact ⟨a,b,fun g => (gate_cases g).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

def center (r : Nat) := coeff r * w.n
def heap (r t : Nat) := w.center r+t-180
def env (x : Nat) : Bool := decide (Z u (w.heap ((x-1)/384) ((x-1)%384)))

theorem read_cell (r : Nat) (ht : t < 384) :
    w.env (p r t) = decide (Z u (w.heap r t)) := by
  unfold env p
  rw [show (1+384*r+t-1)/384 = r by omega, show (1+384*r+t-1)%384 = t by omega]

private theorem half (eq : coeff r = 2*coeff (r-8)) (t : Nat) (ht : 185 ≤ coeff r+t) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-8) ((t+180)/2) := by
  have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
  have e : w.center r = 2*w.center (r-8) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem third (eq : coeff r = 3*coeff (r-1)) (t : Nat) (ht : 185 ≤ coeff r+t) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+360)/3) := by
  have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem root_clause : Holds w.env (pos (p (anchor u) 180)) := by
  have eq : w.heap (anchor u) 180 = source u*w.n := Nat.add_sub_cancel _ _
  rw [holds_pos]
  rw [w.read_cell _ (by decide),decide_eq_true_eq,eq]
  exact w.root

private theorem directed (ht : t < 384) (d : Nat) (hd : d = 2 ∨ d = 3) :
    Holds w.env (edge u r t d) := by
  unfold edge
  split
  · rename_i ok
    obtain ⟨eq,capIndex,slot,child⟩ := ok
    let m := index r*w.n+shift u t
    have absent : ¬ Pair u (index r*w.n) :=
      fun yes => w.miss ⟨r/8-1,r%8-1,capIndex,yes⟩
    have no : ¬ Arrow u m := by
      unfold Pair at absent
      unfold m shift
      split
      · exact fun h => absent (Or.inl h)
      · exact fun h => absent (Or.inr h)
    have keep : Seen u m → Seen u (d*m) := by
      unfold Arrow at no
      rcases hd with rfl|rfl <;> grind
    have centerEq : w.center r = 6*(index r*w.n) := by rw [center,eq,Nat.mul_assoc]
    have start : w.heap r t = 6*m-offset u := by
      unfold heap m shift
      rw [centerEq]
      unfold offset at *
      split <;> omega
    have game := w.game
    have hi : nextCol u t d < 384 := by
      unfold nextCol shift step
      rcases hd with rfl|rfl <;> split <;> omega
    have finish : w.heap (nextRow r d) (nextCol u t d) = 6*(d*m)-offset u := by
      have z : w.center (nextRow r d) = d*w.center r := by rw [center,child,Nat.mul_assoc]; rfl
      unfold heap nextCol m
      rw [z,centerEq]
      unfold offset
      rcases hd with rfl|rfl <;> omega
    unfold Seen at keep
    dsimp only
    split <;> rw [holds_union] <;>
      simp only [holds_pos,holds_neg,w.read_cell _ ht,w.read_cell _ hi,
        decide_eq_true_eq,decide_eq_false_iff_not,start,finish] <;> grind
  exact holds_top

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (row u r t j) := by
  unfold row
  split
  · rename_i ht
    have := w.game
    have le : coeff r ≤ w.center r := Nat.le_mul_of_pos_right _ w.large
    have rule := zero_rule w.game (show 4 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-u = w.heap r (t-u) by unfold heap; omega,
        show w.heap r t-(5-u) = w.heap r (t-(5-u)) by unfold heap; omega] at rule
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
      by_cases z : Z u (w.heap r t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.half hd.2.2 t ht.2.2
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.third hd.2.2 t ht.2.2
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · exact w.root_clause
    split
    · exact w.directed ht.2.1 _ (.inl rfl)
    exact w.directed ht.2.1 _ (.inr rfl)
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs u i) := w.real_row _ _ _
  rcases w.game with rfl | rfl
  · exact Book1.impossible ok
  · exact Book2.impossible ok

end Witness

theorem of_anchor {u n : Nat} (g : u = 1 ∨ u = 2) (hn : 1 ≤ n)
    (z : Z u (source u*n)) : Found u n :=
  Classical.byContradiction fun miss => Witness.impossible ⟨g,n,hn,z,miss⟩

end IMark.Long.SmoothDrop
