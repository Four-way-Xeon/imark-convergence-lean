import IMark.Research.PulseSparseBook1
import IMark.Research.PulseSparseBook2
import IMark.Research.PulsePeriod
import IMark.Research.SmoothDrop

/-!
# Soundness of the three-reading test

If all twenty-five smooth multiples pass the test, the sample
at nine times the base is marked. This implication has no
periodicity or convergence hypothesis.
-/

namespace IMark.Long.Pulse

open ScaleChange (Rare offset)
open GrowthSquare (Everywhere)
open SmoothDrop (Seen step)

/-- The sparse observation reads just three sample positions. -/
def Signal (u m : Nat) := Rare u m ∨ (Rare u (m+(3-u)) ∧ ¬ Rare u (2*m))

instance (u m : Nat) : Decidable (Signal u m) := by unfold Signal; infer_instance

/-- The same reading at arbitrary bases, before restricting to multiples of five. -/
def Probe (u m : Nat) := Seen u m ∨ (Seen u (m+step u) ∧ ¬ Seen u (2*m))

theorem probe_five (u m : Nat) : Probe u (5*m) ↔ Signal u m := by
  unfold Probe Signal step
  rw [← Nat.mul_add,show 2*(5*m) = 5*(2*m) by omega,
    SmoothDrop.seen_five,SmoothDrop.seen_five,SmoothDrop.seen_five]

namespace SparseTest

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)
open SmoothDrop (index p)

structure Witness (u : Nat) where
  game : u = 1 ∨ u = 2
  n : Nat
  large : 5 ≤ n
  hit : Everywhere (Probe u) n 5
  miss : ¬ Seen u (9*n)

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

def center (r : Nat) := SmoothDrop.coeff r * w.n

private theorem scale (r : Nat) : coeff r = 5*SmoothDrop.coeff r := by
  unfold coeff SmoothDrop.coeff
  rw [Nat.mul_assoc]

private theorem bound (r : Nat) : coeff r ≤ w.center r := by
  rw [scale,center,Nat.mul_comm 5]
  exact Nat.mul_le_mul_left _ w.large

def heap (r t : Nat) := w.center r+t-180
def env (x : Nat) : Bool := decide (Z u (w.heap ((x-1)/384) ((x-1)%384)))

theorem read_cell (r : Nat) (ht : t < 384) :
    w.env (p r t) = decide (Z u (w.heap r t)) := by
  unfold env p
  rw [show (1+384*r+t-1)/384 = r by omega, show (1+384*r+t-1)%384 = t by omega]

private theorem half (eq : coeff r = 2*coeff (r-8)) (t : Nat) (ht : 185 ≤ coeff r+t) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-8) ((t+180)/2) := by
  have le : coeff r ≤ w.center r := w.bound r
  rw [scale,scale] at eq
  have e : w.center r = 2*w.center (r-8) := by
    rw [center,show SmoothDrop.coeff r = 2*SmoothDrop.coeff (r-8) by omega,Nat.mul_assoc]
    rfl
  unfold heap
  omega

private theorem third (eq : coeff r = 3*coeff (r-1)) (t : Nat) (ht : 185 ≤ coeff r+t) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+360)/3) := by
  have le : coeff r ≤ w.center r := w.bound r
  rw [scale,scale] at eq
  have e : w.center r = 3*w.center (r-1) := by
    rw [center,show SmoothDrop.coeff r = 3*SmoothDrop.coeff (r-1) by omega,Nat.mul_assoc]
    rfl
  unfold heap
  omega

private theorem sample {j m : Nat} (hj : j ≤ 2) (eq : w.center r = 6*m) :
    Holds w.env (mark u r j) ↔ Seen u (m+5*j) := by
  have ht : slot u j < 384 := by unfold slot; omega
  have hp : w.heap r (slot u j) = 6*(m+5*j)-offset u := by
    unfold heap slot
    rw [eq]
    unfold offset
    omega
  unfold mark Seen
  split
  · rw [holds_pos,w.read_cell _ ht,decide_eq_true_eq,hp]
  rw [holds_neg,w.read_cell _ ht,decide_eq_false_iff_not,hp]

private theorem negative {m : Nat} (eq : w.center r = 6*m) :
    Holds w.env (off u r) ↔ ¬ Seen u m := by
  have inv : Holds w.env (off u r) ↔ ¬ Holds w.env (mark u r 0) := by
    unfold off mark
    split
    · rw [holds_neg,holds_pos,Bool.eq_false_iff]
    rw [holds_pos,holds_neg,Bool.eq_false_iff]
    simp
  rw [inv,w.sample (by decide : 0 ≤ 2) eq,Nat.mul_zero,Nat.add_zero]

private theorem paired (ok : enabled r) :
    Holds w.env (mark u r 0 ||| mark u r (3-u)) ∧
      Holds w.env (mark u r 0 ||| off u (r+8)) := by
  obtain ⟨a,b,hi,hj⟩ := ok
  let m := index r*w.n
  rw [scale] at a
  rw [scale,scale] at b
  have base : w.center r = 6*m := by
    rw [center,show SmoothDrop.coeff r = 6*index r by omega,Nat.mul_assoc]
  have twice : w.center (r+8) = 6*(2*m) := by
    rw [center,show SmoothDrop.coeff (r+8) = 2*SmoothDrop.coeff r by omega,Nat.mul_assoc]
    change 2*w.center r = _
    rw [base]
    omega
  have seen : Probe u m := w.hit _ _ hi hj
  have := w.game
  rw [holds_union,holds_union,w.sample (by decide : 0 ≤ 2) base,
    w.sample (by omega : 3-u ≤ 2) base,w.negative twice,Nat.mul_zero,Nat.add_zero]
  unfold Probe SmoothDrop.step at seen
  grind

private theorem missing : Holds w.env (off u 11) := by
  have e : w.center 11 = 6*(9*w.n) := by
    rw [center,show SmoothDrop.coeff 11 = 54 by decide]
    omega
  exact (w.negative e).mpr w.miss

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
    have le : coeff r ≤ w.center r := w.bound r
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
    · rename_i yes
      exact (w.paired yes.2).1
    split
    · rename_i yes
      exact (w.paired yes.2).2
    exact w.missing
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs u i) := w.real_row _ _ _
  rcases w.game with rfl | rfl
  · exact Book1.impossible ok
  · exact Book2.impossible ok

end Witness

end SparseTest

theorem raw_nine {u n : Nat} (g : u = 1 ∨ u = 2) (hn : 5 ≤ n)
    (h : Everywhere (Probe u) n 5) : Seen u (9*n) :=
  Classical.byContradiction fun miss => SparseTest.Witness.impossible ⟨g,n,hn,h,miss⟩

theorem at_nine {u n : Nat} (g : u = 1 ∨ u = 2) (hn : 0 < n)
    (h : Everywhere (Signal u) n 5) : Rare u (9*n) := by
  apply (SmoothDrop.seen_five u _).mp
  rw [show 5*(9*n) = 9*(5*n) by omega]
  apply raw_nine g (by omega)
  intro i j hi hj
  rw [show GrowthSquare.place (5*n) i j = 5*GrowthSquare.place n i j by
    unfold GrowthSquare.place; ac_rfl,probe_five]
  exact h _ _ hi hj

end IMark.Long.Pulse
