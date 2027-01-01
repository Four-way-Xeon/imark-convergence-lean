import IMark.Research.PulseBook1
import IMark.Research.PulseBook2
import IMark.Research.Tracks

/-!
# The two branches of the local sample test

When the selected bit occurs at the central row, assume it occurs
at every test row. When it is absent, assume instead that the three
sample bits on each row agree with the central ones. The first case
forces a particular positive offset to be losing. The second forces
the centre to be winning.
-/

namespace IMark.Long.Pulse

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)
open SmoothDrop (p coeff)
open ScaleChange (offset)

abbrev Z (u x : Nat) := value u (5-u) x = 0
def Raw (u x j : Nat) := Z u (x+30*j-offset u)
def Mark (u x : Nat) := if u = 1 then Raw u x (2-u) else ¬ Raw u x (2-u)

def Compare (u x y : Nat) :=
  (Mark u x → Mark u y) ∧ (¬ Mark u x → ∀ j, j ≤ 2 → (Raw u x j ↔ Raw u y j))

def Test (u n : Nat) :=
  ∀ r, eligible r → Compare u (coeff 36*n) (coeff r*n)

def Result (u x : Nat) :=
  (Mark u x → Z u (x+(3-u))) ∧ (¬ Mark u x → ¬ Z u x)

structure Witness (u : Nat) where
  game : u = 1 ∨ u = 2
  n : Nat
  large : 100 ≤ n
  test : Test u n
  miss : ¬ Result u (coeff 36*n)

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

private theorem height (r : Nat) : 100 ≤ w.center r := by
  have pos : 0 < coeff r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact Nat.le_trans w.large (Nat.le_mul_of_pos_left _ pos)

private theorem half (eq : coeff r = 2*coeff (r-8)) (t : Nat) (ht : 90 ≤ t) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-8) ((t+180)/2) := by
  have le := w.height r
  have e : w.center r = 2*w.center (r-8) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem third (eq : coeff r = 3*coeff (r-1)) (t : Nat) (ht : 90 ≤ t) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+360)/3) := by
  have le := w.height r
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem read (r j : Nat) (hj : j ≤ 2) :
    w.env (p r (slot u j)) = true ↔ Raw u (w.center r) j := by
  have hi : slot u j < 384 := by unfold slot; omega
  have eq : w.heap r (slot u j) = w.center r+30*j-offset u := by
    unfold heap slot offset
    omega
  rw [w.read_cell _ hi,decide_eq_true_eq,eq]
  rfl

private theorem chosen_ok (r : Nat) :
    Holds w.env (flag u r) ↔ Mark u (w.center r) := by
  unfold flag Mark chosen
  split
  · rw [holds_pos,w.read r _ (by omega)]
  rw [holds_neg,Bool.eq_false_iff,ne_eq,w.read r _ (by omega)]

private theorem opposite_ok :
    Holds w.env (opposite u) ↔ ¬ Mark u (w.center 36) := by
  unfold opposite Mark chosen
  split
  · rw [holds_neg,Bool.eq_false_iff,ne_eq,w.read _ _ (by omega)]
  rw [holds_pos,w.read _ _ (by omega),Classical.not_not]

private theorem shift_miss :
    Holds w.env (opposite u ||| neg (p 36 (180+3-u))) := by
  have game := w.game
  have eq : w.heap 36 (180+3-u) = w.center 36+(3-u) := by unfold heap; omega
  rw [holds_union,w.opposite_ok,holds_neg,w.read_cell _ (by omega),decide_eq_false_iff_not,eq]
  have h : ¬ Result u (w.center 36) := w.miss
  unfold Result at h
  grind

private theorem centre_miss :
    Holds w.env (flag u 36 ||| pos (p 36 180)) := by
  have eq : w.heap 36 180 = w.center 36 := Nat.add_sub_cancel _ _
  rw [holds_union,w.chosen_ok,holds_pos,w.read_cell _ (by decide),decide_eq_true_eq,eq]
  have h : ¬ Result u (w.center 36) := w.miss
  unfold Result at h
  grind

private theorem link (ok : eligible r)
    (ht : t = slot u 0 ∨ t = slot u 1 ∨ t = slot u 2) :
    Holds w.env (flag u 36 ||| neg (p r t) ||| pos (p 36 t)) ∧
    Holds w.env (flag u 36 ||| pos (p r t) ||| neg (p 36 t)) := by
  have cond : ¬ Mark u (w.center 36) →
      (w.env (p 36 t) = true ↔ w.env (p r t) = true) := by
    intro no
    rcases ht with rfl|rfl|rfl <;>
      rw [w.read _ _ (by decide),w.read _ _ (by decide)] <;>
      exact (w.test r ok).2 no _ (by decide)
  constructor
  · rw [holds_union,holds_union,w.chosen_ok,holds_pos,holds_neg,Bool.eq_false_iff]
    grind
  rw [holds_union,holds_union,w.chosen_ok,holds_pos,holds_neg,Bool.eq_false_iff]
  grind

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (row u r t j) := by
  unfold row
  by_cases ht : 90 ≤ t ∧ t ≤ 270
  · rw [ite_eq_left ht]
    have := w.game
    have le := w.height r
    have rule := zero_rule w.game (show 4 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-u = w.heap r (t-u) by unfold heap; omega,
        show w.heap r t-(5-u) = w.heap r (t-(5-u)) by unfold heap; omega] at rule
    dsimp only
    split
    · rename_i ok
      apply expose
      rw [w.read_cell _ (by omega),w.read_cell _ (by omega),w.read_cell _ (by omega),
          w.read_cell _ (by omega),w.read_cell _ (by omega)]
      simp only [ne_eq,decide_eq_true_eq]
      rw [(w.half ok.2.1 t ht.1).1,(w.half ok.2.1 t ht.1).2,
          (w.third ok.2.2 t ht.1).1,(w.third ok.2.2 t ht.1).2] at rule
      exact rule
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ (by omega),w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ (by omega),w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.half hd.2.2 t ht.1
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ (by omega),w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.third hd.2.2 t ht.1
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ (by omega),w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z u (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · exact w.shift_miss
    split
    · exact w.centre_miss
    split
    · rename_i ok
      split
      · rw [holds_union,w.opposite_ok,w.chosen_ok]
        by_cases z : Mark u (w.center 36)
        · exact Or.inr ((w.test r ok).1 z)
        exact Or.inl z
      split
      · rename_i ht
        split
        · exact (w.link ok ht).1
        exact (w.link ok ht).2
      exact holds_top
    exact holds_top
  rw [ite_eq_right ht]
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs u i) := w.real_row _ _ _
  rcases w.game with rfl | rfl
  · exact Book1.impossible ok
  · exact Book2.impossible ok

end Witness

theorem local_test {u n : Nat} (g : u = 1 ∨ u = 2) (hn : 100 ≤ n)
    (ok : Test u n) : Result u (coeff 36*n) :=
  Classical.byContradiction fun miss => Witness.impossible ⟨g,n,hn,ok,miss⟩

end IMark.Long.Pulse
