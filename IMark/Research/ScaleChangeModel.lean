import IMark.Research.ScaleChangeBook1
import IMark.Research.ScaleChangeBook2
import IMark.Research.Tracks

/-!
# Soundness of the dilation test for the two starred games

The test works for every positive sample index, including one. A
hypothetical exception assigns the actual outcomes to the variables
of the resolution certificate. The pure multiples in the premises
force a change at an explicitly shifted index.
-/

namespace IMark.Long.ScaleChange

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)

abbrev Z (u x : Nat) := value u (5-u) x = 0

/-- Starting with n = 1 gives heaps 17 and 23 respectively. -/
def Bit (u n : Nat) := Z u (30*n-offset u)

def Rare (u n : Nat) := if u = 1 then Bit u n else ¬ Bit u n

def Diff (u n : Nat) := ¬ ((Bit u n ↔ Bit u (2*n)) ∧ (Bit u n ↔ Bit u (3*n)))

instance (u : Nat) : DecidablePred (Bit u) := fun n => by unfold Bit; infer_instance
instance (u : Nat) : DecidablePred (Rare u) := fun n => by unfold Rare; infer_instance
instance (u : Nat) : DecidablePred (Diff u) := fun n => by unfold Diff; infer_instance

def Forced (u n : Nat) := Rare u (144*n+1) ∧ ¬ Rare u ((4-u)*(144*n+1))

structure Witness (u : Nat) where
  game : u = 1 ∨ u = 2
  n : Nat
  large : 1 ≤ n
  pins : ∀ a, a ∈ powers u → Rare u (a*n)
  miss : ¬ Forced u n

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
def heap (r t : Nat) := w.center r+t-120
def env (x : Nat) : Bool := decide (Z u (w.heap ((x-1)/256) ((x-1)%256)))

theorem read_cell (r : Nat) (ht : t < 256) :
    w.env (p r t) = decide (Z u (w.heap r t)) := by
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

private theorem sampled (ht : t < 256) (ok : marked u r t) :
    Holds w.env (if u = 1 then pos (p r t) else neg (p r t)) := by
  obtain ⟨eq,mem,loc⟩ := ok
  have start : w.heap r t = 30*((coeff r/30)*w.n)-offset u := by
    unfold heap center
    rw [← Nat.mul_assoc 30,← eq,loc]
    unfold offset
    omega
  have h := w.pins _ mem
  unfold Rare Bit at h
  split at h
  · rename_i e
    rw [ite_eq_left e,holds_pos,w.read_cell _ ht,decide_eq_true_eq,start]
    exact h
  · rename_i e
    rw [ite_eq_right e,holds_neg,w.read_cell _ ht,decide_eq_false_iff_not,start]
    exact h

theorem failure : Holds w.env (goal u) := by
  have h := w.miss
  rcases w.game with rfl|rfl
  · change ¬ (Z 1 (30*(144*w.n+1)-13) ∧ ¬ Z 1 (30*(3*(144*w.n+1))-13)) at h
    rw [goal,ite_eq_left rfl,holds_union,holds_neg,holds_pos,w.read_cell _ (by decide),
      w.read_cell _ (by decide),decide_eq_false_iff_not,decide_eq_true_eq]
    rw [show w.heap 38 137 = 30*(144*w.n+1)-13 by
         change 4320*w.n+137-120 = _; omega,
        show w.heap 39 197 = 30*(3*(144*w.n+1))-13 by
         change 12960*w.n+197-120 = _; omega]
    grind
  · change ¬ (¬ Z 2 (30*(144*w.n+1)-7) ∧ ¬ ¬ Z 2 (30*(2*(144*w.n+1))-7)) at h
    rw [goal,ite_eq_right (by decide : ¬ 2 = 1),holds_union,holds_pos,holds_neg,
      w.read_cell _ (by decide),w.read_cell _ (by decide),decide_eq_true_eq,
      decide_eq_false_iff_not]
    rw [show w.heap 38 143 = 30*(144*w.n+1)-7 by
         change 4320*w.n+143-120 = _; omega,
        show w.heap 45 173 = 30*(2*(144*w.n+1))-7 by
         change 8640*w.n+173-120 = _; omega]
    grind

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
    · rename_i hs
      exact w.sampled ht.2.1 hs.2
    exact w.failure
  exact holds_top

include w in
theorem impossible : False := by
  have ok (i : Nat) : Holds w.env (inputs u i) := w.real_row _ _ _
  rcases w.game with rfl | rfl
  · exact Book1.impossible ok
  · exact Book2.impossible ok

end Witness

/-- A prescribed directed change from pure multiplicative input. -/
theorem force {u n : Nat} (g : u = 1 ∨ u = 2) (hn : 1 ≤ n)
    (pins : ∀ a, a ∈ powers u → Rare u (a*n)) : Forced u n :=
  Classical.byContradiction fun miss => Witness.impossible ⟨g,n,hn,pins,miss⟩

end IMark.Long.ScaleChange
