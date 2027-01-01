import IMark.Research.Mirror17Clause
import IMark.Research.Tracks

/-!
# Interpreting the mirror test in the actual game

The Boolean variables encode ordinary outcomes, except for row
24, which records a transition from a losing multiple of five to
a winning one. A hypothetical counterexample supplies all inputs.
-/

namespace IMark.Long.Mirror17

open Rank.Transfer.Check Tracks
open AffineSample.Scheme (play)

abbrev Z (x : Nat) := value 1 4 x = 0

def Ending (m : Nat) : Prop := Z (5*m) ∧ ¬ Z (5*m+5)

/-- Only the indicated neighbourhoods in the progression are tested. -/
def Found (n : Nat) : Prop :=
  ∃ a, a ∈ multipliers ∧ ∃ j, j ≤ a+5 ∧ Z (30*(a*n+j-3)+17)

private theorem zero_rule {x : Nat} (h : 4 ≤ x) :
    Z x ↔ ¬ Z (x-4) ∧ ¬ Z (x-1) ∧
      (2 ∣ x → ¬ Z (x/2)) ∧ (3 ∣ x → ¬ Z (x/3)) := by
  have hz := real_zero_iff (u := 1) (v := 4) (by decide) (by decide) h
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b,c,d⟩
    apply hz.mpr
    exact ⟨a,b,fun g => (gate_cases g).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

structure Witness where
  n : Nat
  large : 20 ≤ n
  run : ∃ k, k < 36 ∧ Ending (36*n+k)
  miss : ¬ Found n

namespace Witness

variable (w : Witness) {r s t : Nat}

def center (r : Nat) := coeff r*w.n
def heap (r t : Nat) := w.center r+t-96

/-- This slightly wider range also covers the auxiliary row. -/
private theorem separated (hr : r ≤ 24) (hs : s ≤ 24) (lt : r < s) :
    offset r + coeff r + 192 ≤ offset s := by
  have all : ∀ i j : Fin 25, i.val < j.val →
      offset i.val + coeff i.val + 192 ≤ offset j.val := by decide +kernel
  exact all ⟨r,by omega⟩ ⟨s,by omega⟩ lt

private def Meaning (r t : Nat) : Prop :=
  if r = 24 then Ending (36*w.n+t) else Z (w.heap r t)

noncomputable def env (u : Nat) : Bool := by
  classical
  exact decide (∃ r t, r ≤ 24 ∧ t < coeff r+192 ∧ p r t = u ∧ w.Meaning r t)

private theorem read_cell (hr : r ≤ 24) (ht : t < coeff r+192) :
    w.env (p r t) = true ↔ w.Meaning r t := by
  classical
  rw [env,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨r,t,hr,ht,rfl,h⟩⟩
  rintro ⟨s,b,hs,hb,eq,h⟩
  unfold p at eq
  have e : s = r := by
    rcases Nat.lt_trichotomy s r with lt|same|lt
    · have := separated hs hr lt
      omega
    · exact same
    · have := separated hr hs lt
      omega
  subst s
  rwa [show t = b by omega]

private theorem read_p (hr : r < 24) (ht : t < coeff r+192) :
    w.env (p r t) = true ↔ Z (w.heap r t) := by
  rw [w.read_cell (by omega) ht,Meaning,ite_eq_right (by omega)]

private theorem read_tag (ht : t < 36) :
    w.env (p 24 t) = true ↔ Ending (36*w.n+t) := by
  rw [w.read_cell (by decide) (by omega),Meaning,ite_eq_left rfl]

private theorem height (r : Nat) : 100 ≤ w.center r := by
  have h : 5 ≤ coeff r := by
    unfold coeff
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact Nat.mul_le_mul h w.large

private theorem first (m : Nat) (h : ∃ k, k < m ∧ k < 36 ∧ Ending (36*w.n+k)) :
    Holds w.env (last m) := by
  obtain ⟨k,hm,hk,hz⟩ := h
  induction m with
  | zero => omega
  | succ m ih =>
    rw [last,holds_union]
    by_cases e : k = m
    · subst m
      left
      rwa [holds_pos,w.read_tag hk]
    exact Or.inr (ih (by omega))

private theorem off {z : Bool} : z = false ↔ ¬ z = true := Bool.eq_false_iff

private theorem tags (t j : Nat) : Holds w.env (tag t j) := by
  unfold tag
  split
  · rename_i ht
    have pt : 96+5*t < coeff 10+192 := by change _ < 180+192; omega
    have ps : 101+5*t < coeff 10+192 := by change _ < 180+192; omega
    have co : w.center 10 = 180*w.n := rfl
    split
    · rw [holds_union,holds_neg,holds_pos,off,w.read_tag ht,
        w.read_p (by decide) pt,heap,co,
        show 180*w.n+(96+5*t)-96 = 5*(36*w.n+t) by omega]
      unfold Ending
      grind only
    · rw [holds_union,holds_neg,holds_neg,off,off,w.read_tag ht,
        w.read_p (by decide) ps,heap,co,
        show 180*w.n+(101+5*t)-96 = 5*(36*w.n+t)+5 by omega]
      unfold Ending
      grind only
  exact holds_top

private theorem half (hr : r < 24) (lo : 4 ≤ r) (ht : t ≤ coeff r+186) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    (w.env (p (r-4) ((t+96)/2)) = true ↔ Z (w.heap r t/2)) := by
  have table : ∀ r : Fin 24, 4 ≤ r.val → coeff r.val = 2*coeff (r.val-4) := by decide +kernel
  have eq : coeff r = 2*coeff (r-4) := table ⟨r,hr⟩ lo
  have := w.height (r-4)
  have e : w.center r = 2*w.center (r-4) := by rw [center,eq,Nat.mul_assoc]; rfl
  rw [w.read_p (by omega) (by omega)]
  unfold heap
  rw [show w.center r+t-96 = 2*w.center (r-4)+t-96 by omega,
      show (2*w.center (r-4)+t-96)/2 = w.center (r-4)+(t+96)/2-96 by omega]
  exact ⟨by omega,Iff.rfl⟩

private theorem third (hr : r < 24) (lo : 0 < r%4) (ht : t ≤ coeff r+186) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧
    (w.env (p (r-1) ((t+192)/3)) = true ↔ Z (w.heap r t/3)) := by
  have table : ∀ r : Fin 24, 0 < r.val%4 → coeff r.val = 3*coeff (r.val-1) := by decide +kernel
  have eq : coeff r = 3*coeff (r-1) := table ⟨r,hr⟩ lo
  have := w.height (r-1)
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  rw [w.read_p (by omega) (by omega)]
  unfold heap
  rw [show w.center r+t-96 = 3*w.center (r-1)+t-96 by omega,
      show (3*w.center (r-1)+t-96)/3 = w.center (r-1)+(t+192)/3-96 by omega]
  exact ⟨by omega,Iff.rfl⟩

private theorem sample (ht : 6 ≤ t) (hi : t ≤ coeff r+186)
    (ha : coeff r/30 ∈ multipliers) (hd : coeff r%30 = 0) (hm : t%30 = 23) :
    ¬ Z (w.heap r t) := by
  let a := coeff r/30
  have ec : w.center r = 30*(a*w.n) := by
    unfold center
    rw [← Nat.mul_assoc,show 30*a = coeff r by unfold a; omega]
  have := w.height r
  apply Classical.byContradiction
  intro bad
  apply w.miss
  refine ⟨a,ha,t/30,by unfold a; omega,?_⟩
  rw [show 30*(a*w.n+t/30-3)+17 = w.heap r t by unfold heap; omega]
  exact Classical.byContradiction bad

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (row r t j) := by
  unfold row
  split
  · obtain ⟨k,lt,h⟩ := w.run
    exact w.first 36 ⟨k,lt,lt,h⟩
  split
  · exact w.tags t j
  split
  · rename_i ht
    have hr : r < 24 := by omega
    have := w.height r
    have rule := zero_rule (show 4 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-1 = w.heap r (t-1) by unfold heap; omega,
        show w.heap r t-4 = w.heap r (t-4) by unfold heap; omega] at rule
    have cur := w.read_p hr (by omega : t < coeff r+192)
    have sub1 := w.read_p hr (by omega : t-1 < coeff r+192)
    have sub4 := w.read_p hr (by omega : t-4 < coeff r+192)
    dsimp only
    split
    · rename_i ok
      obtain ⟨d₂,b₂⟩ := w.half hr ok.2.1 ht.2
      obtain ⟨d₃,b₃⟩ := w.third hr ok.2.2 ht.2
      apply expose
      simp only [ne_eq,cur,sub1,sub4,b₂,b₃]
      rw [d₂,d₃] at rule
      exact rule
    split
    · rw [holds_union,holds_neg,holds_neg,off,off,cur,sub1]
      grind only
    split
    · rw [holds_union,holds_neg,holds_neg,off,off,cur,sub4]
      grind only
    split
    · rename_i ok
      obtain ⟨d,b⟩ := w.half hr ok.2.2 ht.2
      rw [holds_union,holds_neg,holds_neg,off,off,cur,b]
      have := d.mpr ok.2.1
      grind only
    split
    · rename_i ok
      obtain ⟨d,b⟩ := w.third hr ok.2.2 ht.2
      rw [holds_union,holds_neg,holds_neg,off,off,cur,b]
      have := d.mpr ok.2.1
      grind only
    split
    · rename_i ok
      rw [holds_neg,off,cur]
      exact w.sample ht.1 ht.2 ok.2.1 ok.2.2.1 ok.2.2.2
    exact holds_top
  exact holds_top

theorem models (i : Nat) : Holds w.env (input i) := w.real_row _ _ _

end Witness
end IMark.Long.Mirror17
