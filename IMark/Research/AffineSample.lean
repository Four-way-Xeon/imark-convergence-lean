import IMark.Research.AffineSampleClause
import IMark.Research.Tracks

/-!
# Soundness of the affine sample test

A certificate rules out a losing centre accompanied by a finite family
of losing samples. Its interpretation below applies to either pair
of subtractions. The parameter n need not be bounded.
-/

namespace IMark.Long.AffineSample.Scheme

open Tracks Rank.Transfer.Check

abbrev Z (s : Scheme) (x : Nat) := value s.u (5-s.u) x = 0

def Found (s : Scheme) (n : Nat) : Prop :=
  ∃ a, a ∈ s.scales ∧ ∃ j, j ≤ a+1 ∧ ¬ s.Z (30*(a*n+j-1)+s.residue)

structure Witness (s : Scheme) where
  good : s.Good
  n : Nat
  large : 8 ≤ n
  root : ∃ k, k < s.group ∧ s.Z (5*s.group*n+5*k)
  miss : ¬ s.Found n

namespace Witness

variable {s : Scheme} (w : Witness s) {r t : Nat}

private theorem zero_rule (hs : s.Good) {x : Nat} (h : 4 ≤ x) :
    s.Z x ↔ ¬ s.Z (x-(5-s.u)) ∧ ¬ s.Z (x-s.u) ∧
      (2 ∣ x → ¬ s.Z (x/2)) ∧ (3 ∣ x → ¬ s.Z (x/3)) := by
  have := hs.1
  have hz := real_zero_iff (u := s.u) (v := 5-s.u) (by omega) (by omega)
    (by omega : 5-s.u ≤ x)
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b,c,d⟩
    apply hz.mpr
    exact ⟨a,b,fun g => (gate_cases g).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

def center (r : Nat) := s.coeff r * w.n
def heap (r t : Nat) := w.center r+t-36
def env (u : Nat) : Bool := decide (s.Z (w.heap ((u-1)/2048) ((u-1)%2048)))

theorem read_cell (r : Nat) (ht : t < 2048) :
    w.env (p r t) = decide (s.Z (w.heap r t)) := by
  unfold env p
  rw [show (1+2048*r+t-1)/2048 = r by omega, show (1+2048*r+t-1)%2048 = t by omega]

private theorem height (r : Nat) : 40 ≤ w.center r := by
  have h : 5 ≤ s.coeff r := by
    unfold coeff
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact Nat.mul_le_mul h w.large

private theorem first (m : Nat) (h : ∃ k, k < m ∧ k < s.group ∧ s.Z (5*s.group*w.n+5*k)) :
    Holds w.env (s.start m) := by
  obtain ⟨k,hm,hk,hz⟩ := h
  induction m with
  | zero => omega
  | succ m ih =>
    rw [start,holds_union]
    by_cases e : k = m
    · subst m
      left
      have := w.good.2.2.2
      rw [holds_pos,w.read_cell _ (by omega),decide_eq_true_eq,heap,center]
      rwa [w.good.2.2.1, show 5*s.group*w.n + (36+5*k)-36 = 5*s.group*w.n+5*k by omega]
    exact Or.inr (ih (by omega))

private theorem half (eq : s.coeff r = 2*s.coeff (r-s.stride)) (t : Nat) :
    (2 ∣ w.heap r t ↔ 2 ∣ t) ∧
    w.heap r t / 2 = w.heap (r-s.stride) ((t+36)/2) := by
  have := w.height (r-s.stride)
  have e : w.center r = 2*w.center (r-s.stride) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem third (eq : s.coeff r = 3*s.coeff (r-1)) (t : Nat) :
    (3 ∣ w.heap r t ↔ 3 ∣ t) ∧ w.heap r t / 3 = w.heap (r-1) ((t+72)/3) := by
  have := w.height (r-1)
  have e : w.center r = 3*w.center (r-1) := by rw [center,eq,Nat.mul_assoc]; rfl
  unfold heap
  omega

private theorem sample (ht : 6 ≤ t)
    (ha : s.coeff r / 30 ∈ s.scales) (hd : s.coeff r % 30 = 0)
    (hi : t ≤ s.coeff r+66) (hm : (t+24)%30 = s.residue) : s.Z (w.heap r t) := by
  let a := s.coeff r / 30
  let j := (t+24)/30-1
  have ec : w.center r = 30*(a*w.n) := by
    unfold center
    rw [← Nat.mul_assoc,show 30*a = s.coeff r by unfold a; omega]
  have := w.height r
  have := w.good.2.1
  have le : j ≤ a+1 := by unfold a j; omega
  have eq : w.heap r t = 30*(a*w.n+j-1)+s.residue := by unfold heap j; omega
  exact Classical.byContradiction fun bad =>
    w.miss ⟨a, ha, j, le, by rwa [← eq]⟩

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (r t j : Nat) : Holds w.env (s.row r t j) := by
  unfold row
  split
  · obtain ⟨k,lt,h⟩ := w.root
    exact w.first s.group ⟨k,lt,lt,h⟩
  split
  · rename_i ht
    have := w.height r
    have := w.good.1
    have rule := zero_rule w.good (show 4 ≤ w.heap r t by unfold heap; omega)
    rw [show w.heap r t-s.u = w.heap r (t-s.u) by unfold heap; omega,
        show w.heap r t-(5-s.u) = w.heap r (t-(5-s.u)) by unfold heap; omega] at rule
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
      by_cases z : s.Z (w.heap r t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : s.Z (w.heap r t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.half hd.2.2 t
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : s.Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.third hd.2.2 t
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : s.Z (w.heap r t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hs
      rw [holds_pos,w.read_cell _ ht.2,decide_eq_true_eq]
      exact w.sample ht.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
    exact holds_top
  exact holds_top

theorem models (i : Nat) : Holds w.env (s.inputs i) := w.real_row _ _ _

end Witness

def Excluded (s : Scheme) : Prop := ∀ {f : Env}, (∀ i, Holds f (s.inputs i)) → False

variable {s : Scheme} {n m : Nat}

theorem at_group (hs : s.Good) (check : s.Excluded) (large : 8 ≤ n)
    (root : ∃ k, k < s.group ∧ s.Z (5*s.group*n+5*k)) : s.Found n := by
  apply Classical.byContradiction
  intro miss
  let w : Witness s := ⟨hs,n,large,root,miss⟩
  exact check (f := w.env) w.models

theorem at_center (hs : s.Good) (check : s.Excluded) (large : 8*s.group ≤ m)
    (hit : s.Z (5*m)) : s.Found (m/s.group) := by
  have pos : 0 < s.group := by
    have he := hs.2.2.1
    have h : 0 < s.coeff s.target := Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    omega
  refine at_group hs check ((Nat.le_div_iff_mul_le pos).mpr large)
    ⟨m%s.group, Nat.mod_lt _ pos, ?_⟩
  rwa [Nat.mul_assoc 5,← Nat.mul_add,Nat.div_add_mod]

end IMark.Long.AffineSample.Scheme
