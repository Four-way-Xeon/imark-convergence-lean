import IMark.Research.PulseFortyClause

/-!
# Soundness of the single-progression certificates

The environment reads the actual game at each affine coordinate.
A candidate clause is justified only by the absence of a later
loss on the same progression within the prescribed factor of six.
-/

namespace IMark.Long.Pulse.Forty.Check

open Tracks Rank.Transfer.Check
open AffineSample.Scheme (play)

structure Witness (d r : Nat) where
  k : Nat
  hit : Hit (d*k+(64*d+r))
  no : ¬ Later (d*k+(64*d+r))

namespace Witness

variable {d r : Nat} (w : Witness d r) {i t q : Nat}

private abbrev Z (x : Nat) := value 2 3 x = 0

def heap (i t : Nat) := slope i*w.k+base d r i t

def env (x : Nat) : Bool := decide (Z (w.heap ((x-1)/448) ((x-1)%448)))

private theorem read_cell (i : Nat) (ht : t < 448) :
    w.env (pt i t) = decide (Z (w.heap i t)) := by
  unfold env pt
  rw [show (1+448*i+t-1)/448 = i by omega,show (1+448*i+t-1)%448 = t by omega]

private theorem quotient (ok : exactRow d r i t q) (hq : 0 < q) :
    (q ∣ w.heap i t ↔ q ∣ base d r i t) ∧
    w.heap i t / q = w.heap (parent i q) (col d r i t q) := by
  unfold heap
  rw [ok.1,Nat.mul_assoc,ok.2.2]
  exact ⟨Nat.dvd_add_right (Nat.dvd_mul_right _ _),Nat.mul_add_div hq _ _⟩

private theorem zero_rule {x : Nat} (hx : 4 ≤ x) :
    Z x ↔ ¬ Z (x-3) ∧ ¬ Z (x-2) ∧
      (2 ∣ x → ¬ Z (x/2)) ∧ (3 ∣ x → ¬ Z (x/3)) := by
  have hz := real_zero_iff (u := 2) (v := 3) (by decide) (by decide) (by omega : 3 ≤ x)
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2)=x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3)=x by omega])⟩
  rintro ⟨a,b,c,e⟩
  exact hz.mpr ⟨a,b,fun g => (gate_cases g).elim (fun h => c h.1 h.2) (fun h => e h.1 h.2)⟩

private theorem missing (ok : candidate d r (slope i) (base d r i t)) :
    ¬ Z (w.heap i t) := by
  intro z
  obtain ⟨lower,lo,upper,hi,dv,db⟩ := ok
  have l := Nat.mul_le_mul_right w.k lower
  have b := Nat.mul_le_mul_right w.k upper
  rw [Nat.mul_assoc] at b
  apply w.no
  refine ⟨w.heap i t,by unfold heap; omega,by unfold heap; omega,z,?_⟩
  rw [heap, Nat.add_assoc]
  exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd dv _) db

private theorem expose {f : Env} {z a b x y : Nat}
    (ok : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      (2 ∣ t → f x ≠ true) ∧ (3 ∣ t → f y ≠ true)) :
    Holds f (play z a b x y t) := by
  unfold play
  by_cases h₂ : 2 ∣ t <;> by_cases h₃ : 3 ∣ t <;> simp [h₂,h₃] <;> grind

theorem real_row (i t j : Nat) : Holds w.env (row d r i t j) := by
  unfold row
  split
  · rename_i ht
    have rule := zero_rule (show 4 ≤ w.heap i t by unfold heap; omega)
    rw [show w.heap i t-2 = w.heap i (t-2) by unfold heap base at *; omega,
        show w.heap i t-3 = w.heap i (t-3) by unfold heap base at *; omega] at rule
    dsimp only
    split
    · rename_i ok
      apply expose
      rw [w.read_cell _ ht.2.1,w.read_cell _ (by omega),w.read_cell _ (by omega),
          w.read_cell _ ok.2.1.2.1,w.read_cell _ ok.2.2.2.1]
      simp only [ne_eq,decide_eq_true_eq]
      obtain ⟨a,b⟩ := w.quotient ok.2.1 (by decide)
      obtain ⟨c,e⟩ := w.quotient ok.2.2 (by decide)
      rwa [a,b,c,e] at rule
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap i t)
      · exact Or.inr (rule.mp z).2.1
      exact Or.inl z
    split
    · rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases z : Z (w.heap i t)
      · exact Or.inr (rule.mp z).1
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.quotient hd.2.2 (by decide)
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ hd.2.2.2.1,
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap i t)
      · exact Or.inr ((rule.mp z).2.2.1 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i hd
      obtain ⟨dvd,eq⟩ := w.quotient hd.2.2 (by decide)
      rw [holds_union,holds_neg,holds_neg,w.read_cell _ ht.2.1,w.read_cell _ hd.2.2.2.1,
        decide_eq_false_iff_not,decide_eq_false_iff_not,← eq]
      by_cases z : Z (w.heap i t)
      · exact Or.inr ((rule.mp z).2.2.2 (dvd.mpr hd.2.1))
      exact Or.inl z
    split
    · rename_i ok
      rw [holds_neg,w.read_cell _ ht.2.1,decide_eq_false_iff_not]
      exact w.missing ok.2
    split
    · rename_i ok
      rw [holds_pos,w.read_cell _ ht.2.1,decide_eq_true_eq,heap,ok.2.1,ok.2.2]
      exact w.hit.1
    exact holds_top
  exact holds_top

end Witness

theorem sound {d r : Nat}
    (proof : ∀ {f : Env}, (∀ i, Holds f (inputs d r i)) → False) : Reject d r := by
  intro k hit
  apply Classical.byContradiction
  intro no
  let w : Witness d r := ⟨k,hit,no⟩
  exact proof (f := w.env) (fun _ => w.real_row _ _ _)

end IMark.Long.Pulse.Forty.Check
