import IMark.Research.Edge23Square
import IMark.Research.Neighbours23Left

/-!
# Alternative to strict alternation

A sufficiently large relative drop either gives strict alternation
on a prescribed run of thirds or produces a left-neighbour triangle
of prescribed depth. Conversely, deep triangles force arbitrarily
large relative drops and arbitrarily large projection weights.
-/

namespace IMark.Long.Edge23

open OffsetGrid
open Neighbours23 (Patch Deep)

variable {n k r s j m : Nat}

def Alternating (n r k : Nat) : Prop :=
  Band n r k ∧ ∀ j, j+1 ≤ k → (Label n r j ↔ ¬Label n r (j+1))

private theorem project_weight (h : 224*6^s*3^k*2^r < W (2^r*m)+2)
    (le : j ≤ k) (exact' : 3^j*(m/3^j)=m) : 224*6^s ≤ W (m/3^j)+2 := by
  have up := smooth_le (m/3^j) r j
  rw [exact'] at up
  have low := Nat.lt_of_lt_of_le h up
  rw [Nat.mul_comm _ (2^r)] at low
  have less := Nat.lt_of_mul_lt_mul_left low
  rw [Nat.mul_comm _ (3^k)] at less
  have ge := Nat.mul_le_mul_right (224*6^s) (Nat.pow_le_pow_right (by decide : 0 < 3) le)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans ge (Nat.le_of_lt less)) (Nat.pow_pos (by decide))

theorem First.alternative (f : First m r) (high : 224*6^s*3^k*2^r < W (2^r*m)+2) :
    Alternating (2^r*m) r k ∨ ∃ y, Patch false y s := by
  have le : 148 ≤ 224*6^s := Nat.le_trans (by decide) (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by decide)))
  have h := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2^r) (Nat.mul_le_mul_right (3^k) le)) high
  have word := f.band h
  by_cases e : ∃ y, Patch false y s
  · exact .inr e
  refine .inl ⟨word,fun j hj => ⟨word.separate j hj,?_⟩⟩
  intro next
  apply Classical.byContradiction
  intro first
  obtain ⟨eq,g,_⟩ := f.rows h (show j ≤ k by omega)
  rw [label_iff f h (by omega : j ≤ k)] at first
  rw [label_iff f h hj,Nat.pow_succ,← Nat.div_div_eq_div_mul] at next
  have miss : Miss (m/3^j) := ⟨g.pair,first,next⟩
  exact e ⟨_,miss.patch (project_weight high (by omega) eq)⟩

theorem alternative (high : 224*6^s*3^k*Q n < W n+2) :
    (∃ r, Alternating n r k) ∨ ∃ y, Patch false y s := by
  have le : 74 ≤ 224*6^s*3^k :=
    Nat.le_trans (by decide : 74 ≤ 224) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  have h : Steep n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (Q n) le) high
  obtain ⟨a,b,x,e⟩ := h.entry
  obtain ⟨r,m,eq,f,small⟩ := minimum e.atPoint (e.at_top h).1
  have bound : 2^r ≤ Q n := by
    unfold Q
    rw [e.dyadic h]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have enough := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (224*6^s*3^k) bound) high
  rw [eq] at enough ⊢
  exact (f.alternative enough).imp_left fun q => ⟨r,q⟩

theorem weight_before_patch (h : Patch false n (k+17)) : 2^k ≤ W (n/15552) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero]
    exact weight_pos.mpr h.preceding.2.2
  | succ k ih =>
    have a := ih h.half
    have b := ih h.third
    obtain ⟨dv,sz,win⟩ := h.preceding
    unfold W at *
    rw [weight_eq win,show half (n/15552-5) = n/2/15552-5 by unfold half;omega,
      show third (n/15552-5) = n/3/15552-5 by unfold third;omega,Nat.pow_succ]
    omega

theorem patch_drop (h : Patch false n (k+17)) :
    2^k ≤ W (n/15552) ∧ Q (n/15552) ≤ 2 := by
  have p : Patch false (n/15552) 3 := by
    have step := h.below (by omega : 6+5+3 ≤ k+17)
    rwa [Nat.div_div_eq_div_mul,show 2^6*3^5 = 15552 by decide] at step
  refine ⟨weight_before_patch h,?_⟩
  have both := p.nor
  have dv := p.aligned.1
  unfold Q
  by_cases z : Z (n/15552)
  · have : ¬0 < weight 2 3 (n/15552) := fun hz => weight_pos.mp hz z
    omega
  rw [weight_eq z,half_exact (by omega),third_exact (by omega)]
  have low : Z (n/15552/2) ∨ Z (n/15552/3) :=
    Classical.byContradiction fun no => z (both.mpr
      ⟨fun e => no (.inl e),fun e => no (.inr e)⟩)
  rcases low with z|z
  · have : ¬0 < weight 2 3 (n/15552/2) := fun hz => weight_pos.mp hz z
    omega
  have : ¬0 < weight 2 3 (n/15552/3) := fun hz => weight_pos.mp hz z
  omega

theorem deep_drops (h : Deep false) (R : Nat) : ∃ n, R*Q n < W n+2 := by
  obtain ⟨x,hx⟩ := h (2*R+17)
  obtain ⟨up,low⟩ := patch_drop hx
  have := Nat.mul_le_mul_left R low
  have := Nat.lt_two_pow_self (n := 2*R)
  exact ⟨x/15552,by omega⟩

theorem deep_unbounded (h : Deep false) : Unbounded 2 3 := by
  intro R
  obtain ⟨x,hx⟩ := h (R+17)
  exact ⟨_,Nat.lt_of_lt_of_le Nat.lt_two_pow_self (weight_before_patch hx)⟩

/-- Under the second alternative, the same threshold constant
works for every length of the ternary interval. -/
theorem dichotomy :
    (Deep false ∧ Unbounded 2 3 ∧ ∀ R, ∃ n, R*Q n < W n+2) ∨
    (¬Deep false ∧ ∃ s, ∀ n k, 224*6^s*3^k*Q n < W n+2 → ∃ r, Alternating n r k) := by
  by_cases h : Deep false
  · exact .inl ⟨h,deep_unbounded h,deep_drops h⟩
  obtain ⟨s,g⟩ := Classical.not_forall.mp h
  exact .inr ⟨h,s,fun _ _ high => (alternative high).resolve_right g⟩

end IMark.Long.Edge23
