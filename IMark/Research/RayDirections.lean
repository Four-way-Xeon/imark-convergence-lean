import IMark.Research.CascadeSeparate

/-!
# Distinct directions detected in a short interval

A transported zero may be rounded and shifted, and the representative
of a ray can be rescaled by any power of three. The two dyadic factors
pay separately for transport and a possible successor at ratio four.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Cascade

variable {a b x y i j k l A B z : Nat}

def margin : Nat := 4500000000000

def Rep (x z : Nat) : Prop :=
  ∃ l w j k : Nat, l ≤ 2 ∧ w ≤ 8 ∧
    Near ((2^l*3^j)*x) ((2^w*3^k)*z) ((2^l*3^j)*margin)

def Split (A B : Nat) : Prop := A = B ∨ 21*A ≤ 20*B ∨ 21*B ≤ 20*A

private theorem flip (h : Split A B) : Split B A := by
  unfold Split at *
  omega

private theorem scale (h : Split A B) (c : Nat) : Split (A*c) (B*c) := by
  unfold Split at *
  rcases h with e | e | e
  · exact Or.inl (congrArg (· * c) e)
  · exact Or.inr (Or.inl (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right c e))
  · exact Or.inr (Or.inr (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right c e))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem small :
    ∀ i k : Fin 11, ∀ t : Fin 7, Split (2^i.val*3^t.val) (2^k.val) := by
  unfold Split
  decide +kernel

private theorem one (hi : i ≤ 10) (hk : k ≤ 10) (t : Nat) :
    Split (2^i*3^t) (2^k) := by
  by_cases ht : t < 7
  · exact small ⟨i,by omega⟩ ⟨k,by omega⟩ ⟨t,ht⟩
  have lower := Nat.pow_le_pow_right (by decide : 0 < 3) (show 7 ≤ t by omega)
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h := Nat.le_mul_of_pos_left (3^t) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  exact Or.inr (Or.inr (by omega))

private theorem ordered (hi : i ≤ 10) (hk : k ≤ 10) (le : l ≤ j) :
    Split (2^i*3^j) (2^k*3^l) := by
  have h := scale (one hi hk (j-l)) (3^l)
  rwa [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le] at h

theorem gap (hi : i ≤ 10) (hk : k ≤ 10) (j l : Nat) :
    Split (2^i*3^j) (2^k*3^l) := by
  rcases Nat.le_total l j with h|h
  · exact ordered hi hk h
  · exact flip (ordered hk hi h)

/-- Both samples are in [a,1.04 a]. After an error of at most
4.5 trillion on either side their ratio is still below 1.05. -/
private theorem impossible (ha : 50000000000000000 ≤ a) (hx : a ≤ x)
    (hy : 100*y ≤ 104*a) (hb : 0 < B) (big : 21*B ≤ 20*A)
    (near : Near (A*x) (B*y) (A*margin+B*margin)) : False := by
  have rel : 20*(y+margin) < 21*(x-margin) := by unfold margin; omega
  have h₁ := Nat.mul_lt_mul_of_pos_left rel hb
  rw [Nat.mul_left_comm B 20, Nat.mul_left_comm B 21] at h₁
  have h₂ := Nat.mul_le_mul_right (x-margin) big
  rw [Nat.mul_assoc, Nat.mul_assoc] at h₂
  have h₃ : B*(y+margin) < A*(x-margin) := by omega
  rw [Nat.mul_add, Nat.mul_sub] at h₃
  have := near.1
  omega

private theorem agree (ha : 50000000000000000 ≤ a)
    (hx : a ≤ x) (ux : 100*x ≤ 104*a)
    (hy : a ≤ y) (uy : 100*y ≤ 104*a)
    (pa : 0 < A) (pb : 0 < B) (g : Split A B)
    (near : Near (A*x) (B*y) (A*margin+B*margin)) : Near x y (margin+margin) := by
  rcases g with eq|h|h
  · subst B
    rw [← Nat.mul_add] at near
    exact near.cancel pa
  · rw [Nat.add_comm] at near
    exact False.elim (impossible ha hy ux pa h near.symm)
  · exact False.elim (impossible ha hx uy pb h near)

private theorem cross {c d r s : Nat}
    (h : Near (c*x) (d*z) (c*margin))
    (h' : Near (r*y) (s*z) (r*margin)) :
    Near ((s*c)*x) ((d*r)*y) ((s*c)*margin+(d*r)*margin) := by
  have a := h.mul s
  have b := h'.mul d
  rw [Nat.mul_left_comm s d] at a
  simpa only [Nat.mul_assoc] using a.trans b.symm

theorem distinct (ha : 50000000000000000 ≤ a)
    (hx : a ≤ x) (ux : 100*x ≤ 104*a)
    (hy : a ≤ y) (uy : 100*y ≤ 104*a)
    (sp : x + 10000000000000 ≤ y) (px : Rep x z) (py : Rep y z) : False := by
  obtain ⟨i,w,j,k,hi,hw,ex⟩ := px
  obtain ⟨i',w',j',k',hi',hw',ey⟩ := py
  have eq (l m n t : Nat) : 2^l*3^m*(2^n*3^t) = 2^(l+n)*3^(m+t) := by
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  have c := cross ex ey
  rw [eq w' k' i j,eq w k i' j'] at c
  have h := agree ha hx ux hy uy
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (gap (by omega) (by omega) _ _) c
  have := h.2
  unfold margin at this
  omega

end IMark.Long.OutcomeLoss.Direction
