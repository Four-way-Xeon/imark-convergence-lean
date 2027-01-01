import IMark.Research.WaitSlopeFraction

/-!
# Recovering a rational endpoint from one grid cell

For T > B*B a closed grid cell of width 1/T contains at most one
rational value of denominator at most B. Given such a witness,
the continued fraction search recovers the exact value using at most
floor(log2(B*B))+2 steps, including the final integer step.
-/

namespace IMark.Driven.Joint.Slope

variable {k T B p q r s : Nat}

/-- Input cell [k/T,(k+1)/T] and a denominator ceiling B. -/
def recover (k T B : Nat) : Rate :=
  Fraction.scan ((B*B).log2+2) k T (k+1) T

theorem recover_good (ht : 0 < T) (pos : 0 < q) (small : q ≤ B)
    (left : k*q ≤ p*T) (right : p*T ≤ (k+1)*q) :
    Fraction.Good k T (k+1) T p q (recover k T B) := by
  have rem := Nat.le_trans (Nat.le_of_lt (Nat.mod_lt p pos)) small
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul small rem) Nat.lt_log2_self
  exact Fraction.scan_good ((B*B).log2+1) ht ht pos left right bound

private theorem near (fine : q*s < T) (lo : k*q ≤ p*T) (hi : r*T ≤ (k+1)*s) :
    r*q ≤ p*s := by
  have first := Nat.mul_le_mul_right s lo
  have last := Nat.mul_le_mul_right q hi
  rw [Nat.mul_right_comm p T] at first
  rw [Nat.mul_right_comm r T,Nat.mul_right_comm (k+1),Nat.succ_mul,Nat.add_mul] at last
  apply Nat.le_of_not_gt
  intro bad
  have step := Nat.mul_le_mul_right T (show p*s+1 ≤ r*q from bad)
  rw [Nat.succ_mul] at step
  omega

theorem cell_unique (fine : q*s < T) (lo : k*q ≤ p*T) (hi : p*T ≤ (k+1)*q)
    (otherLo : k*s ≤ r*T) (otherHi : r*T ≤ (k+1)*s) : r*q = p*s := by
  apply Nat.le_antisymm (near fine lo otherHi)
  exact near (by rwa [Nat.mul_comm] : s*q < T) otherLo hi

theorem recover_correct (fine : B*B < T) (pos : 0 < q) (small : q ≤ B)
    (left : k*q ≤ p*T) (right : p*T ≤ (k+1)*q) :
    0 < (recover k T B).2 ∧ (recover k T B).2 ≤ q ∧ (recover k T B).1 ≤ p ∧
      (recover k T B).1*q = p*(recover k T B).2 := by
  have h := recover_good (by omega) pos small left right
  have gap := Nat.lt_of_le_of_lt (Nat.mul_le_mul small (Nat.le_trans h.den small)) fine
  exact ⟨h.pos,h.den,h.num,cell_unique gap left right h.left h.right⟩

/-- Minimality alone gives a reduced answer even before uniqueness
of the grid cell has been established. -/
theorem recover_coprime (ht : 0 < T) (pos : 0 < q) (small : q ≤ B)
    (left : k*q ≤ p*T) (right : p*T ≤ (k+1)*q) :
    Nat.Coprime (recover k T B).1 (recover k T B).2 := by
  have h := recover_good ht pos small left right
  let g := Nat.gcd (recover k T B).1 (recover k T B).2
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ h.pos
  obtain ⟨u,hu⟩ := Nat.gcd_dvd_left (recover k T B).1 (recover k T B).2
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right (recover k T B).1 (recover k T B).2
  change (recover k T B).1=g*u at hu
  change (recover k T B).2=g*v at hv
  have pv : 0 < v := Nat.pos_of_mul_pos_left (by rw [← hv]; exact h.pos : 0 < g*v)
  have sv : v ≤ B := by
    apply Nat.le_trans (Nat.le_mul_of_pos_left v hg)
    rw [← hv]
    exact Nat.le_trans h.den small
  have lo : k*v ≤ u*T := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [Nat.mul_left_comm g k,← Nat.mul_assoc g u,← hv,← hu]
    exact h.left
  have hi : u*T ≤ (k+1)*v := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [← Nat.mul_assoc g u,Nat.mul_left_comm g (k+1),← hu,← hv]
    exact h.right
  have minimal := (recover_good ht pv sv lo hi).den
  have bound : g*v ≤ 1*v := by rw [← hv,Nat.one_mul]; exact minimal
  exact Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.le_antisymm (Nat.le_of_mul_le_mul_right bound pv) hg)

end IMark.Driven.Joint.Slope
