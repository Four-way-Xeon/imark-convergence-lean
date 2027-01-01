import IMark.Research.FifthStairRates14Gap

/-!
# Closest signed errors on any prescribed tail

The smallest positive error is always 2*d-4. For negative errors
the nearest distance to zero changes twice when d=6. This distinction
concerns the nearest approaches to the critical ray, separately from
the largest error (the upper affine constant).
-/

namespace IMark.Driven.Fifth.Stair.First

variable {d a A : Nat} {F : Nat → Nat}

def distanceBelow (d A : Nat) :=
  if d=6 ∧ A≤74 then 22
  else if d=6 ∧ A≤443 then 40
  else below d

def BelowAt (d A a : Nat) : Prop :=
  if d=6 ∧ A≤74 then a=74
  else if d=6 ∧ A≤443 then a=443
  else ∃ z, Center d z ∧ a=z+1

theorem distanceBelow_pos (hd : 6 ≤ d) (A : Nat) : 0 < distanceBelow d A := by
  unfold distanceBelow
  have := below_pos hd
  split
  · decide
  split
  · decide
  assumption

private theorem six_profile (form : Formula14 6 F) (lo : A ≤ a) (neg : 26*F a ≤ 40*a) :
    (A ≤ 74 → 26*F a+22 ≤ 40*a ∧ (26*F a+22 = 40*a ↔ a=74)) ∧
    (74 < A → A ≤ 443 → 26*F a+40 ≤ 40*a ∧ (26*F a+40 = 40*a ↔ a=443)) := by
  have h : 26*F a+58 ≤ 40*a ∨ a=74 ∨ a=443 := by
    by_cases far : 26*F a+58 ≤ 40*a
    · exact .inl far
    have in_gap : 26*F a < 40*a+8 ∧ 40*a < 26*F a+58 := by omega
    exact .inr (((gap_iff (by decide) (by decide) form a).mp in_gap).2)
  have h0 (e : a=74) : 26*F a+22=40*a := by rw [e];exact (six_exceptions form).1
  have h1 (e : a=443) : 26*F a+40=40*a := by rw [e];exact (six_exceptions form).2
  by_cases first : a=74
  · have := h0 first
    omega
  by_cases second : a=443
  · have := h1 second
    omega
  omega

theorem negative_gap (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F)
    (lo : A ≤ a) (neg : q d*F a ≤ p d*a) :
    q d*F a+distanceBelow d A ≤ p d*a ∧
      (q d*F a+distanceBelow d A=p d*a ↔ BelowAt d A a) := by
  unfold distanceBelow BelowAt
  by_cases early : d=6 ∧ A≤74
  · rw [ite_eq_left early,ite_eq_left early]
    obtain ⟨rfl,ha⟩ := early
    exact (six_profile form lo neg).1 ha
  rw [ite_eq_right early,ite_eq_right early]
  by_cases mid : d=6 ∧ A≤443
  · rw [ite_eq_left mid,ite_eq_left mid]
    obtain ⟨rfl,ha⟩ := mid
    exact (six_profile form lo neg).2 (by omega) ha
  rw [ite_eq_right mid,ite_eq_right mid]
  refine ⟨?_,gap_below_iff hd mod form a⟩
  by_cases far : q d*F a+below d ≤ p d*a
  · exact far
  have pos := above_pos hd
  obtain ⟨_,_⟩ := (gap_iff hd mod form a).mp ⟨by omega,by omega⟩
  omega

theorem negative_hit (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F) (A : Nat) :
    ∃ a, A ≤ a ∧ q d*F a+distanceBelow d A=p d*a := by
  unfold distanceBelow
  split
  · next early =>
      obtain ⟨rfl,ha⟩ := early
      exact ⟨74,ha,(six_exceptions form).1⟩
  split
  · next middle =>
      obtain ⟨rfl,ha⟩ := middle
      exact ⟨443,ha,(six_exceptions form).2⟩
  obtain ⟨a,ha,_,eq⟩ := gap_pair hd mod form A
  exact ⟨a+1,by omega,eq⟩

theorem nearest_below_iff (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F)
    (A B : Nat) :
    (∀ a, A ≤ a → q d*F a ≤ p d*a → q d*F a+B ≤ p d*a) ↔ B ≤ distanceBelow d A := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := negative_hit hd mod form A
    have := h a ha (by omega)
    omega
  intro bound a ha neg
  have := (negative_gap hd mod form ha neg).1
  omega

theorem nearest_above_iff (hd : 6 ≤ d) (mod : d%5=1) (form : Formula14 d F)
    (A B : Nat) :
    (∀ a, A ≤ a → p d*a ≤ q d*F a → p d*a+B ≤ q d*F a) ↔ B ≤ above d := by
  constructor
  · intro h
    obtain ⟨a,ha,e,_⟩ := gap_pair hd mod form A
    have := h a ha (by omega)
    omega
  intro bound a _ nonneg
  have := positive_gap hd mod form nonneg
  omega

end IMark.Driven.Fifth.Stair.First
