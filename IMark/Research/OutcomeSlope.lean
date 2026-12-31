import IMark.Research.OutcomeTransport

/-!
# Logarithmic or superlogarithmic loss in every prefix

For a length n prefix the loss is 2*n + 7 minus five times the number
of true zeros. The ternary exponent j is characterized by 3^j ≤ n <
3^(j+1). The alternatives are independent of any upper bound on
the convergence times.
-/

namespace IMark.Long.OutcomeLoss

open Rank IMark.GrowthDisk PhaseDensity

variable {u v p : Nat}

def Superlog (u v : Nat) : Prop :=
  ∀ C : Nat, ∃ J, ∀ j, J ≤ j → ∀ n, 3^j ≤ n → C*(j+1) < loss u v n

theorem superlog (g : Star u v) (hp : Pointwise u v) : Superlog u v := by
  intro C
  apply Classical.byContradiction
  intro bad
  apply no_cheap g hp
  refine ⟨C+7,?_⟩
  intro R
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨R,?_⟩
  intro j hj n hn
  apply Nat.lt_of_not_ge
  intro e
  apply no
  refine ⟨j,hj,?_⟩
  have q := compare g hn
  have en := loss_eq g (3^j)
  have up := deficit_upper (u := u) (v := v) g 0 (3^j)
  rw [Nat.add_mul]
  omega

theorem Linear.excludes (h : Linear u v p) : ¬ Superlog u v := by
  obtain ⟨C,h⟩ := h
  intro big
  obtain ⟨J,f⟩ := big (p+C+1)
  have high := f J (Nat.le_refl _) (3^J) (Nat.le_refl _)
  have lo := (h J (3^J) (Nat.le_refl _) (by
    have := Nat.pow_pos (n := J) (by decide : 0 < 3)
    rw [Nat.pow_succ]
    omega)).1
  rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul] at high
  omega

theorem unique {q : Nat} (ha : Linear u v p) (hb : Linear u v q) : p = q := by
  obtain ⟨A,f⟩ := ha
  obtain ⟨B,g⟩ := hb
  let j := A+B+1
  have hi : 3^j < 3^(j+1) := by
    have := Nat.pow_pos (n := j) (by decide : 0 < 3)
    rw [Nat.pow_succ 3 j]; omega
  obtain ⟨f₁,f₂⟩ := f j _ (Nat.le_refl _) hi
  obtain ⟨g₁,g₂⟩ := g j _ (Nat.le_refl _) hi
  rcases Nat.lt_trichotomy p q with lt|eq|gt
  · have := Nat.mul_le_mul_right j lt
    rw [Nat.succ_mul] at this
    unfold j at *
    omega
  · exact eq
  · have := Nat.mul_le_mul_right j gt
    rw [Nat.succ_mul] at this
    unfold j at *
    omega

end IMark.Long.OutcomeLoss

namespace IMark.Long.Stars

open Rank OutcomeLoss Density PebbleScale

variable {u v : Nat}

/-- Full pointwise convergence is equivalent to a test on plain
prefix counts. The test involves no guessed values. -/
theorem pointwise_iff_superlog (g : Star u v) :
    Pointwise u v ↔ ∀ C : Nat, ∃ J, ∀ j, J ≤ j → ∀ n, 3^j ≤ n →
      5*count u v 0 n + C*(j+1) < 2*n+7 := by
  constructor
  · intro p C
    obtain ⟨J,f⟩ := superlog g p C
    refine ⟨J,?_⟩
    intro j hj n hn
    have := f j hj n hn
    have := loss_eq g n
    omega
  · intro test
    apply Classical.byContradiction
    intro fail
    obtain ⟨p,_,h⟩ := linear_of_failure g fail
    apply h.excludes
    intro C
    obtain ⟨J,f⟩ := test C
    refine ⟨J,?_⟩
    intro j hj n hn
    have := f j hj n hn
    have := loss_eq g n
    omega

theorem failure_iff_slope (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ p, Allowed u p ∧ Linear u v p :=
  ⟨linear_of_failure g,fun ⟨_,_,h⟩ hp => h.excludes (superlog g hp)⟩

/-- A discrete finite slope or divergence to infinity, with neither
alternative selected by this theorem. -/
theorem slope_dichotomy (g : Star u v) :
    (∃ p, Allowed u p ∧ Linear u v p) ∨ Superlog u v := by
  by_cases hp : Pointwise u v
  · exact .inr (superlog g hp)
  · exact .inl (linear_of_failure g hp)

/-- A fixed family of eight dyadic projections sees every small
ternary subinterval, simultaneously in every high shell. -/
theorem pointwise_iff_shells (g : Star u v) :
    Pointwise u v ↔ ShellDenseAt (extra u v) 5 7 3457 :=
  (dense_iff_pointwise g).symm

end IMark.Long.Stars
