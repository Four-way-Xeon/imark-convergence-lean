import IMark.Research.GrowthAutomatic
import IMark.Research.GrowthMass
import IMark.Research.OutcomeTransport

/-!
# Base classification of exceptional zeros in the two starred games

In every integer base b > 1 that is not a power of three, the
normalized positions of the extra zeros have interior. For powers
of three this is equivalent to pointwise convergence.

If any automatic word recognizes the losing heaps, then losing
multiples of five are either finite in number or have positive lower
density among the multiples of five. The finite case can occur only
in a power-of-three base. No conclusion here assumes a bound on the
settling time common to all starts.
-/

namespace IMark.Long.Stars

open Rank OutcomeLoss RayAutomatic Complexity
open IMark.GrowthScale
open IMark.Ternary (LowerDensity)

variable {u v b : Nat} {f : Nat → Nat}

private theorem extra_unbounded (g : Star u v) (N : Nat) :
    ∃ x, N ≤ x ∧ extra u v x := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨x,lo,_,hz,hr⟩ := Later14.interval (N := N+73) (by omega)
    exact ⟨x,by omega,⟨by unfold Matching.Ideal; omega,hz⟩⟩
  · obtain ⟨x,lo,_,hz,hr⟩ := Later23.interval (N := N+65) (by omega)
    exact ⟨x,by omega,⟨by unfold Matching.Ideal; omega,hz⟩⟩

/-- The transport estimate holds for every sufficiently late extra zero. -/
theorem extra_climb (g : Star u v) : Climb (extra u v) 7 :=
  ⟨start,error,3457,transport g⟩

/-- This conclusion has no automaticity or convergence hypothesis. -/
theorem extra_interior_of_independent (g : Star u v) (hb : 1 < b)
    (free : ¬ ∃ k : Nat, b = 3^k) : Interior b (extra u v) :=
  interior_iff.mpr (not_nd_of_climb (extra_climb g) (extra_unbounded g) hb free)

private theorem extra_eq (g : Star u v) : extra u v = IMark.Dyadic.Extra u := by
  funext n
  apply propext
  have hv : v = 5-u := by unfold Star at g; omega
  subst v
  simp only [extra,Matching.Ideal,IMark.Dyadic.Extra,not_or]
  grind

/-- Automaticity can be supplied for a word with any output alphabet,
provided the zero positions are exactly the losing heaps. -/
private theorem dense_of_extra (g : Star u v) (hb : 1 < b) (aut : Automatic b f)
    (same : ∀ n, value u v n = 0 ↔ f n = 0) (full : Interior b (extra u v)) :
    LowerDensity (fun n => value u v (5*n) = 0) := by
  rw [extra_eq g] at full
  have hv : v = 5-u := by unfold Star at g; omega
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  subst v
  apply GrowthMass.centers_density hu
  exact GrowthScale.density_of_automatic hb (interior_iff.mp full) aut
    (fun r => r ≠ u ∧ r ≠ 5-u) (fun n => by unfold IMark.Dyadic.Extra; rw [same])

/-- Complete classification of the bases with interior for extra zeros.
The first alternative covers every base independent of three. -/
theorem extra_interior_iff (g : Star u v) (hb : 1 < b) :
    Interior b (extra u v) ↔ (¬ ∃ k : Nat, b = 3^k) ∨ Pointwise u v := by
  constructor
  · intro full
    by_cases power : ∃ k : Nat, b = 3^k
    · right
      apply Classical.byContradiction
      intro fail
      have aut := (star_automatic g fail hb).mpr power
      exact ((failure_iff_automatic_sparse g).mp fail).2
        (dense_of_extra g hb aut (fun n => (labels_zero _ _ n).symm) full)
    · exact .inl power
  · rintro (free|p)
    · exact extra_interior_of_independent g hb free
    by_cases power : ∃ k : Nat, b = 3^k
    · obtain ⟨k,rfl⟩ := power
      have hk : 0 < k := by
        by_cases e : k = 0
        · simp [e] at hb
        omega
      have centers : Interior 3 (fun n => value u v (5*n) = 0) :=
        (pointwise_iff_interior g).mp p
      exact (centers.dilate (by decide) (by decide : 0 < 5)
        (of_center g)).power (by decide) hk
    · exact extra_interior_of_independent g hb power

/-- Automaticity in a base independent of three forces the dense
alternative directly, without assuming pointwise convergence. -/
theorem density_of_independent (g : Star u v) (hb : 1 < b)
    (free : ¬ ∃ k : Nat, b = 3^k) (aut : Automatic b f)
    (same : ∀ n, value u v n = 0 ↔ f n = 0) :
    LowerDensity (fun n => value u v (5*n) = 0) :=
  dense_of_extra g hb aut same (extra_interior_of_independent g hb free)

/-- In any base recognizing the losing set, pointwise convergence is
equivalent to positive lower density on the multiples of five. -/
theorem automatic_iff_density (g : Star u v) (hb : 1 < b) (aut : Automatic b f)
    (same : ∀ n, value u v n = 0 ↔ f n = 0) :
    Pointwise u v ↔ LowerDensity (fun n => value u v (5*n) = 0) := by
  constructor
  · intro p
    exact dense_of_extra g hb aut same ((extra_interior_iff g hb).mpr (.inr p))
  · intro h
    apply Classical.byContradiction
    intro fail
    exact ((failure_iff_automatic_sparse g).mp fail).2 h

/-- No infinite centre set of lower density zero is possible in any
automatic base. The first alternative identifies the only bases in
which finiteness could occur. -/
theorem automatic_alternatives (g : Star u v) (hb : 1 < b) (aut : Automatic b f)
    (same : ∀ n, value u v n = 0 ↔ f n = 0) :
    ((∃ k : Nat, b = 3^k) ∧ ∃ N, ∀ n, N ≤ n → value u v (5*n) ≠ 0) ∨
      LowerDensity (fun n => value u v (5*n) = 0) := by
  by_cases p : Pointwise u v
  · exact .inr ((automatic_iff_density g hb aut same).mp p)
  have no := ((failure_iff_automatic_sparse g).mp p).2
  refine .inl ⟨Classical.byContradiction fun free =>
    no (density_of_independent g hb free aut same),?_⟩
  apply (finite_iff_nd g).mpr
  exact Classical.byContradiction fun h => p ((pointwise_iff_interior g).mpr
    (IMark.Ternary.interior_iff.mpr h))

/-- A base-independent test for pointwise failure. -/
theorem failure_iff_some_automatic_sparse (g : Star u v) :
    ¬ Pointwise u v ↔
      (∃ b : Nat, 1 < b ∧ Automatic b (labels u v)) ∧
        ¬ LowerDensity (fun n => value u v (5*n) = 0) := by
  constructor
  · intro h
    obtain ⟨aut,no⟩ := (failure_iff_automatic_sparse g).mp h
    exact ⟨⟨3,by decide,aut⟩,no⟩
  · rintro ⟨⟨b,hb,aut⟩,no⟩ p
    exact no ((automatic_iff_density g hb aut (fun n => (labels_zero _ _ n).symm)).mp p)

end IMark.Long.Stars
