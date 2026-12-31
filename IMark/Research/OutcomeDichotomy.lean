import IMark.Research.OutcomeLoss
import IMark.Research.Transfer14FrontCert14
import IMark.Research.Transfer14FrontCert23

/-!
# A common count test for both starred games

The interval [n,3n) contains 2n heaps. Its zero count, multiplied by
five, has upper bound 4n+7. Pointwise convergence is equivalent to its
shortfall below 4n being arbitrarily large.
-/

namespace IMark.Long.Stars

open Rank Density PhaseDensity

variable {u v : Nat}

theorem pointwise_iff_loss (g : Star u v) :
    Pointwise u v ↔ ∀ B C : Nat, ∃ n, B ≤ n ∧
      5*count u v n (2*n)+C < 4*n := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact OutcomeLoss.iff_with_table (cfg := Front14.config)
      (Or.inl ⟨rfl,rfl⟩) Front14.jump Front14.init
  · exact OutcomeLoss.iff_with_table (cfg := Front23.config)
      (Or.inr ⟨rfl,rfl⟩) Front23.jump Front23.init

theorem failure_iff_near (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ B C, Near u v B C := by
  change ¬ Pointwise u v ↔ OutcomeLoss.Bounded u v
  rw [show Pointwise u v ↔ OutcomeLoss.Unbounded u v from pointwise_iff_loss g,
    OutcomeLoss.unbounded_iff, Classical.not_not]

theorem failure_iff_rare (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ B C, Rare (mismatch u v) B C :=
  (failure_iff_near g).trans (rigidity_iff g)

theorem failure_iff_aligned (g : Star u v) (d s : Nat) (hd : 0 < d) (hs : s ≤ d) :
    ¬ Pointwise u v ↔ ∃ B C, ∀ n, B ≤ n →
      4*(d*n) ≤ 5*count u v (d*n-s) (2*(d*n))+C :=
  (failure_iff_near g).trans (OutcomeLoss.aligned_iff g d s hd hs)

/-- An eventual fixed loss with coefficient 3 or at least 5. Even a
mere bounded loss on these aligned intervals implies that exact law. -/
theorem failure_iff_exact23 : ¬ Pointwise 2 3 ↔
    ∃ B c, (c = 3 ∨ 5 ≤ c) ∧ ∀ n, B ≤ n →
      count 2 3 (120*n-6) (240*n) + c = 96*n := by
  constructor
  · intro h
    obtain ⟨B,c,hc,f⟩ := RayCounts.failure_forces h
    refine ⟨B,c,hc,?_⟩
    intro n hn
    have e := f n hn 1
    rwa [Nat.pow_one, Nat.one_mul, show 120*(n*3-n) = 240*n by omega,
      show 48*(n*3-n) = 96*n by omega] at e
  · rintro ⟨B,c,_,f⟩
    apply (failure_iff_aligned Mantissa.game23 120 6 (by decide) (by decide)).mpr
    refine ⟨B,5*c,?_⟩
    intro n hn
    have := f n hn
    rw [show 2*(120*n) = 240*n by omega]
    omega

theorem outcome_alternatives (g : Star u v) :
    ((∃ B C, Near u v B C) ∧ ∃ N, ∀ m, N ≤ m → value u v (5*m) ≠ 0) ∨
    (OutcomeLoss.Unbounded u v ∧ IMark.Ternary.Interior (fun m => value u v (5*m) = 0)) := by
  by_cases hp : Pointwise u v
  · exact .inr ⟨(pointwise_iff_loss g).mp hp,(pointwise_iff_interior g).mp hp⟩
  · exact .inl ⟨(failure_iff_near g).mp hp,(finite_iff_nd g).mpr
      (Classical.byContradiction fun h => hp ((pointwise_iff_interior g).mpr
        (IMark.Ternary.interior_iff.mpr h)))⟩

end IMark.Long.Stars
