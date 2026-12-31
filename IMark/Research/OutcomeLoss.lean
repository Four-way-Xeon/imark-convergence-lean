import IMark.Research.TernaryCover
import IMark.Research.PebbleFrontCover
import IMark.Research.RayCounts
import IMark.Research.Transfer14Deficit

/-!
# From transport of extra zeros to a count test

A bounded shortfall on [n,3n) forces a bounded number of disagreements
with the usual five-periodic pattern on the same intervals. A score
table satisfying Jump then lets us cover all extra zeros, in particular
the losing multiples of five, by boundedly many ternary directions.
The ternary accumulation theorem turns this into finiteness.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density PhaseDensity

variable {u v b c : Nat}

abbrev Bounded (u v : Nat) := ∃ B C, Near u v B C

/-- All quantities are integers. The strict inequality expresses a
shortfall greater than C in five times the number of zeros. -/
def Unbounded (u v : Nat) : Prop :=
  ∀ B C : Nat, ∃ n, B ≤ n ∧ 5*count u v n (2*n)+C < 4*n

theorem unbounded_iff : Unbounded u v ↔ ¬ Bounded u v := by
  constructor
  · rintro h ⟨B,C,f⟩
    obtain ⟨n,hn,small⟩ := h B C
    exact Nat.not_lt_of_ge (f n hn) small
  · intro h B C
    apply Classical.byContradiction
    intro no
    exact h ⟨B,C,fun n hn => Nat.le_of_not_gt fun e => no ⟨n,hn,e⟩⟩

theorem near_of_failure (g : Star u v) (h : ¬ Pointwise u v) : Bounded u v := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r,N,_,hr⟩ := Phase14.Tail.exact_of_failure h
    refine ⟨_,_,near_of_aligned (u := 1) (v := 4) (B := N) (C := 10*r)
      5 1 (by decide) (by decide) ?_⟩
    intro n hn
    have := hr n hn
    rw [show 2*(5*n) = 10*n by omega]
    omega
  · obtain ⟨N,r,_,hr⟩ := RayCounts.failure_forces h
    refine ⟨_,_,near_of_aligned (u := 2) (v := 3) (B := N) (C := 5*r)
      120 6 (by decide) (by decide) ?_⟩
    intro n hn
    have eq := hr n hn 1
    rw [Nat.pow_one, Nat.one_mul, show 120*(n*3-n) = 2*(120*n) by omega] at eq
    omega

theorem failure_of_cover (g : Star u v) {P : Nat → Prop}
    (cov : PebbleScale.ForwardCover P) (incl : ∀ m, value u v (5*m) = 0 → P (5*m)) :
    ¬ Pointwise u v := by
  obtain ⟨N,f⟩ := cov.finite_centers g incl
  intro yes
  obtain ⟨m,hm,hit⟩ := (Mantissa.pointwise_iff_infinite g).mp yes N
  exact f m hm hit

theorem iff_with_table {cfg : Front.Config} (g : Star cfg.u cfg.v) (hj : cfg.Jump)
    (init : ∀ x, cfg.Extra x → cfg.Valid x 0) :
    Pointwise cfg.u cfg.v ↔ Unbounded cfg.u cfg.v := by
  rw [unbounded_iff]
  constructor
  · intro p h
    obtain ⟨B,C,rare⟩ := (rigidity_iff g).mp h
    have cov := Front.Config.cover rare hj init
    refine failure_of_cover g cov ?_ p
    intro m hm
    exact ⟨by unfold Matching.Ideal; have := g.pos; omega,hm⟩
  · intro h
    exact Classical.byContradiction fun no => h (near_of_failure g no)

/-- The criterion is unchanged by taking a grid of interval origins
with fixed stride and offset, with alignment at either endpoint. -/
theorem aligned_iff (_g : Star u v) (d s : Nat) (hd : 0 < d) (hs : s ≤ d) :
    Bounded u v ↔ ∃ B C, ∀ n, B ≤ n →
      4*(d*n) ≤ 5*count u v (d*n-s) (2*(d*n))+C := by
  constructor
  · rintro ⟨B,C,h⟩
    refine ⟨B+s,C+4*s,?_⟩
    intro n hn
    have hl := Nat.le_mul_of_pos_left n hd
    have f := h (d*n-s) (by omega)
    have eq := total_add (mark u v) (d*n-s) (2*(d*n-s)) (2*s)
    rw [show 2*(d*n-s)+2*s = 2*(d*n) by omega] at eq
    unfold count at *
    omega
  · rintro ⟨B,C,h⟩
    exact ⟨_,_,near_of_aligned d s hd hs h⟩

end IMark.Long.OutcomeLoss
