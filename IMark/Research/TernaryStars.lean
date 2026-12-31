import IMark.Research.TernaryPaired23
import IMark.Research.Ternary14
import IMark.Research.TernaryAutomatic

/-!
# Ternary accumulation in both starred rows

Arbitrarily late hits on the multiples of five force a whole interval
of ternary limit points. Both the premise and the conclusion are about
the true zero set, and both are equivalent to pointwise convergence.
The last theorem characterizes pointwise failure by automaticity and
a density condition. None of these statements assumes uniform convergence.
-/

namespace IMark.Long.Mantissa

open Rank IMark.Ternary

theorem transfer23 (nd : ND (center 2 3)) : Transfer (center 2 3) 28 := by
  apply transfer_of_band (r := radius23) game23 (by decide)
  intro a b ha _ band l r hl hr hb
  apply nd.gap_of_pairs ha hl hr hb
  intro i T x y hi hi' hx hy
  apply Classical.byContradiction
  intro bad
  have s := band.stack23 hi hi' hx hy bad
  exact (interior_iff.mp s.interior) nd

theorem pointwise_iff_interior23 : Pointwise 2 3 ↔ Interior (center 2 3) :=
  ⟨fun h => center_interior transfer23 ((pointwise_iff_infinite game23).mp h),
   pointwise_of_interior game23⟩

end IMark.Long.Mantissa

namespace IMark.Long.Stars

open Rank Mantissa IMark.Ternary Complexity RayAutomatic

variable {u v : Nat}

/-- Every ternary subinterval of some interval is visited at unbounded
scales. The exponent witnessing a visit can depend on the subinterval. -/
theorem pointwise_iff_interior (g : Star u v) :
    Pointwise u v ↔ Interior (fun n => value u v (5*n) = 0) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pointwise_iff_interior14
  · exact pointwise_iff_interior23

theorem infinite_iff_interior (g : Star u v) :
    (∀ N, ∃ n, N ≤ n ∧ value u v (5*n) = 0) ↔
      Interior (fun n => value u v (5*n) = 0) :=
  (pointwise_iff_infinite g).symm.trans (pointwise_iff_interior g)

/-- For both games, nowhere dense ternary limit set is equivalent
to finiteness, including the case of an empty limit set. -/
theorem finite_iff_nd (g : Star u v) :
    (∃ N, ∀ n, N ≤ n → value u v (5*n) ≠ 0) ↔
      ND (fun n => value u v (5*n) = 0) := by
  constructor
  · rintro ⟨N,hn⟩
    apply Classical.byContradiction
    intro notND
    obtain ⟨m,hm,h⟩ := (infinite_iff_interior g).mpr (interior_iff.mpr notND) N
    exact hn m hm h
  · intro nd
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact finite_of_nd nd (transfer14 nd)
    · exact finite_of_nd nd (transfer23 nd)

theorem density_of_automatic (g : Star u v) (p : Pointwise u v)
    (aut : Automatic 3 (labels u v)) :
    LowerDensity (fun n => value u v (5*n) = 0) :=
  ((pointwise_iff_interior g).mp p).automatic_density aut
    (fun m => (labels_zero u v (5*m)).symm)

private theorem many {P : Nat → Prop} [DecidablePred P] (h : LowerDensity P) :
    ∀ N, ∃ n, N ≤ n ∧ P n := by
  obtain ⟨C,S,_,h⟩ := h
  intro N
  apply Classical.byContradiction
  intro stop
  have flat (n : Nat) (hn : N ≤ n) : tally P n = tally P N := by
    induction n with
    | zero => rw [show N = 0 by omega]
    | succ n ih =>
      by_cases e : N = n+1
      · rw [e]
      have q : ¬ P n := fun p => stop ⟨n,by omega,p⟩
      have eq : tally P (n+1) = tally P n := by
        simp [tally, List.range_succ, List.filter_append, q]
      exact eq.trans (ih (by omega))
  have f := h (S+N+C*tally P N+1) (by omega)
  rw [flat (S+N+C*tally P N+1) (by omega)] at f
  omega

/-- No infinite set of centre zeros of lower density zero can occur
together with a ternary-automatic outcome word. The density is taken
among the multiples of five. -/
theorem failure_iff_automatic_sparse (g : Star u v) :
    ¬ Pointwise u v ↔
      Automatic 3 (labels u v) ∧ ¬ LowerDensity (fun n => value u v (5*n) = 0) := by
  constructor
  · intro h
    have aut := (star_automatic g h (by decide : 1 < 3)).mpr ⟨1,rfl⟩
    exact ⟨aut,fun den => h ((pointwise_iff_infinite g).mpr (many (P := fun n => value u v (5*n) = 0) den))⟩
  · rintro ⟨aut,notDense⟩ p
    exact notDense (density_of_automatic g p aut)

end IMark.Long.Stars
