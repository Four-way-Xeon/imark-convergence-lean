import IMark.Research.Transfer14Single60Model
import IMark.Research.Transfer14Single60Book14
import IMark.Research.Transfer14Single60Book23
import IMark.Research.Transfer14Tail
import IMark.Research.TripleInterior

/-!
# A single decimated subsequence detects pointwise convergence

For each starred game, pointwise convergence holds if and only if
there are infinitely many nonzero values at heaps 60j+24u. Here u is
the smaller subtraction. The proof uses the three-centre theorem in
one direction and the two conditional tail laws in the other.

The pointwise statement allows a different waiting time at each start.
It is weaker than a uniform convergence bound.
-/

namespace IMark.Long.Train.Single60

open Rank

variable {u v n b j : Nat}

instance : DecidablePred (Hit u v) := fun i => by unfold Hit; infer_instance

/-- A triple of centre zeros has a nonzero witness on the progression.
The multiplier may depend on the triple. -/
theorem locate (g : Star u v) (hn : 5 ≤ n) (h : Triple u v n) : Near u v n := by
  apply Classical.byContradiction
  intro no
  let w : Witness u v := ⟨g,(5*n-24)/36,24+(5*n-24)%36,n,by omega,by omega,by omega,h,no⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible w.models
  exact Game23.impossible w.models

/-- In the first failure law the two possible exceptions have
incompatible divisibility, one by three and one by two. -/
theorem tail14 (h : Phase14.Tail.Law b) (hj : b ≤ j) :
    value 1 4 (60*j+24) = 0 := by
  have l := h.left_rule (12*j+5) (by omega)
  rw [show 60*j+24 = 5*(12*j+5)-1 by omega]
  apply l.mpr
  constructor
  · intro e
    have := ((h.triple _ (by omega)).mp e).1
    omega
  intro e
  have := h.odd _ (by omega) e
  omega

/-- In the second failure law both right exceptions have odd
centre indices. The possible left exception also misses a factor three. -/
theorem tail23 (h : Rays.Law b) (hj : b ≤ j) :
    value 2 3 (60*j+48) = 0 := by
  rw [show 60*j+48 = 5*(12*j+9)+3 by omega]
  apply (h.three _ (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro e
    have := ((h.right _ (by omega)).mp e).1
    omega
  · intro _ e
    rw [show 5*((12*j+9+1)/2) = 10*(3*j+2)+5 by omega] at e
    have z := ((h.odd _ (by omega)).mp e).1
    have := ((h.even _ (by omega)).mp z).1
    omega
  intro _ e
  have := ((h.right _ (by omega)).mp e).1
  omega

theorem eventual (g : Star u v) (failed : ¬ Pointwise u v) :
    ∃ B, ∀ j, B ≤ j → value u v (60*j+24*u) = 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨b,h⟩ := Phase14.Tail.failure_iff.mp failed
    exact ⟨b,fun _ l => tail14 h l⟩
  obtain ⟨b,h⟩ := Phase23.failure_iff_rays.mp failed
  exact ⟨b,fun _ l => tail23 h l⟩

theorem interior (g : Star u v) (p : Pointwise u v) :
    IMark.Ternary.Interior (Hit u v) := by
  have inside : IMark.GrowthScale.Interior 3 (Triple u v) := triple_interior g p
  apply inside.near (N := 5) (D := 36) (E := 26) (by decide)
  intro n hn h
  obtain ⟨d,m,mem,l,t,hit⟩ := locate g hn h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact ⟨d,m,by omega,by omega,hit,l,by omega⟩

theorem pointwise_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ j, N ≤ j ∧ value u v (60*j+24*u) ≠ 0 := by
  constructor
  · exact visits_late ∘ interior g
  intro many
  apply Classical.byContradiction
  intro fail
  obtain ⟨B,law⟩ := eventual g fail
  obtain ⟨j,l,z⟩ := many B
  exact z (law j l)

theorem interior_iff (g : Star u v) :
    Pointwise u v ↔ IMark.Ternary.Interior (Hit u v) :=
  ⟨interior g,fun h => (pointwise_iff g).mpr (visits_late h)⟩

theorem failure_iff (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ B, ∀ j, B ≤ j → value u v (60*j+24*u) = 0 := by
  refine ⟨eventual g,?_⟩
  rintro ⟨B,h⟩ p
  obtain ⟨j,l,z⟩ := (pointwise_iff g).mp p B
  exact z (h j l)

/-- Five consecutive nonzero samples at arbitrarily late multiples of
twelve already force pointwise convergence in either starred game. -/
theorem of_five (g : Star u v)
    (h : ∀ N, ∃ A, N ≤ A ∧ ∀ i, A ≤ i → i ≤ A+4 → value u v (12*i) ≠ 0) :
    Pointwise u v := by
  apply (pointwise_iff g).mpr
  intro N
  obtain ⟨A,l,d⟩ := h (5*N+5)
  let j := (A+4-2*u)/5
  have ug := g
  unfold Star at ug
  have z := d (5*j+2*u) (by unfold j; omega) (by unfold j; omega)
  rw [show 12*(5*j+2*u) = 60*j+24*u by omega] at z
  exact ⟨j,by unfold j; omega,z⟩

end IMark.Long.Train.Single60
