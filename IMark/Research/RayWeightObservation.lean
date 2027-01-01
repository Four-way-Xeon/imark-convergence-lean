import IMark.Research.RayWeightBlocks
import IMark.Research.RayWeightMarkers
import IMark.Research.RayWeightColour

/-!
# A single divisibility bit bounds every projection weight

For either starred game, in any integer base b > 1, if the sequence
indicating m | W(n) is automatic for some m > 1, all weights are
bounded. There is no convergence hypothesis here.

Under unbounded weights this also gives the complete base classification
of the genuine outcome word. It is automatic precisely if pointwise
convergence fails and the base is a positive power of three.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank Complexity RayAutomatic IMark.GrowthScale

variable {u v b m A : Nat} {F : Nat → Nat}

/-- Only the two ordinary progressions are tested, and any finite prefix
can be omitted. Marking all nondivisible weights but no losing heap is
enough. The intermediate weights are left unconstrained. -/
theorem two_columns (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (full : (¬ ∃ k, b = 3^k) ∨ Pointwise u v)
    (test : Nat → Prop)
    (seen : ∀ n, A ≤ n → Matching.Ideal u v n → weight u v n%m ≠ 0 → test (F n))
    (safe : ∀ n, A ≤ n → Matching.Ideal u v n → test (F n) → value u v n ≠ 0)
    (aut : Automatic b F) : ∃ K, ∀ n, weight u v n ≤ K := by
  obtain ⟨t,ht,inside⟩ := markers g hb hm ((Stars.extra_interior_iff g hb).mpr full)
    (P := fun n => test (F n)) seen
  obtain ⟨d,p,h,hd,hp,grid⟩ := AutomaticGrid.grid hb (by decide : 0 < 5)
    (by omega : 0 < A+1) (fun r z => r=t ∧ test z) (by intros; rfl) inside aut
  apply Classical.byContradiction
  intro bad
  have high : Unbounded u v := by
    intro K
    obtain ⟨n,no⟩ := Classical.not_forall.mp (fun e => bad ⟨K,e⟩ : ¬ ∀ n, weight u v n ≤ K)
    exact ⟨n,by omega⟩
  refine no_grid g high ht (Nat.one_lt_pow (by omega) hb) hp A ?_ grid
  rintro n hn ⟨tag,mark⟩
  exact ⟨tag,safe n hn (by unfold Matching.Ideal;omega) mark⟩

/-- Even distinguishing the outcomes on the two ordinary residues forces
bounded weights on the pointwise branch, in every base. The conclusion
also holds without that hypothesis in bases independent of three. -/
theorem bounded_of_outcomes (g : Star u v) (hb : 1 < b)
    (full : (¬ ∃ k, b = 3^k) ∨ Pointwise u v)
    (test : Nat → Prop)
    (read : ∀ n, A ≤ n → Matching.Ideal u v n → (test (F n) ↔ value u v n ≠ 0))
    (aut : Automatic b F) : ∃ K, ∀ n, weight u v n ≤ K := by
  apply two_columns g hb (by decide : 1 < 2) full test (A := A) _ _ aut
  · intro n hn ordinary nz
    exact (read n hn ordinary).mpr (weight_pos.mp (by omega))
  exact fun n hn ordinary => (read n hn ordinary).mp

/-- A complete dichotomy for the true win/loss word when weights are
unbounded. The use of pointwise convergence here is part of the
classification, not a hypothesis of the theorem. -/
theorem outcomes_iff (g : Star u v) (hb : 1 < b) (high : Unbounded u v) :
    Automatic b (labels u v) ↔ (¬ Pointwise u v) ∧ ∃ k, b = 3^k := by
  constructor
  · intro aut
    have no : ¬ Pointwise u v := by
      intro pw
      obtain ⟨K,cap⟩ := bounded_of_outcomes g hb (.inr pw) (fun z => z ≠ 0)
        (A := 0) (by intro n _ _;simp [labels]) aut
      obtain ⟨n,gt⟩ := high K
      exact Nat.not_le_of_gt gt (cap n)
    exact ⟨no,(star_automatic g no hb).mp aut⟩
  exact fun ⟨no,power⟩ => (star_automatic g no hb).mpr power

/-- No pointwise or uniform hypothesis is needed for this test. -/
theorem bounded_of_divisibility (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (aut : Automatic b (fun n => WeightColour.indicator m 0 (weight u v n))) :
    ∃ K, ∀ n, weight u v n ≤ K := by
  by_cases pw : Pointwise u v
  · refine two_columns g hb hm (.inr pw) (fun z => z=0) (A := 0) ?_ ?_ aut
    · intro n _ _ nz
      simp [WeightColour.indicator,nz]
    intro n _ _ seen
    apply weight_pos.mp
    by_cases zero : weight u v n=0
    · simp [WeightColour.indicator,zero] at seen
    omega
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr pw
  exact False.elim ((WeightColour.single_residue h g hb hm (by omega : 0 < m)).2 aut)

theorem bounded_of_residue (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (aut : Automatic b (fun n => weight u v n%m)) :
    ∃ K, ∀ n, weight u v n ≤ K := by
  by_cases pw : Pointwise u v
  · refine two_columns g hb hm (.inr pw) (fun z => z≠0) (A := 0) ?_ ?_ aut
    · exact fun _ _ _ nz => nz
    intro n _ _ nz
    apply weight_pos.mp
    by_cases zero : weight u v n=0
    · simp [zero] at nz
    omega
  obtain ⟨L,h⟩ := (lastCenter_iff g).mpr pw
  exact False.elim (WeightMod.all_heaps h g hb hm aut)

end IMark.Long.OffsetGrid.WeightPrefix
