import IMark.Research.GrowthRoughForward
import IMark.Research.GrowthRoughDescent
import IMark.Research.GrowthRoughLimits
import IMark.Research.GrowthColour
import IMark.Research.OutcomeTransport

/-!
# High numerical values and loss of the maximal zero density

For either starred game the following are equivalent:

* the values at least three have positive lower density,
* the starts of chains of such values under multiplication by six do,
* the high values with some nonzero subtraction option do,
* the losing proportion in prefixes stays uniformly below two fifths.

For pointwise convergence the exact test uses high values with a
nonzero subtraction option. Failure is equivalent to a bounded count
of these positions in all late intervals [n,3n), or even a logarithmic
bound along an unbounded subsequence of ternary prefixes.
-/

namespace IMark.Long.GrowthRough

open Density PhaseDensity Complexity
open Rank (Star Pointwise)
open IMark.GrowthDisk (Cheap)
open IMark.Ternary (tally LowerDensity)

variable {u v b c : Nat}

private theorem indicator (P : Nat → Prop) [DecidablePred P] (N : Nat) :
    total (fun n => if P n then 1 else 0) 0 N = tally P N := by
  induction N with
  | zero => simp [total,tally]
  | succ N ih =>
    rw [total_add,ih,tally,tally,List.range_succ,List.filter_append,List.length_append]
    by_cases h : P N <;> simp [total,h]

theorem dense_iff_frequent : GrowthColour.Dense u v ↔ Frequent (high u v) := by
  unfold GrowthColour.Dense LowerDensity Frequent high
  simp only [indicator (fun n => 3 ≤ value u v n)]

theorem frequent_iff_rough (g : Star u v) :
    Frequent (deficit u v) ↔ Frequent (rough u v) :=
  ⟨(deficit_comparison g).frequent (by decide),(rough_comparison g).frequent (by decide)⟩

theorem frequent_iff_high (g : Star u v) :
    Frequent (deficit u v) ↔ Frequent (high u v) := by
  constructor
  · intro h
    apply ((frequent_iff_rough g).mp h).mono
    intro n
    unfold rough high
    split <;> split <;> omega
  intro h
  exact (first_comparison g).frequent (by decide) (frequent_first_of_high g h)

theorem frequent_iff_first (g : Star u v) :
    Frequent (deficit u v) ↔ Frequent (first u v) :=
  ⟨fun h => frequent_first_of_high g ((frequent_iff_high g).mp h),
    (first_comparison g).frequent (by decide)⟩

/-- The upper limit of the losing proportion is strictly less than
2/5 exactly when high values have positive lower density. -/
theorem dense_iff_gap (g : Star u v) : GrowthColour.Dense u v ↔ Gap u v :=
  dense_iff_frequent.trans ((frequent_iff_high g).symm.trans (frequent_iff_gap g))

def Approaches (u v : Nat) :=
  ∀ K S : Nat, 0 < K → ∃ N, S ≤ N ∧ K*(2*N) < K*(5*count u v 0 N)+N

theorem approaches_iff (g : Star u v) :
    Approaches u v ↔ ¬ GrowthColour.Dense u v := by
  rw [dense_iff_gap g]
  constructor
  · rintro h ⟨K,S,hK,gap⟩
    obtain ⟨N,hn,e⟩ := h K S hK
    exact Nat.not_lt_of_ge (gap N hn) e
  intro h K S hk
  apply Classical.byContradiction
  intro no
  exact h ⟨K,S,hk,fun N hn => Nat.le_of_not_gt fun e => no ⟨N,hn,e⟩⟩

theorem consequences (g : Star u v) (h : Approaches u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Automatic b (value u v) :=
  GrowthColour.sparse_consequences g ((approaches_iff g).mp h)

theorem failure_iff_rare (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ B C, Rare (rough u v) B C := by
  constructor
  · intro fail
    obtain ⟨B,C,h⟩ := (Stars.failure_iff_near g).mp fail
    exact ⟨_,_,(rough_comparison g).rare (B := B) (D := C+7) (h.deficits g)⟩
  rintro ⟨B,C,h⟩
  have few : FewDeficits u v (77760+432*B) (1101600*(9*C)) := (deficit_comparison g).rare h
  exact (Stars.failure_iff_rare g).mpr ⟨_,few.rigid g⟩

theorem failure_iff_cheap (g : Star u v) :
    ¬ Pointwise u v ↔ Cheap (rough u v) := by
  constructor
  · intro fail
    obtain ⟨_,_,rare⟩ := (failure_iff_rare g).mp fail
    exact rare_cheap rare
  intro h p
  exact OutcomeLoss.no_cheap g p ((deficit_comparison g).cheap h)

theorem pointwise_iff_growth (g : Star u v) :
    Pointwise u v ↔ ∀ C : Nat, ∃ R : Nat, ∀ k, R ≤ k →
      C*(k+1) < total (rough u v) 0 (3^k) := by
  constructor
  · intro h C
    apply Classical.byContradiction
    intro no
    apply (failure_iff_cheap g).mpr _ h
    refine ⟨C,?_⟩
    intro R
    apply Classical.byContradiction
    intro miss
    exact no ⟨R,fun k hk => Nat.lt_of_not_ge fun le => miss ⟨k,hk,le⟩⟩
  intro h
  apply Classical.byContradiction
  intro fail
  obtain ⟨C,pick⟩ := (failure_iff_cheap g).mp fail
  obtain ⟨R,large⟩ := h C
  obtain ⟨k,lo,small⟩ := pick R
  exact Nat.not_lt_of_ge small (large k lo)

theorem dense_rough_of_uniform (g : Star u v) (bound : PaperBound u v c) :
    Frequent (rough u v) :=
  (frequent_iff_rough g).mp ((frequent_iff_high g).mpr
    (dense_iff_frequent.mp (GrowthColour.dense_of_uniform g bound)))

theorem dense_rough_of_automatic (g : Star u v) (hb : 1 < b) (aut : Automatic b (value u v)) :
    Frequent (rough u v) :=
  (frequent_iff_rough g).mp ((frequent_iff_high g).mpr
    (dense_iff_frequent.mp (GrowthColour.dense_of_automatic g hb aut)))

end IMark.Long.GrowthRough
