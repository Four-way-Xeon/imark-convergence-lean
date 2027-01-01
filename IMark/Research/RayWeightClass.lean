import IMark.Research.RayWeightObservation
import IMark.Research.RayWeightTruncate

/-!
# Exact automaticity tests for the full projection weight

At a fixed base, automaticity of the full weight is equivalent to
automaticity of the win/loss sequence together with pointwise convergence.
It is also equivalent to automaticity of divisibility by each modulus
in any prescribed unbounded family.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank Complexity RayAutomatic WeightColour GrowthBad

variable {u v b m : Nat} {F : Nat → Nat}

/-- Output postprocessing leaves the transition graph unchanged. -/
theorem transform (aut : Automatic b F) (f : Nat → Nat) :
    Automatic b (fun n => f (F n)) := by
  obtain ⟨N,⟨M⟩⟩ := aut
  exact ⟨N,⟨M.state,M.step,fun s => f (M.read s),M.update,
    fun n hn => congrArg f (M.correct n hn)⟩⟩

private theorem outcome_of_observation (aut : Automatic b F)
    (test : Nat → Prop) (read : ∀ n, test (F n) ↔ value u v n = 0) :
    Automatic b (labels u v) := by
  apply (Readable.from_machine aut test).machine
  intro x y same
  rw [read x,read y] at same
  unfold labels
  by_cases e : value u v x = 0
  · simp [e,same.mp e]
  simp [e,mt same.mpr e]

theorem pointwise_of_cap (g : Star u v) (cap : ∃ K, ∀ n, weight u v n ≤ K) :
    Pointwise u v := by
  obtain ⟨K,all⟩ := cap
  apply (pointwise_iff_sublinear g).mpr
  intro k
  exact ⟨k*K,fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (all n)) hn⟩

/-- Full weights are automatic exactly when the true outcome word
is automatic and pointwise convergence holds. -/
theorem automatic_iff (g : Star u v) (hb : 1 < b) :
    Automatic b (weight u v) ↔ Automatic b (labels u v) ∧ Pointwise u v := by
  constructor
  · intro aut
    have out := outcome_of_observation (u := u) (v := v) aut (· = 0)
      (fun n => by have := weight_pos (u := u) (v := v) (n := n);omega)
    have bound := bounded_of_residue g hb (by decide : 1 < 2) (transform aut (·%2))
    exact ⟨out,pointwise_of_cap g bound⟩
  rintro ⟨out,pw⟩
  obtain ⟨_,cap⟩ := bounded_of_outcomes g hb (.inr pw) (fun z => z ≠ 0)
    (A := 0) (by intro n _ _;simp [labels]) out
  exact restore out cap

/-- The extra bit can be chosen in advance, including parity. -/
theorem outcome_bit_iff (g : Star u v) (hb : 1 < b) (hm : 1 < m) :
    Automatic b (weight u v) ↔ Automatic b (labels u v) ∧
      Automatic b (fun n => indicator m 0 (weight u v n)) := by
  constructor
  · intro aut
    exact ⟨((automatic_iff g hb).mp aut).1,transform aut (indicator m 0)⟩
  rintro ⟨out,aut⟩
  obtain ⟨_,cap⟩ := bounded_of_divisibility g hb hm aut
  exact restore out cap

/-- It suffices to supply a single divisibility bit for each of
arbitrarily large moduli. The machines can vary with the modulus. -/
theorem bits_iff (g : Star u v) (hb : 1 < b) :
    Automatic b (weight u v) ↔ ∀ K, ∃ m, K < m ∧
      Automatic b (fun n => indicator m 0 (weight u v n)) := by
  refine ⟨fun aut K => ⟨K+1,Nat.lt_succ_self _,transform aut (indicator _ 0)⟩,?_⟩
  intro many
  obtain ⟨_,large,bit⟩ := many 1
  obtain ⟨K,cap⟩ := bounded_of_divisibility g hb large bit
  obtain ⟨m,hm,aut⟩ := many K
  apply restore _ cap
  apply outcome_of_observation aut (· = 1)
  intro n
  have tiny : weight u v n < m := Nat.lt_of_le_of_lt (cap n) hm
  have := weight_pos (u := u) (v := v) (n := n)
  simp only [indicator,Nat.mod_eq_of_lt tiny]
  split <;> omega

theorem residues_iff (g : Star u v) (hb : 1 < b) :
    Automatic b (weight u v) ↔ ∀ K, ∃ m, K < m ∧
      Automatic b (fun n => weight u v n%m) := by
  refine ⟨fun aut K => ⟨K+1,Nat.lt_succ_self _,transform aut (·%(K+1))⟩,?_⟩
  intro many
  obtain ⟨_,large,bit⟩ := many 1
  obtain ⟨K,cap⟩ := bounded_of_residue g hb large bit
  obtain ⟨m,hm,aut⟩ := many K
  have same : (fun n => weight u v n%m) = weight u v :=
    funext fun n => Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (cap n) hm)
  rwa [same] at aut

/-- Automatic outcomes separate the two convergence alternatives by
any one fixed divisibility test. -/
theorem pointwise_iff_bit (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (out : Automatic b (labels u v)) :
    Pointwise u v ↔ Automatic b (fun n => indicator m 0 (weight u v n)) := by
  have eq := (automatic_iff g hb).symm.trans (outcome_bit_iff g hb hm)
  exact ⟨fun pw => (eq.mp ⟨out,pw⟩).2,fun bit => (eq.mpr ⟨out,bit⟩).2⟩

end IMark.Long.OffsetGrid.WeightPrefix
