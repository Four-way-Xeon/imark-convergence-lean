import IMark.Research.RayWeightRecover
import IMark.Research.RayWeightClass

/-!
# One fixed bit is enough for automaticity of the full weight

For either starred game and any fixed base, testing divisibility of the
weight by any one modulus m > 1 is automatic exactly when the entire
weight is automatic. The analogous statement holds for the test of
residue one. More generally, every ultimately periodic observation
separating zero and one is classified by its tail.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank RayAutomatic Complexity WeightColour

variable {u v b p m r A : Nat} {f : Nat → Nat}

/-- A colouring with constant tail carries exactly the automaticity
of the win/loss sequence, for any two positive subtraction steps. -/
theorem flat_iff (hu : 0 < u) (hv : u < v) (sep : f 0 ≠ f 1)
    (flat : ∀ n, A ≤ n → f n = f A) :
    Automatic b (fun n => f (weight u v n)) ↔ Automatic b (labels u v) := by
  refine ⟨labels_of_colour hu hv sep,?_⟩
  intro out
  have eq : (fun n => f (weight u v n)) = fun n => f (min (weight u v n) A) := by
    funext n
    rcases Nat.le_total (weight u v n) A with low|high
    · rw [Nat.min_eq_left low]
    rw [Nat.min_eq_right high,flat _ high]
  rw [eq]
  exact transform (truncated out A) f

/-- For the two starred games, nonconstant periodic tails carry exactly
the automaticity of the full weight, provided zero and one are separated. -/
theorem active_iff (g : Star u v) (hb : 1 < b) (sep : f 0 ≠ f 1)
    (hp : 0 < p) (per : Period f A p)
    (active : ∃ x y, A ≤ x ∧ A ≤ y ∧ f x ≠ f y) :
    Automatic b (fun n => f (weight u v n)) ↔ Automatic b (weight u v) := by
  refine ⟨?_,fun aut => transform aut f⟩
  intro aut
  apply (automatic_iff g hb).mpr
  refine ⟨labels_of_colour g.pos.1 g.pos.2 sep aut,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨L,last⟩ := (lastCenter_iff g).mpr no
  exact WeightColour.all_heaps last g hb hp per active aut

/-- One formula for both cases of an ultimately periodic observation. -/
theorem colour_iff (g : Star u v) (hb : 1 < b) (sep : f 0 ≠ f 1)
    (hp : 0 < p) (per : Period f A p) :
    Automatic b (fun n => f (weight u v n)) ↔
      Automatic b (labels u v) ∧ (Pointwise u v ∨ ∀ n, A ≤ n → f n=f A) := by
  by_cases flat : ∀ n, A ≤ n → f n=f A
  · rw [flat_iff g.pos.1 g.pos.2 sep flat]
    exact ⟨fun aut => ⟨aut,.inr flat⟩,fun h => h.1⟩
  obtain ⟨n,no⟩ := Classical.not_forall.mp flat
  obtain ⟨high,diff⟩ := Classical.not_imp.mp no
  rw [active_iff g hb sep hp per ⟨n,A,high,Nat.le_refl _,diff⟩,automatic_iff g hb]
  exact ⟨fun h => ⟨h.1,.inl h.2⟩,fun h => ⟨h.1,h.2.resolve_right flat⟩⟩

/-- For an observation of period m from the start, differing values
at zero and one are enough to invoke the active case. -/
theorem periodic_iff (g : Star u v) (hb : 1 < b) (sep : f 0 ≠ f 1)
    (hm : 0 < m) (per : ∀ n, f (n+m) = f n) :
    Automatic b (fun n => f (weight u v n)) ↔ Automatic b (weight u v) :=
  active_iff g hb sep hm (A := 0) (fun n _ => per n) ⟨0,1,by decide,by decide,sep⟩

theorem single_bit_iff (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (hr : r=0 ∨ r=1) :
    Automatic b (fun n => indicator m r (weight u v n)) ↔ Automatic b (weight u v) := by
  have diff : indicator m r 0 ≠ indicator m r 1 := by
    rcases hr with rfl|rfl <;> simp [indicator,Nat.mod_eq_of_lt hm]
  apply periodic_iff g hb diff (show 0 < m by omega)
  intro n
  simp only [indicator,Nat.add_mod_right]

theorem divisibility_iff (g : Star u v) (hb : 1 < b) (hm : 1 < m) :
    Automatic b (fun n => indicator m 0 (weight u v n)) ↔
      Automatic b (labels u v) ∧ Pointwise u v :=
  (single_bit_iff g hb hm (.inl rfl)).trans (automatic_iff g hb)

theorem residue_iff (g : Star u v) (hb : 1 < b) (hm : 1 < m) :
    Automatic b (fun n => weight u v n%m) ↔ Automatic b (weight u v) :=
  periodic_iff (f := (·%m)) g hb (by rw [Nat.zero_mod,Nat.mod_eq_of_lt hm];decide)
    (show 0 < m by omega) (fun n => Nat.add_mod_right n m)

/-- Exact unit weight, as opposed to residue one, only tests automaticity
of outcomes. This holds for arbitrary positive steps u < v. -/
theorem unit_iff (hu : 0 < u) (hv : u < v) :
    Automatic b (fun n => if weight u v n=1 then 1 else 0) ↔
      Automatic b (labels u v) := by
  apply flat_iff (f := fun n => if n=1 then 1 else 0) hu hv (by decide) (A := 2)
  intro n hi
  simp [show n ≠ 1 by omega]

end IMark.Long.OffsetGrid.WeightPrefix
