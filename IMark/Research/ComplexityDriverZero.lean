import IMark.Research.ComplexityDriverComplete

/-!
# Verifying an outcome automaton instead of the full values

A zero label means a losing position. All other labels are equivalent.
The same digit congruence suffices to validate the Boolean recurrence
at every heap and to construct a source for the genuine division-to-zero
events. This part applies to any finite i-Mark rules.
-/

namespace IMark.Driven.Candidate

variable {b M L : Nat} (C : Candidate b M) (hb : 1 < b) (R : Rules)

def ZeroEquations (L : Nat) : Prop :=
  ∀ i ≤ L, C.val hb i = 0 ↔ 0 ∉ (R.moves i).map (C.val hb)

instance : Decidable (C.ZeroEquations hb R L) := by unfold ZeroEquations; infer_instance

def verifyZero (L : Nat) : Bool :=
  decide (C.Leading hb ∧ C.Closed hb R L ∧ C.ZeroEquations hb R L)

def Outcomes : Prop := ∀ n, C.val hb n = 0 ↔ R.value n = 0

theorem correct_zero (h : C.verifyZero hb R L = true) : C.Outcomes hb R := by
  obtain ⟨h₀,hc,he⟩ := of_decide_eq_true h
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hs := C.represents hb R h₀ hc m
    have eq : C.val hb m = 0 ↔ 0 ∉ (R.moves m).map (C.val hb) := by
      rw [← C.same_val hb R hs, ← C.same_moves hb R hs]
      exact he _ (by omega)
    rw [eq,R.value_eq,mex_eq_zero_iff]
    apply not_congr
    simp only [List.mem_map]
    exact exists_congr fun q => and_congr_right fun hq => ih q (R.smaller hq)

theorem verifyZero_iff (hL : b^count M R ≤ L+1) :
    C.verifyZero hb R L = true ↔ C.Leading hb ∧ C.Outcomes hb R := by
  constructor
  · intro h
    exact ⟨(of_decide_eq_true h).1,C.correct_zero hb R h⟩
  · rintro ⟨h₀,hv⟩
    apply decide_eq_true
    refine ⟨h₀,?_,?_⟩
    · intro i _ a
      obtain ⟨m,hm,hs⟩ := C.covered hb R h₀ (b*i+a.val)
      exact C.rep_of_witness hb R ⟨m,by omega,hs⟩
    · intro i _
      rw [hv i,R.value_eq,mex_eq_zero_iff]
      simp only [List.mem_map,hv _]

theorem zero_certificate_iff :
    (∃ L, C.verifyZero hb R L = true) ↔ C.Leading hb ∧ C.Outcomes hb R := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨(of_decide_eq_true h).1,C.correct_zero hb R h⟩
  · exact fun h => ⟨b^count M R,(C.verifyZero_iff hb R (by omega)).mpr h⟩

/-- The ordered labels need not be actual Grundy values. Membership
of zero in the output list is precisely the fact certified here. -/
theorem zero_inputs (h : C.verifyZero hb R L = true) (m : Nat) :
    0 ∈ R.inputs m ↔ 0 ∈ (C.source hb R L).emit ((C.source hb R L).graph.run hb m) := by
  obtain ⟨h₀,hc,_⟩ := of_decide_eq_true h
  have e := C.same_inputs hb R (C.represents hb R h₀ hc m)
  simp only [source,Source.fromTables,Vector.getElem_ofFn] at e ⊢
  rw [e]
  simp only [Rules.inputs,divisionInputs,List.mem_map,C.correct_zero hb R h _]

end IMark.Driven.Candidate
