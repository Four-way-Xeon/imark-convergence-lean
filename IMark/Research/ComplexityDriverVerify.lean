import IMark.Research.ComplexityDriverCert

/-!
# Finite verification and a self-contained i-Mark checker

Supply a proposed digit automaton for the *full* game values and an
integer L. Use 0,...,L as representatives. Every digit successor must
have an equivalent representative, and every representative must obey
the mex equation. This is an inductive certificate, so its consequences
apply to all heap sizes. A failed certificate yields no game verdict.
-/

namespace IMark.Driven.Candidate

variable {b M L n : Nat} (C : Candidate b M) (hb : 1 < b) (R : Rules)

/-- Select the first equivalent representative. The fallback is checked
as well, so failure to find one cannot certify incorrect data. -/
def rep (L n : Nat) : Fin (L+1) :=
  ((List.finRange (L+1)).find? (fun i => decide (C.Similar hb R i.val n))).getD 0

def source (L : Nat) : Source b (L+1) :=
  Source.fromTables (Vector.ofFn fun a => C.rep hb R L a.val)
    (Vector.ofFn fun q => Vector.ofFn fun a => C.rep hb R L (b*q.val+a.val))
    (Vector.ofFn fun q => C.divisionInputs hb R q.val)

def Closed (L : Nat) : Prop :=
  ∀ i ≤ L, ∀ a : Fin b,
    C.Similar hb R (C.rep hb R L (b*i+a.val)).val (b*i+a.val)

def Equations (L : Nat) : Prop :=
  ∀ i ≤ L, C.val hb i = mex ((R.moves i).map (C.val hb))

instance : Decidable (C.Closed hb R L) := by unfold Closed; infer_instance
instance : Decidable (C.Equations hb R L) := by unfold Equations; infer_instance

def verify (L : Nat) : Bool :=
  decide (C.Leading hb ∧ C.Closed hb R L ∧ C.Equations hb R L)

/-- The computed representative remains equivalent at every depth. -/
theorem represents (h₀ : C.Leading hb) (hc : C.Closed hb R L) (n : Nat) :
    C.Similar hb R ((C.source hb R L).graph.run hb n).val n := by
  let A := (C.source hb R L).graph
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < b
    · have h := hc 0 (Nat.zero_le _) ⟨n,hn⟩
      rw [Nat.mul_zero,Nat.zero_add] at h
      rw [A.initial hb ⟨n,hn⟩]
      simpa only [A,source,Source.graph,Source.fromTables,Vector.getElem_ofFn] using h
    let d : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
    let q := A.run hb (n/b)
    have h := C.extend hb R h₀ (ih (n/b) (Nat.div_lt_self (by omega) hb)) d
    have g := C.trans hb R (hc q.val (by omega) d) h
    have e := A.advance hb (Nat.div_pos (by omega : b ≤ n) (by omega)) d
    have hd : b*(n/b)+d.val = n := Nat.div_add_mod _ _
    rw [hd] at e g
    change C.Similar hb R (A.run hb n).val n
    rw [e]
    simpa only [A,q,source,Source.graph,Source.fromTables,Vector.getElem_ofFn] using g

/-- A successfully verified finite table computes the actual Grundy
sequence at all heaps, including zero. -/
theorem correct (h : C.verify hb R L = true) : C.val hb = R.value := by
  obtain ⟨h₀,hc,he⟩ := of_decide_eq_true h
  funext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hs := C.represents hb R h₀ hc m
    have eq : C.val hb m = mex ((R.moves m).map (C.val hb)) := by
      rw [← C.same_val hb R hs, ← C.same_moves hb R hs]
      exact he _ (by omega)
    rw [eq,R.value_eq]
    apply congrArg mex
    exact List.map_congr_left fun i hi => ih i (R.smaller hi)

/-- Recover the exact source hypothesis of the transformation criterion. -/
theorem reads (h : C.verify hb R L = true) :
    (C.source hb R L).Reads hb R.inputs := by
  obtain ⟨h₀,hc,_⟩ := of_decide_eq_true h
  intro m _
  have e := C.same_inputs hb R (C.represents hb R h₀ hc m)
  change R.inputs m = (C.source hb R L).emit _
  simp only [source,Source.fromTables,Vector.getElem_ofFn] at e ⊢
  rw [e,divisionInputs,C.correct hb R h]
  rfl

/-- A certificate failure returns none. A successful certificate returns
a conclusive Boolean verdict on uniform convergence. -/
def verdict (L : Nat) : Option Bool :=
  if C.verify hb R L then some ((C.source hb R L).check R) else none

theorem sound {answer : Bool} (h : C.verdict hb R L = some answer) :
    answer = true ↔ ∃ c, R.PaperBound c := by
  unfold verdict at h
  split at h
  · rename_i hv
    obtain rfl := Option.some.inj h
    exact (C.source hb R L).decides R hb (C.reads hb R hv)
  · contradiction

/-- An optional negative shortcut. Equal tables at two distinct levels
force their future to repeat, so failure there is permanent. -/
def rejectAt (L j p : Nat) : Bool :=
  let T := (C.source hb R L).driver R
  C.verify hb R L && decide (0 < p) && !T.checkAt j && decide (T.table (j+p) = T.table j)

theorem no_bound {j p : Nat} (h : C.rejectAt hb R L j p = true) :
    ¬ ∃ c, R.PaperBound c := by
  simp only [rejectAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv,hp⟩,hc⟩,he⟩ := h
  intro hang
  have hr := (C.source hb R L).reads_update R hb (C.reads hb R hv)
  exact ((C.source hb R L).driver R).rejects_cycle hb hr hp hc he (R.uniform_iff.mpr hang)

/-- For a positive answer it suffices to verify a smaller depth k. -/
def early (L k : Nat) : Bool :=
  C.verify hb R L && ((C.source hb R L).driver R).checkAt k

theorem early_bound {k : Nat} (h : C.early hb R L k = true) :
    R.PaperBound (max R.w (2*b^k)) := by
  rw [early,Bool.and_eq_true] at h
  obtain ⟨hv,hc⟩ := h
  exact (C.source hb R L).bound R hb (C.reads hb R hv) hc

end IMark.Driven.Candidate
