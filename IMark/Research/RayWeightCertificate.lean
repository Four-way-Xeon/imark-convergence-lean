import IMark.Research.RayWeightVerdict

/-!
# Exactly which convergence certificates exist?

The two bits classify conclusive certificates, with no assumption that
an outcome automaton exists. Any ordinary N-state digit machine for
the outcomes can be presented to the verifier using N+1 states.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank Complexity RayAutomatic IMark.Driven

variable {u v b N : Nat} {point uniform : Bool}

/-- One extra state takes care of zero and leading zeroes. -/
def candidate (A : DigitMachine b N (labels u v)) : Candidate b (N+1) where
  start := Fin.last N
  step s d := if h : s.val < N then (A.step ⟨s.val,h⟩ d).castSucc
    else if d.val=0 then Fin.last N else (A.state d.val).castSucc
  label s := if h : s.val < N then A.read ⟨s.val,h⟩ else 0

theorem candidate_leading (A : DigitMachine b N (labels u v)) (hb : 1 < b) :
    (candidate A).Leading hb := by simp [Candidate.Leading,candidate]

private theorem candidate_run (A : DigitMachine b N (labels u v)) (hb : 1 < b)
    {n : Nat} (hn : 0 < n) : (candidate A).run hb n = (A.state n).castSucc := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Candidate.run,ite_eq_right (by omega)]
    let d : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
    by_cases low : n < b
    · rw [Nat.div_eq_of_lt low,Candidate.run,ite_eq_left rfl]
      simp [candidate,Nat.mod_eq_of_lt low,show n ≠ 0 by omega]
    have pos : 0 < n/b := Nat.div_pos (by omega) (by omega)
    rw [ih _ (Nat.div_lt_self hn hb) pos]
    have e : b*(n/b)+d.val=n := Nat.div_add_mod n b
    have step := A.update _ pos d
    rw [e] at step
    change (candidate A).step (A.state (n/b)).castSucc d = _
    simp [candidate,(A.state (n/b)).isLt,step]

theorem candidate_reads (A : DigitMachine b N (labels u v)) (hb : 1 < b) (n : Nat) :
    (candidate A).val hb n=0 ↔ value u v n=0 := by
  by_cases zero : n=0
  · subst n
    have real : value u v 0=0 := by
      have := weight_pos (u := u) (v := v) (n := 0)
      have := weight_le u v 0
      omega
    rw [Candidate.val,Candidate.run,ite_eq_left rfl]
    simp [candidate,real]
  rw [Candidate.val,candidate_run A hb (by omega),← labels_zero,A.correct _ (by omega)]
  simp [candidate,(A.state n).isLt]

variable (hb : 1 < b) (g : Star u v)

/-- Existence of a finite verified pair of answers at this base. -/
def Certificate (point uniform : Bool) :=
  ∃ M, ∃ C : Candidate b M, ∃ L, C.convergence hb g L = some (point,uniform)

theorem from_machine (A : DigitMachine b N (labels u v)) :
    ∃ L point uniform, (candidate A).convergence hb g L = some (point,uniform) :=
  ((candidate A).convergence_complete hb g).mpr ⟨candidate_leading A hb,candidate_reads A hb⟩

theorem certificate_iff : Certificate hb g point uniform ↔
    Automatic b (labels u v) ∧ (point=true ↔ Pointwise u v) ∧
      (uniform=true ↔ ∃ c, PaperBound u v c) := by
  constructor
  · rintro ⟨M,C,L,ok⟩
    exact ⟨automatic_of_certificate hb g ((C.convergence_iff hb g).mp ok).1,
      C.convergence_sound hb g ok⟩
  rintro ⟨⟨N,⟨A⟩⟩,pw,bound⟩
  obtain ⟨L,p,w,ok⟩ := from_machine hb g A
  obtain ⟨pa,wa⟩ := (candidate A).convergence_sound hb g ok
  have ep : p=point := Bool.eq_iff_iff.mpr (pa.trans pw.symm)
  have ew : w=uniform := Bool.eq_iff_iff.mpr (wa.trans bound.symm)
  exact ⟨N+1,candidate A,L,by rwa [ep,ew] at ok⟩

private theorem point_of_uniform (g : Star u v) (h : ∃ c, PaperBound u v c) : Pointwise u v := by
  obtain ⟨c,cap⟩ := h
  exact (Stars.pointwise_iff_tests g).mpr (Stars.uniform_needs_five g cap)

/-- A verified pointwise failure never coexists with a common bound. -/
theorem impossible_certificate : ¬ Certificate hb g false true := by
  intro proof
  obtain ⟨_,p,w⟩ := (certificate_iff hb g).mp proof
  exact Bool.false_ne_true (p.mpr (point_of_uniform g (w.mp rfl)))

theorem permanent_certificate : Certificate hb g false false ↔
    ¬ Pointwise u v ∧ ∃ k, b=3^k := by
  rw [certificate_iff hb g]
  constructor
  · rintro ⟨out,p,_⟩
    have no := fun h => Bool.false_ne_true (p.mpr h)
    exact ⟨no,(star_automatic g no hb).mp out⟩
  rintro ⟨no,power⟩
  exact ⟨(star_automatic g no hb).mpr power,iff_of_false Bool.false_ne_true no,
    iff_of_false Bool.false_ne_true (fun h => no (point_of_uniform g h))⟩

theorem unbounded_delay_certificate : Certificate hb g true false ↔
    Automatic b (weight u v) ∧ ¬ ∃ c, PaperBound u v c := by
  rw [certificate_iff hb g,WeightPrefix.automatic_iff g hb]
  simp [and_assoc]

theorem uniform_certificate : Certificate hb g true true ↔
    Automatic b (labels u v) ∧ ∃ c, PaperBound u v c := by
  rw [certificate_iff hb g]
  exact ⟨fun h => ⟨h.1,h.2.2.mp rfl⟩,fun h =>
    ⟨h.1,iff_of_true rfl (point_of_uniform g h.2),iff_of_true rfl h.2⟩⟩

theorem bit_certificate {m : Nat} (hm : 1 < m) :
    (∃ w, Certificate hb g true w) ↔
      Automatic b (fun n => WeightColour.indicator m 0 (weight u v n)) := by
  rw [divisibility_iff g hb hm]
  constructor
  · rintro ⟨w,ok⟩
    obtain ⟨out,p,_⟩ := (certificate_iff hb g).mp ok
    exact ⟨out,p.mp rfl⟩
  rintro ⟨⟨_,⟨A⟩⟩,pw⟩
  obtain ⟨L,p,w,ok⟩ := from_machine hb g A
  have eq := ((candidate A).convergence_sound hb g ok).1.mpr pw
  exact ⟨w,_,candidate A,L,by rwa [eq] at ok⟩

theorem machine_cutoff (hb : 1 < b) (g : Star u v) (A : DigitMachine b N (labels u v)) :
    Pointwise u v ↔ ∃ n, b^(5*(N+1)) ≤ n ∧ 5 ∣ n ∧ value u v n=0 := by
  obtain ⟨_,_,_,ok⟩ := from_machine hb g A
  exact ((candidate A).convergence_sound hb g ok).1.symm.trans
    ((candidate A).center_cutoff hb g ok)

end IMark.Long.OffsetGrid.WeightPrefix
