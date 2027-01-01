import IMark.Research.PulseMergeInputs

/-!
# Certifying a local reset for one congruence class

Take any failing history. Use its actual values to interpret every
clause, including a marker for each discrepancy in the final window.
An accepted derivation of the empty clause rules out such a history
for all nonnegative values of the free affine parameter.
-/

namespace IMark.Long.Pulse.Sixth.Merge

open ResidueHits

namespace Case

variable (s : Case) {a k i j r : Nat} {f : Nat → Nat} {c : Clause}

def sample (s : Case) (i : Nat) : Option Clause :=
  if i<s.len then some [⟨s.real (s.base+6*i),s.loss⟩] else none

def finalCheck (s : Case) (r : Nat) : Option Clause :=
  if r=0 then some ((List.range s.v).map fun j => ⟨diff (s.last+j),true⟩)
  else
    let i := s.last+(r-1)/2
    if i<10000 then
      let b := r%2 == 1
      some [⟨diff i,false⟩,⟨s.real i,b⟩,⟨guess i,b⟩]
    else none

def actual (s : Case) (r : Nat) : Option Clause :=
  match LaneGrid.Check.standard s.game (point (r/8)) (r%8) with
  | none => none
  | some c => if ∀ l ∈ c, 0<l.p.a then some c else none

def input (s : Case) (r : Nat) : Option Clause :=
  if r%8=1 then s.sample (r/8)
  else if r%8=7 then s.finalCheck (r/8)
  else if r/8<10000000 then s.play (r/8) (r%8)
  else s.actual r

private theorem real_input (valid : s.Valid) (he : s.actual r=some c) :
    UnitProof.Holds (s.eval k f) c := by
  unfold actual at he
  split at he
  · contradiction
  rename_i source
  split at he <;> try contradiction
  rename_i good
  cases he
  have g : Rank.Star s.game.u s.game.v := by
    have := valid.1
    unfold game Rank.Star v
    simp only
    omega
  obtain ⟨l,mem,h⟩ := LaneGrid.Check.standard_sound (k:=k) g source
  refine ⟨l,mem,?_⟩
  unfold LaneGrid.Check.truth at h
  unfold eval atom
  rw [ite_eq_left (good _ mem)]
  exact h

private theorem sample_input (valid : s.Valid) (run : Run s.u (s.index k) s.len s.loss)
    (he : s.sample i=some c) : UnitProof.Holds (s.eval k f) c := by
  unfold sample at he
  split at he <;> try contradiction
  rename_i hi
  cases he
  have e := run i hi
  have eq : s.top k (s.base+6*i)=6*(s.index k+i)+5 := by
    have := s.origin k
    unfold top start at *
    rw [Nat.mul_add]
    omega
  have iff : s.atom k f (s.real (s.base+6*i)) ↔ s.loss=true := by
    rw [s.read_real valid,eq]
    exact e
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change if s.loss then s.atom k f (s.real (s.base+6*i)) else ¬s.atom k f (s.real (s.base+6*i))
  split
  · exact iff.mpr (by assumption)
  exact fun l => by apply ‹¬s.loss=true›;exact iff.mp l

private theorem mark (valid : s.Valid) (hi : i<10000) (b : Bool) :
    UnitProof.Holds (s.eval k f) [⟨diff i,false⟩,⟨s.real i,b⟩,⟨guess i,b⟩] := by
  by_cases h : s.atom k f (diff i)
  · have e := (s.read_diff i).mp h
    unfold Mismatch at e
    cases b
    · by_cases z : s.atom k f (s.real i)
      · refine ⟨⟨guess i,false⟩,by simp,?_⟩
        exact fun p => e (iff_of_true ((s.read_guess hi).mp p) ((s.read_real valid).mp z))
      exact ⟨⟨s.real i,false⟩,by simp,z⟩
    · by_cases z : s.atom k f (s.real i)
      · exact ⟨⟨s.real i,true⟩,by simp,z⟩
      refine ⟨⟨guess i,true⟩,by simp,?_⟩
      change s.atom k f (guess i)
      apply Classical.byContradiction
      intro p
      exact e (iff_of_false (fun y => p ((s.read_guess hi).mpr y))
        (fun y => z ((s.read_real valid).mpr y)))
  exact ⟨⟨diff i,false⟩,by simp,h⟩

private theorem last_input (valid : s.Valid)
    (bad : ∃ j, j<s.v ∧ s.Mismatch k f (s.last+j))
    (he : s.finalCheck r=some c) : UnitProof.Holds (s.eval k f) c := by
  unfold finalCheck at he
  split at he
  · cases he
    obtain ⟨j,hj,why⟩ := bad
    exact ⟨⟨diff (s.last+j),true⟩,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,
      (s.read_diff _).mpr why⟩
  dsimp only at he
  split at he <;> try contradiction
  cases he
  exact s.mark valid (by assumption) _

theorem apply_inputs (valid : s.Valid)
    (close : ∀ k f, (∀ r c, s.input r=some c → UnitProof.Holds (s.eval k f) c) → False) :
    s.Pass := by
  intro k run
  rintro ⟨a,f,hf,ready,bad⟩
  have inputs (r : Nat) (c : Clause) (he : s.input r=some c) :
      UnitProof.Holds (s.eval k f) c := by
    unfold input at he
    split at he
    · exact s.sample_input valid run he
    split at he
    · exact s.last_input valid bad he
    split at he
    · exact s.play_sound valid hf ready he
    exact s.real_input valid he
  exact close k f inputs

theorem sound (valid : s.Valid) {data : List Step} (check : UnitProof.check s.input data=true) :
    s.Pass := by
  apply s.apply_inputs valid
  intro k f inputs
  exact UnitProof.sound inputs (by
    intro l
    unfold eval Literal.flip
    cases e : l.positive <;> simp) check

end Case

end IMark.Long.Pulse.Sixth.Merge
