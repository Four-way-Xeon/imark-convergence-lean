import IMark.Research.WaitReport
import IMark.Research.WaitSync

/-!
# Sharp waits for finite subtraction and exact division games

The input machine supplies the true division lists. No assumptions
on the transition table other than correctness and the base are
needed. The actual stars have not been provided with such a machine.
-/

namespace IMark.Driven.Joint

variable {b N : Nat} (A : Source b N) (R : Rules) (hb : 1<b)
  {M : Report} {F : Nat → Nat} {c : Nat}

theorem graph (read : A.Reads hb R.inputs) (exactWait : R.ExactWait F) :
    (leastReader A R hb).Reads (fun a c => F a=c) := by
  intro w
  rw [leastReader_reads A R hb read w]
  exact ⟨fun l => (exactWait _).unique l,fun e => e ▸ exactWait _⟩

/-- None means that at least one start has no finite deadline. -/
def analyze : Option Report :=
  letI := (Sync.catalogue R N).eq
  if A.point R then some (report (leastReader A R hb)) else none

theorem no_report (read : A.Reads hb R.inputs) :
    analyze A R hb=none ↔ ¬R.Pointwise := by
  simp only [analyze,← A.point_iff R hb read]
  split <;> simp_all

theorem analyze_spec (read : A.Reads hb R.inputs) (out : analyze A R hb=some M) :
    ∃ F, R.ExactWait F ∧ Synchronized b F ∧ M.Valid b F := by
  unfold analyze at out
  split at out <;> try contradiction
  rename_i yes
  have pw := (A.point_iff R hb read).mp yes
  obtain ⟨F,w⟩ := R.pointwise_iff_exact.mp pw
  cases out
  letI := (Sync.catalogue R N).eq
  exact ⟨F,w,w.synchronized (leastWait_regular A R hb read),
    report_valid hb (graph A R hb read w) w.one⟩

theorem report_iff (read : A.Reads hb R.inputs) :
    (∃ M, analyze A R hb=some M) ↔ R.Pointwise := by
  rw [← Classical.not_not (a:=R.Pointwise),← no_report A R hb read]
  cases analyze A R hb <;> simp

/-- This projection returns None in both nonuniform cases. The report
itself distinguishes them. -/
def leastBound : Option Nat :=
  match analyze A R hb with
  | none => none
  | some m => if m.upper.p=0 then some m.upper.constants.anywhere.toNat else none

theorem leastBound_spec (read : A.Reads hb R.inputs) (c : Nat) :
    R.PaperBound c ↔ ∃ k, leastBound A R hb=some k ∧ k≤c := by
  unfold leastBound
  cases out : analyze A R hb with
  | none =>
    have bad := (no_report A R hb read).mp out
    refine ⟨fun h => False.elim (bad ?_),?_⟩
    · exact fun a _ _ hf hg => ⟨a+c,fun _ lt => R.tail h hf hg lt⟩
    simp
  | some m =>
    obtain ⟨F,w,_,ok⟩ := analyze_spec A R hb read out
    rw [ok.exact_bound w]
    by_cases h : m.upper.p=0 <;> simp [h]

theorem leastBound_iff (read : A.Reads hb R.inputs) :
    leastBound A R hb=some c ↔ R.PaperBound c ∧ ∀ d, R.PaperBound d → c≤d := by
  constructor
  · intro out
    refine ⟨(leastBound_spec A R hb read c).mpr ⟨c,out,Nat.le_refl _⟩,?_⟩
    intro d h
    obtain ⟨k,e,le⟩ := (leastBound_spec A R hb read d).mp h
    rw [out] at e
    cases e
    exact le
  rintro ⟨ok,all⟩
  obtain ⟨k,e,le⟩ := (leastBound_spec A R hb read c).mp ok
  have lt := all k ((leastBound_spec A R hb read k).mpr ⟨k,e,Nat.le_refl _⟩)
  rwa [Nat.le_antisymm lt le]

end IMark.Driven.Joint
