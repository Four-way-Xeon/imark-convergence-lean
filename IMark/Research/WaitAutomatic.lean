import IMark.Research.ComplexityAutomatic
import IMark.Research.WaitSync

/-!
# From automatic Grundy values to synchronized exact waits

The positive-integer machine may ignore zero and leading zeroes. One
extra state records the empty or all-zero prefix. The resulting machine
is a correct candidate for the finite verifier, whose division lists
feed the existing simultaneous reader for least legal deadlines.
-/

namespace IMark.Driven.Joint

open IMark.Long.Complexity

variable {b N : Nat} {f F : Nat → Nat} {R : Rules}

namespace AutomaticSource

variable (M : DigitMachine b N f)

/-- Reserve state zero for the empty prefix and shift original states
up by one. -/
def image (n : Nat) : Fin (N+1) :=
  if n=0 then 0 else (M.state n).succ

def candidate : Candidate b (N+1) where
  start := 0
  step q d := Fin.cases (image M d.val) (fun i => (M.step i d).succ) q
  label q := Fin.cases (f 0) M.read q

theorem leading (hb : 1 < b) : (candidate M).Leading hb := by
  simp [Candidate.Leading,candidate,image]

theorem step (hb : 1 < b) (n : Nat) (d : Fin b) :
    (candidate M).step (image M n) d = image M (b*n+d.val) := by
  by_cases hn : n=0
  · subst n
    simp [candidate,image]
  have pos : 0 < n := by omega
  have ne : b*n+d.val ≠ 0 := by have := Nat.mul_pos (by omega : 0 < b) pos; omega
  simp only [candidate,image,ite_eq_right hn,ite_eq_right ne,Fin.cases_succ,M.update n pos d]

theorem run (hb : 1 < b) (n : Nat) : (candidate M).run hb n=image M n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      rw [Candidate.run,ite_eq_left rfl]
      rfl
    rw [Candidate.run,ite_eq_right hn,ih _ (Nat.div_lt_self (by omega) hb),step M hb]
    exact congrArg (image M) (Nat.div_add_mod n b)

theorem correct (hb : 1 < b) : (candidate M).val hb=f := by
  funext n
  rw [Candidate.val,run M hb]
  by_cases hn : n=0
  · subst n
    simp [candidate,image]
  simp only [candidate,image,ite_eq_right hn,Fin.cases_succ]
  exact (M.correct n (by omega)).symm

/-- With a value machine supplied explicitly this yields a concrete,
possibly very large, state count for the division source. -/
def source (hb : 1 < b) (R : Rules) (D : DigitMachine b N R.value) :
    Source b (b^Candidate.count (N+1) R+1) :=
  (candidate D).source hb R (b^Candidate.count (N+1) R)

theorem reads (hb : 1 < b) (R : Rules) (D : DigitMachine b N R.value) :
    (source hb R D).Reads hb R.inputs :=
  (candidate D).reads hb R
    (((candidate D).verify_iff hb R (Nat.le_succ _)).mpr ⟨leading D hb,correct D hb⟩)

end AutomaticSource

theorem source_of_automatic (hb : 1 < b) (aut : Automatic b R.value) :
    ∃ N, ∃ A : Source b N, A.Reads hb R.inputs := by
  obtain ⟨N,⟨M⟩⟩ := aut
  exact ⟨_,AutomaticSource.source hb R M,AutomaticSource.reads hb R M⟩

/-- The relation can be recognized even if some starts never settle. -/
theorem leastWait_of_automatic (hb : 1 < b) (aut : Automatic b R.value) :
    Regular b R.LeastWait := by
  obtain ⟨_,A,read⟩ := source_of_automatic hb aut
  exact leastWait_regular A R hb read

theorem wait_of_automatic (hb : 1 < b) (aut : Automatic b R.value) (ex : R.ExactWait F) :
    Synchronized b F :=
  ex.synchronized (leastWait_of_automatic hb aut)

end IMark.Driven.Joint
