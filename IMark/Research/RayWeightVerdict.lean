import IMark.Research.RayInfinite
import IMark.Research.RayWeightBit

/-!
# A pointwise and uniform verdict from one proposed outcome machine

The existing outcome verifier and synchronization test determine the
uniform question. A second test on only 5M states determines the pointwise
question for the same verified M-state machine. This extra test never
computes a heap at the exponential bound that it certifies.

The first component of a successful verdict also tells whether all
projection weights are bounded and whether any one fixed divisibility
bit is automatic in the candidate's base.
-/

namespace IMark.Driven.Candidate

open Long Long.Complexity Long.Rank Long.RayAutomatic
open Long.OffsetGrid Long.OffsetGrid.WeightPrefix

variable {b M L u v m : Nat} {point uniform : Bool}

private def pairState (s : Fin M) (n : Nat) : Fin (5*M) :=
  ⟨n%5+5*s.val,pair_lt (Nat.mod_lt n (by decide : 0 < 5)) s.isLt⟩

private def part (q : Fin (5*M)) : Fin M := ⟨q.val/5,by omega⟩

private theorem part_pair (s : Fin M) (n : Nat) : part (pairState s n) = s := by
  apply Fin.ext
  change (n%5+5*s.val)/5=s.val
  omega

private theorem residue_pair (s : Fin M) (n : Nat) : (pairState s n).val%5 = n%5 := by
  change (n%5+5*s.val)%5=n%5
  omega

variable (C : Candidate b M) (hb : 1 < b)

/-- Run the candidate and a remainder modulo five in parallel. -/
def centerMachine : Gaps.Machine b (5*M) where
  first d := pairState (C.run hb d.val) d.val
  step q d := pairState (C.step (part q) d) (b*(q.val%5)+d.val)
  final q := decide (q.val%5=0 ∧ C.label (part q)=0)

private theorem run_pair (lead : C.Leading hb) (n : Nat) :
    (C.centerMachine hb).run hb n = pairState (C.run hb n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases little : n < b
    · exact (C.centerMachine hb).initial hb ⟨n,little⟩
    let d : Fin b := ⟨n%b,Nat.mod_lt _ (by omega)⟩
    have pos : 0 < n/b := Nat.div_pos (by omega) (by omega)
    have e : b*(n/b)+d.val = n := Nat.div_add_mod n b
    have left := (C.centerMachine hb).advance hb pos d
    rw [e,ih _ (Nat.div_lt_self (by omega) hb)] at left
    rw [left]
    change pairState (C.step (part (pairState (C.run hb (n/b)) (n/b))) d)
      (b*((pairState (C.run hb (n/b)) (n/b)).val%5)+d.val) = _
    rw [part_pair,residue_pair,← C.advance hb lead,e]
    apply Fin.ext
    simp only [pairState]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod,e]

def centerBit (u v n : Nat) := decide (5 ∣ n ∧ Long.value u v n = 0)

theorem center_reads (g : Star u v) (valid : C.zeroVerdict hb g L = some uniform) :
    (C.centerMachine hb).Reads hb (centerBit u v) := by
  obtain ⟨lead,out⟩ := (C.zero_conclusive hb g).mp ⟨L,uniform,valid⟩
  intro n _
  rw [Gaps.Machine.output,C.run_pair hb lead]
  apply Bool.eq_iff_iff.mpr
  simp only [centerBit,centerMachine,part_pair,residue_pair,decide_eq_true_eq,
    Nat.dvd_iff_mod_eq_zero,← out n]
  rfl

/-- The first bit means pointwise convergence, the second a common
bound for all starts. Rejected certificates produce no verdict. -/
def convergence (g : Star u v) (L : Nat) : Option (Bool × Bool) :=
  (C.zeroVerdict hb g L).map (fun w => ((C.centerMachine hb).infiniteTest,w))

variable (g : Star u v)

theorem convergence_iff : C.convergence hb g L = some (point,uniform) ↔
    C.zeroVerdict hb g L = some uniform ∧ (C.centerMachine hb).infiniteTest = point := by
  unfold convergence
  cases C.zeroVerdict hb g L <;> simp [and_comm]

theorem convergence_sound (ok : C.convergence hb g L = some (point,uniform)) :
    (point=true ↔ Pointwise u v) ∧ (uniform=true ↔ ∃ c, Long.PaperBound u v c) := by
  obtain ⟨valid,eq⟩ := (C.convergence_iff hb g).mp ok
  refine ⟨?_,C.zero_sound hb g valid⟩
  rw [← eq,(C.centerMachine hb).infiniteTest_sound hb (C.center_reads hb g valid),
    Stars.pointwise_iff_five g]
  simp only [centerBit,decide_eq_true_eq]

/-- If pointwise convergence fails, no heap at or beyond b^(5M) can be
a losing multiple of five. The finite graph test uses 5M rounds each of
the two vector updates regardless of the size of that heap. -/
theorem center_cutoff (ok : C.convergence hb g L = some (point,uniform)) :
    point=true ↔ ∃ n, b^(5*M) ≤ n ∧ 5 ∣ n ∧ Long.value u v n = 0 := by
  obtain ⟨valid,eq⟩ := (C.convergence_iff hb g).mp ok
  rw [← eq,(C.centerMachine hb).cutoff_test hb (C.center_reads hb g valid)]
  simp only [centerBit,decide_eq_true_eq]

theorem weight_verdict (ok : C.convergence hb g L = some (point,uniform)) :
    (point=true ↔ ∃ K, ∀ n, weight u v n ≤ K) ∧
    (point=true ↔ Automatic b (weight u v)) ∧
    (∀ m, 1 < m → (point=true ↔ Automatic b (fun n => WeightColour.indicator m 0
      (weight u v n)))) := by
  have pw := (C.convergence_sound hb g ok).1
  have out := automatic_of_certificate hb g ((C.convergence_iff hb g).mp ok).1
  have auto : point=true ↔ Automatic b (weight u v) := by
    rw [WeightPrefix.automatic_iff g hb]
    exact ⟨fun yes => ⟨out,pw.mp yes⟩,fun h => pw.mpr h.2⟩
  refine ⟨⟨?_,fun cap => pw.mpr (pointwise_of_cap g cap)⟩,auto,?_⟩
  · intro yes
    exact bounded_of_residue g hb (by decide : 1 < 2) (transform (auto.mp yes) (·%2))
  intro m hm
  exact auto.trans (single_bit_iff g hb hm (.inl rfl)).symm

theorem convergence_complete :
    (∃ L point uniform, C.convergence hb g L = some (point,uniform)) ↔
      C.Leading hb ∧ ∀ n, C.val hb n = 0 ↔ Long.value u v n = 0 := by
  rw [← C.zero_conclusive hb g]
  constructor
  · rintro ⟨L,p,w,ok⟩
    exact ⟨L,w,((C.convergence_iff hb g).mp ok).1⟩
  rintro ⟨L,w,ok⟩
  exact ⟨L,_,w,(C.convergence_iff hb g).mpr ⟨ok,rfl⟩⟩

end IMark.Driven.Candidate
