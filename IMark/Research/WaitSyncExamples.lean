import IMark.Research.WaitSyncWitness
import IMark.Research.ComplexityDriverExamples

/-!
# Exact outcomes for two small games

For Sopena's subtract-one / divide-by-two game a certified width-four
block suffices, and the exact wait at start 4 certifies sharpness.
Ordinary subtract-one instead has just one finite start. All concrete
Boolean checks here are reduced by the Lean kernel.
-/

namespace IMark.Driven.Joint

/-- Positive starts need one fewer update than the general 2P
alignment bound that also covers an interval beginning at zero. -/
theorem aligned_positive {P n : Nat} (hp : 0 < P) (hn : 0 < n) :
    ∃ z, 0 < z ∧ n ≤ P*z ∧ P*z+P ≤ n+(2*P-1) := by
  refine ⟨(n-1)/P+1,Nat.succ_pos _,?_,?_⟩ <;>
    have div := Nat.div_add_mod (n-1) P <;>
    have rem := Nat.mod_lt (n-1) hp <;>
    rw [Nat.mul_succ] <;> omega

theorem aligned_bound {b N k : Nat} (A : Source b N) (R : Rules) (hb : 1 < b)
    (read : A.Reads hb R.inputs) (ok : (A.driver R).checkAt k = true) :
    R.PaperBound (max R.w (2*b^k-1)) := by
  apply R.bound_of_reset
  intro n hn
  obtain ⟨z,hz,lo,hi⟩ := aligned_positive (P := b^k) (Nat.pow_pos (by omega))
    (Nat.lt_of_lt_of_le R.positive hn)
  let T := A.driver R
  have h := (T.checkAt_iff k).mp ok _ (T.A.reachable hb hz)
  rw [T.meaning hb (A.reads_update R hb read) hz] at h
  exact reset_inside ((Endo.rank_one _).mp h) lo hi

namespace Demo

open IMark.Driven.Examples

def unitSource := unitValues.source binary unitGame 11

theorem unitReads : unitSource.Reads binary unitGame.inputs :=
  unitValues.reads binary unitGame (Bool.and_eq_true_iff.mp unit_test).1

theorem seven : unitGame.PaperBound 7 :=
  aligned_bound unitSource unitGame binary unitReads (k := 2) (Bool.and_eq_true_iff.mp unit_test).2

theorem tight : unitGame.LeastWait 4 7 :=
  (checkLeast_iff unitSource unitGame binary unitReads 4 7).mp (by decide +kernel)

/-- The least uniform bound under the paper's legal-seed convention. -/
theorem unit_exact (c : Nat) : unitGame.PaperBound c ↔ 7 ≤ c := by
  constructor
  · intro h
    exact tight.2 _ ⟨h.1,h.2 4⟩
  intro le
  exact ⟨Nat.le_trans seven.1 le,fun a =>
    (Rules.Waits.later (show unitGame.Waits a 7 from ⟨seven.1,seven.2 a⟩) le).2⟩

theorem unit_small : waitAt unitSource unitGame binary 0 = some 1 :=
  (waitAt_some_iff unitSource unitGame binary unitReads 0 1).mpr
    ((checkLeast_iff unitSource unitGame binary unitReads 0 1).mp (by decide +kernel))

def altSource := parity.source binary alternating 2

theorem altReads : altSource.Reads binary alternating.inputs :=
  parity.reads binary alternating (by decide +kernel)

theorem first_bad : firstFailure altSource alternating binary = some 1 := by decide +kernel

theorem only_zero (a : Nat) : (∃ c, alternating.Waits a c) ↔ a = 0 := by
  rw [firstFailure_spec altSource alternating binary altReads first_bad]
  omega

theorem alt_zero : waitAt altSource alternating binary 0 = some 1 := by decide +kernel

theorem alt_seed : badSeed altSource alternating binary 1 = some ⟨1,by decide⟩ := by decide +kernel

theorem alt_forever (a : Nat) : alternating.Persistent a ↔ 1 ≤ a :=
  firstFailure_persistent_iff altSource alternating binary altReads first_bad a

end Demo

end IMark.Driven.Joint
