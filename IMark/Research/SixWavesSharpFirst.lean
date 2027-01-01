import IMark.Research.SixWavesSharpShort
import IMark.Research.SixWavesSharpDelay

/-!
# Two initial instances of the exact long delay

At the first instance, z = 36, a separate short binary certificate
proves the last disagreement. At z = 216 we use the general gap lemma.
The upper bounds come from the finite charts in SixWavesSharpShort.
-/

namespace IMark.Long.SixWaves.Sharp.Short
open Sparse Tracks
variable {a : Nat}

private def pref : Window := ⟨0,4096,bits⟩

/-- Align at heap 714, then drop four bits to obtain the gates from 718. -/
private def mask := signals 714 553 pref pref >>> 4

private theorem gates : Gates 3 15 718 549 mask := by
  have h : Gates 3 15 714 553 (signals 714 553 pref pref) :=
    incoming (by decide) (by decide) base base (by decide) (by decide)
  intro i hi
  rw [mask,Nat.testBit_shiftRight,h _ (by omega),show 714+(4+i)=718+i by omega]

private def word := 0x18e38e28e38e38e28e38a38e28e38e38e28e38a38e28e38e38e28e38a38e38e38a38e28e38a38e28a38a38a38e38a38e28e38e38e28e38a38e38a38a38a28e18a1c0007fff

private theorem miss : guess 3 15 718 0 1266 = 0 ∧ value 3 15 1266 ≠ 0 := by
  have seed : ∀ i, i < 15 → (word.testBit (0+i) = true ↔ guess 3 15 718 0 (718+(0+i)) = 0) := by
    have low : ∀ i : Fin 15, word.testBit i.val = true := by decide +kernel
    intro i hi
    rw [guess,ite_eq_right (by omega),Nat.zero_add,low ⟨i,hi⟩]
    simp
  have eq := run_sound (by decide) (by decide) gates
    (show runOK 3 15 549 mask word = true by decide +kernel)
    (guess_legal (by decide) (by decide) (by decide : 15 ≤ 718) (by decide : 0 ≤ 1)).1
    seed (by decide : 548 < 549) (by decide)
  have real : bits.testBit 1266 = true ↔ value 3 15 1266 = 0 := by
    simpa using base 1266 (by decide)
  exact ⟨eq.mp (by decide +kernel),fun z => (by decide +kernel : bits.testBit 1266 ≠ true)
    (real.mpr z)⟩

theorem first (lo : 718 ≤ a) (hi : a ≤ 996) : F a = 1267-a ∧ T a = 1267-a := by
  have f : Legal 3 15 a (guess 3 15 718 0) := by
    have h := legal_later (by decide) (by decide)
      (guess_legal (u := 3) (by decide) (by decide) (by decide : 15 ≤ 718)
        (by decide : 0 ≤ 1)) (a-718)
    rwa [Nat.add_sub_of_le lo] at h
  have bound := (upto996 hi).bound
  have l : 1267-a ≤ T a := by
    apply Nat.le_of_not_gt
    intro too
    exact miss.2 (((local_iff (a := a)).mpr (Nat.le_refl _)
      _ _ f (real_legal (by decide) (by decide) a) 1266 (by omega)).mp miss.1)
  have := outcome_le a
  omega

theorem second (lo : 5038 ≤ a) (hi : a ≤ 7476) : F a = 7747-a ∧ T a = 7747-a :=
  plateau_of_done SixWaves.initial lo (by omega) (upto7476 hi)

end IMark.Long.SixWaves.Sharp.Short
