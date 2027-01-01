import IMark.Research.SmoothLinear
import IMark.Research.SmoothJoint
import IMark.Research.Neighbours23Samples

/-!
# Linear recurrence of every sampled outcome word

Assume arbitrarily deep right patches and a finite automaton for zeros.
For each T > 0 the sampled sequence on T,2T,3T,... is linearly recurrent.
The constant may depend on T and the machine, but not on the positions
or lengths of blocks. Its aperiodicity then bounds repetitions for every
shift, including shifts divisible by six.
-/

namespace IMark.Long.Neighbours23

open Complexity SmoothPrefix

variable {b N T : Nat} {f : Nat → Nat}

theorem Deep.many_samples (deep : Deep true) (ht : 0 < T) :
    Many (sample T) := by
  intro B hb W D A
  obtain ⟨x,hx,⟨n,rfl⟩,_,c⟩ := deep.multiples true (Nat.mul_pos ht hb) (T*B*A) D (T*W)
  refine ⟨n,Nat.lt_of_mul_lt_mul_left hx,?_⟩
  intro i j hi hj t pt lt
  have e := c i j hi hj _ (Nat.mul_pos ht pt) (Nat.mul_lt_mul_of_pos_left lt ht)
  unfold sample
  rw [Nat.mul_add,show T*(B*(2^i*3^j*n)) = GrowthSquare.place (T*B*n) i j
    by unfold GrowthSquare.place; ac_rfl]
  simpa only [Nat.zero_add] using e

theorem Deep.sampled_linear (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) (ht : 0 < T) :
    Linear (sample T) := by
  obtain ⟨C,recog⟩ := joint_code M hb T
  apply C.linear hb _ (deep.many_samples ht)
  intro x y hx hy same
  have e := recog x y hx hy same T ht (Nat.le_refl _) 0 0 (by simp)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at e
  unfold sample
  rw [reads,reads,e]

theorem Deep.linear (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) :
    Linear Z := by
  have eq : sample 1 = Z := by funext n; simp [sample]
  rw [← eq]
  exact deep.sampled_linear M reads hb (by decide)

/-- In the word sampled on multiples of T, every comparison with its
shift by p fails within C*p positions, uniformly in the starting point. -/
theorem Deep.sampled_mismatch (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) (ht : 0 < T) :
    ∃ C, 0 < C ∧ ∀ p, 0 < p → ∀ A, ∃ t, A < t ∧ t ≤ A+C*p ∧
      ¬ (Z (T*t) ↔ Z (T*(t+p))) :=
  (deep.sampled_linear M reads hb ht).mismatch (fun _ hp => deep.sampled_aperiodic ht hp 0)

end IMark.Long.Neighbours23
