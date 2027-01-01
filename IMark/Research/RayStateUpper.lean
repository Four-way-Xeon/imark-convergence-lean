import IMark.Research.RayStateCorrection

/-!
# The upper state bound for the two input conventions

At cutoff X=(b²c)^k the finite correction costs O_b((k+1)^4) extra
states. The elementary inequality (k+1)^4 ≤ 256·2^k absorbs this term
into the O_b((bc)^k) bound including small k.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank Complexity

variable {u v b c k X A N D d C L n : Nat}

def Solves (u v b A X N : Nat) :=
  ∃ F : Nat → Nat, Nonempty (DigitMachine b N F) ∧
    ∀ m, 0 < m → A*m < X → F (A*m)=value u v (5*m)

theorem Solves.shorten {Y : Nat} (h : Solves u v b A X N) (le : Y ≤ X) :
    Solves u v b A Y N := by
  obtain ⟨F,M,good⟩ := h
  exact ⟨F,M,fun m p cap => good m p (Nat.lt_of_lt_of_le cap le)⟩

theorem fourth (hd : 1 < d) (k : Nat) : (k+1)^4 ≤ 256*d^k := by
  have lo : k/4 < d^(k/4) := Nat.lt_pow_self hd
  have bound := Nat.pow_le_pow_left (by omega : k+1 ≤ 4*d^(k/4)) 4
  rw [Nat.mul_pow,← Nat.pow_mul] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem cube (L C : Nat) :
    2+L*(L*(C*(L+1))) ≤ (C+2)*(L+3)^3 := by
  let t := L+3
  have lt : L ≤ t := by unfold t;omega
  have small : L+1 ≤ t := by unfold t;omega
  have le := Nat.mul_le_mul lt (Nat.mul_le_mul lt (Nat.mul_le_mul_left C small))
  have e : t*(t*(C*t))=C*t^3 := by rw [Nat.pow_succ,Nat.pow_two];ac_rfl
  rw [e] at le
  have pos : 0 < t^3 := Nat.pow_pos (by omega)
  change _ ≤ (C+2)*t^3
  rw [Nat.add_mul]
  omega

private theorem extra (hd : 1 < d) (cap : n ≤ 2+D*k*(D*k*(C*(D*k+1)))) :
    n*(D*k+3) ≤ ((C+2)*(D+3)^4*256)*d^k := by
  have low := Nat.mul_le_mul_right (D*k+3) (Nat.le_trans cap (cube _ _))
  rw [Nat.mul_assoc,← Nat.pow_succ] at low
  have u : D*k+3 ≤ (D+3)*(k+1) := by rw [Nat.mul_succ,Nat.add_mul];omega
  have a := Nat.pow_le_pow_left u 4
  rw [Nat.mul_pow] at a
  have e := Nat.le_trans a (Nat.mul_le_mul_left _ (fourth hd k))
  apply Nat.le_trans low
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

/-- A prediction machine for all positive centres up to the indicated
cutoff. When A=1 the input is the index, and when A=5 the heap itself. -/
theorem upper (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b) (h : Split b c) :
    ∃ C : Nat, ∀ k A, A=1 ∨ A=5 →
      ∃ N, N ≤ C*(b*c)^k ∧ Solves u v b A ((b^2*c)^k) N := by
  obtain ⟨C,bound⟩ := correction_cost g fail
  let D := b^2*c
  let E := (C+2)*(D+3)^4*256
  have hd : 1 < b*c := Nat.lt_of_lt_of_le hb (Nat.le_mul_of_pos_right _ (h.positive hb))
  refine ⟨32+E,?_⟩
  intro k A pick
  have short : D^k ≤ 2^(D*k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) k
  let N := 31*(b*c)^k+(hits u v A (D^k)).length*(D*k+3)+1
  refine ⟨N,?_,corrected u v A (D^k),corrected_machine h hb pick u v k,
    fun _ pos cap => correct pick pos cap⟩
  have le : (hits u v A (D^k)).length*(D*k+3) ≤ E*(b*c)^k :=
    extra hd (bound A _ _ short)
  have pos : 0 < (b*c)^k := Nat.pow_pos (by omega)
  unfold N
  rw [Nat.add_mul]
  omega

end IMark.Long.OffsetGrid.StateCost
