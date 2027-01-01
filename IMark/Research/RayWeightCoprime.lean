import IMark.Research.RayWeightPower

/-!
# Bases prime to six: exponent 3/2 for the weight obstruction

These inequalities are stated using only integer powers. The constant
in the late-window bound is uniform in the predictor and the coding.
-/

namespace IMark.Long.OffsetGrid.WeightBase

open Rank GrowthWeight Complexity WeightPair

variable {u v b N x J k : Nat} {f F : Nat → Nat}

theorem coprime (h : Nat.Coprime 6 b) : Admits b b :=
  ⟨Nat.dvd_refl _,h.coprime_dvd_left (by decide),h.coprime_dvd_left (by decide)⟩

theorem choose_tests (hb : 1 < b) (pos : 0 < N) :
    ∃ k, N < tests b b k ∧ tests b b k ≤ b^4*N := by
  have h : 1 < b^4 := Nat.one_lt_pow (by decide) hb
  obtain ⟨k,lo,hi⟩ := next_power h pos
  have eq : tests b b k=(b^4)^k := by
    rw [tests,← Nat.pow_two,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc 2 2]
  exact ⟨k,by rw [eq];exact lo,by rw [eq];exact hi⟩

theorem square_cube (b J k : Nat) : ((side b b J k)^2)^2 = ((b^J)^2)^2*(tests b b k)^3 := by
  rw [square,Nat.mul_pow,tests,← Nat.pow_two,← Nat.pow_succ,← Nat.pow_mul (b^(Nat.succ 2)),
    ← Nat.pow_mul (b^2),← Nat.pow_mul b (Nat.succ 2),← Nat.pow_mul b 2]
  rw [show (Nat.succ 2)*(2*k*2)=2*(2*k*3) by omega]

/-- For bases prime to six the square of the weight is bounded by a
constant times N³, even if only a partial column is predicted. -/
theorem column_cube (g : Star u v) (hb : 1 < b) (h : Nat.Coprime 6 b)
    (M : DigitMachine b N F) (sep : f 1 ≠ f 2)
    (reads : ∀ m, m < x → m%5=x%5 → value u v m=1 ∨ value u v m=2 →
      F m=f (value u v m)) :
    (weight u v x)^2 < (400000000*(b*10000000)^2)^2*(b^4*N)^3 := by
  obtain ⟨J,big,near⟩ := next_power hb (by decide : 0 < 10000000)
  obtain ⟨k,lo,hi⟩ := choose_tests hb (show 0 < N by have := (M.state 0).isLt;omega)
  have low := column_lt g hb (coprime h) M sep big (Nat.le_of_lt lo) reads
  have lt := Nat.pow_lt_pow_left low (by decide : 2 ≠ 0)
  rw [threshold,Nat.mul_pow,square_cube,← Nat.mul_assoc,← Nat.mul_pow] at lt
  apply Nat.lt_of_lt_of_le lt
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left near _)) _) (Nat.pow_le_pow_left hi _)

theorem weight_cube (g : Star u v) (hb : 1 < b) (h : Nat.Coprime 6 b)
    (sep : f 1 ≠ f 2) (M : DigitMachine b N (fun m => f (value u v m))) (x : Nat) :
    (weight u v x)^2 < (400000000*(b*10000000)^2)^2*(b^4*N)^3 :=
  column_cube g hb h M sep (fun _ _ _ _ => rfl)

/-- N+1 distinct errors per late window of length O_b(N^(3/2)). -/
theorem frequent_cube (g : Star u v) (fail : ¬Pointwise u v) (hb : 1 < b)
    (h : Nat.Coprime 6 b) (pos : 0 < N) :
    ∃ A D, D^2 ≤ ((b*10000000)^2)^2*(b^4*(2*N))^3 ∧
      ∀ F f : Nat → Nat, DigitMachine b N F → f 1 ≠ f 2 →
      ∀ x, A ≤ x → ∃ errors : List Nat, errors.Nodup ∧ N+1 ≤ errors.length ∧
        ∀ m ∈ errors, x < m ∧ m ≤ x+D+5 ∧ 5 ∣ m ∧
          (value u v m=1 ∨ value u v m=2) ∧ F m ≠ f (value u v m) := by
  obtain ⟨L,last⟩ := (lastCenter_iff g).mpr fail
  obtain ⟨J,big,near⟩ := next_power hb (by decide : 0 < 10000000)
  obtain ⟨k,lo,hi⟩ := choose_tests hb (by omega : 0 < 2*N)
  refine ⟨(2*threshold b b J k+1)*L,(side b b J k)^2,?_,?_⟩
  · rw [square_cube]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left near _) _)
      (Nat.pow_le_pow_left hi _)
  intro F f M sep x late
  obtain ⟨l,unique,many,each⟩ := errors_after g last hb (coprime h) M sep big late
  exact ⟨l,unique,by omega,each⟩

end IMark.Long.OffsetGrid.WeightBase
