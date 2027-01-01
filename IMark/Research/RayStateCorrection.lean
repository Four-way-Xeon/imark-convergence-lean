import IMark.Research.RayStateForecast

/-!
# Correcting every exceptional centre in a finite prefix

Under pointwise failure the comparison word is wrong only O(log^3 X)
times in the first X centres. The finite patch adds O(log^4 X) states.
We handle either input convention, reading m or reading the heap 5m.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthBits GrowthParity GrowthCost Density Complexity Rank

variable {u v b c A a n m X k C : Nat}

def badList (u v a : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if error u v a=1 then a :: badList u v (a+1) n else badList u v (a+1) n

theorem mem_bad : m ∈ badList u v a n ↔ a ≤ m ∧ m < a+n ∧ error u v m=1 := by
  induction n generalizing a with
  | zero => simp [badList]
            omega
  | succ n ih =>
    rw [badList]
    split
    · rw [List.mem_cons,ih]
      by_cases e : m=a
      · subst m;simp [*]
      omega
    rw [ih]
    by_cases e : m=a
    · subst m;omega
    omega

theorem bad_count (u v a n : Nat) : (badList u v a n).length=total (error u v) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have cap := error_le u v a
    rw [badList,total]
    split
    · rw [List.length_cons,ih];omega
    rw [ih];omega

def hits (u v A X : Nat) := (badList u v 1 X).map (fun m => A*m)

def corrected (u v A X n : Nat) :=
  if n ∈ hits u v A X then value u v (5*(n/A)) else forecast X n

theorem correct (pick : A=1 ∨ A=5) (pos : 0 < m) (cap : A*m < X) :
    corrected u v A X (A*m)=value u v (5*m) := by
  have pa : 0 < A := by omega
  have near := Nat.le_mul_of_pos_left m pa
  unfold corrected
  split
  · rw [Nat.mul_div_cancel_left _ pa]
  next missed =>
    have good : error u v m ≠ 1 := by
      intro bad
      exact missed (List.mem_map.mpr ⟨m,mem_bad.mpr ⟨pos,by omega,bad⟩,rfl⟩)
    rw [forecast,ite_eq_left cap,odd_unit pa (by omega) (by omega) pos,exact_of_no_error good]

theorem correction_cost (g : Star u v) (fail : ¬Pointwise u v) :
    ∃ C, ∀ A k X, X ≤ 2^k → (hits u v A X).length ≤ 2+k*(k*(C*(k+1))) := by
  obtain ⟨C,bound⟩ := local_cost g fail
  refine ⟨C,?_⟩
  intro A k X le
  rw [hits,List.length_map,bad_count]
  exact error_cost g (bound k X le) le 0

theorem corrected_machine (h : Split b c) (hb : 1 < b) (pick : A=1 ∨ A=5) (u v k : Nat) :
    let D := b^2*c
    let X := D^k
    Nonempty (DigitMachine b (31*(b*c)^k+(hits u v A X).length*(D*k+3)+1)
      (corrected u v A X)) := by
  intro D X
  obtain ⟨M⟩ := forecast_machine h hb k
  apply patch hb M (hits u v A X)
  · intro n mem
    obtain ⟨m,hit,rfl⟩ := List.mem_map.mp mem
    have cap := (mem_bad.mp hit).2.1
    have le : X ≤ b^(D*k) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self hb)) k
    have size : 5 < b^3 := Nat.lt_of_lt_of_le (by decide : 5 < 2^3)
      (Nat.pow_le_pow_left hb 3)
    have bound : A*m ≤ 5*b^(D*k) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_add,Nat.mul_comm (b^(D*k))]
    exact Nat.lt_of_le_of_lt bound (Nat.mul_lt_mul_of_pos_right size (Nat.pow_pos (by omega)))
  intro m no
  exact ite_eq_right no

end IMark.Long.OffsetGrid.StateCost
