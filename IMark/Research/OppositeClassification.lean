import IMark.Research.OppositeSync
import IMark.Research.ThirdAligned
import IMark.Research.ThirdMixed
import IMark.Research.SumLayers

/-!
# Classification at every positive even common order of three

Remove a common factor 3^k with k positive and even. If the
remaining two steps are coprime and neither is divisible by three,
there is a uniform bound precisely when they are odd, agree modulo
four, and their sum is not divisible by nine. No parity assumption
is needed in the hypotheses.
-/

namespace IMark.Long.Opposite

variable {x y k : Nat}

private theorem fourth (even : 2 ∣ k) : 3^k%4 = 1 := by
  obtain ⟨t,rfl⟩ := even
  rw [Nat.pow_mul]
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem necessary (pos : 0 < k) (even : 2 ∣ k) (lt : x < y) (unit : ¬3 ∣ x)
    (bound : ∃ c, PaperBound (3^k*x) (3^k*y) c) :
    x%2 = 1 ∧ y%2 = 1 ∧ y%4 = x%4 ∧ ¬9 ∣ x+y := by
  obtain ⟨c,hc⟩ := bound
  have hp : 0 < 3^k := Nat.pow_pos (by decide)
  have hx : 0 < x := by omega
  have d : 3 ∣ 3^k := Nat.dvd_trans (by decide : 3 ∣ 3^1)
    (Nat.pow_dvd_pow _ pos)
  obtain ⟨ou,ov,e⟩ := ThirdOrbit.necessary (Nat.mul_pos hp hx)
    (Nat.mul_lt_mul_of_pos_left lt hp) (Nat.dvd_mul_right_of_dvd d _)
    (Nat.dvd_mul_right_of_dvd d _) hc
  rw [Nat.mul_mod,ThirdLayers.pow_odd,Nat.one_mul,Nat.mod_mod] at ou ov
  rw [Nat.mul_mod,Nat.mul_mod (3^k) y,fourth even,Nat.one_mul,Nat.one_mul,
    Nat.mod_mod,Nat.mod_mod] at e
  exact ⟨ou,ov,e.symm,fun bad => SumLayers.scaled_eighteen k hx lt (by omega) unit c hc⟩

theorem classification (pos : 0 < k) (even : 2 ∣ k) (lt : x < y)
    (ux : ¬3 ∣ x) (uy : ¬3 ∣ y) (cop : Nat.Coprime x y) :
    (∃ c, PaperBound (3^k*x) (3^k*y) c) ↔
      x%2 = 1 ∧ y%2 = 1 ∧ y%4 = x%4 ∧ ¬9 ∣ x+y := by
  refine ⟨necessary pos even lt ux,?_⟩
  rintro ⟨ox,oy,eq,sum⟩
  by_cases d : x%3 = y%3
  · exact ⟨_,ThirdLayers.family pos lt ox ux (by omega)⟩
  have three : 3 ∣ x+y := by
    have r : x%3=1 ∧ y%3=2 ∨ x%3=2 ∧ y%3=1 := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    rcases r with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> decide
  have six : x+y = 6*((x+y)/6) := by omega
  cases k with
  | zero => omega
  | succ k =>
    have g : Game (3^(k+1)) x y k ((x+y)/6) :=
      ⟨rfl,by omega,by omega,lt,ox,eq,ux,by omega,by omega⟩
    exact g.uniform cop

end IMark.Long.Opposite
