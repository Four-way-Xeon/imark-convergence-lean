import IMark.Research.OddOrderReduction
import IMark.Research.OddOrderClassification
import IMark.Research.SixWavesClassification

/-!
# Uniform convergence at equal positive orders of three

Take u=3^k*x and v=3^k*y with k positive and neither x nor y
divisible by three. For odd k the exact criterion is that x be odd
and y agree with x modulo 12. The even k criterion allows one
additional branch. Together these give 'classification' below.

For k odd, steps 3^k and 5·3^k have pointwise convergence, while
steps 3^k and 65·3^k allow legal guesses that stay wrong on
an infinite progression. The uniform obstruction therefore does
not classify pointwise convergence on its own.
-/

namespace IMark.Long.OddOrder
variable {k x y u v : Nat}

/-- The nonuniformity is already present at the outcome level. -/
theorem opposite (odd : ¬2 ∣ k) (lt : x<y) (ox : x%2=1) (eq : y%4=x%4)
    (ux : ¬3 ∣ x) (sum : 3 ∣ x+y) (nine : ¬9 ∣ x+y) :
    ¬Uniform (3^k*x) (3^k*y) ∧ ¬∃ c, PaperBound (3^k*x) (3^k*y) c := by
  cases k with
  | zero => omega
  | succ j =>
    have g : Pair (3^(j+1)) x y j := ⟨rfl,by omega,by omega,lt,ox,eq,ux,sum⟩
    exact g.obstruction nine

theorem odd_classification (odd : ¬2 ∣ k) (lt : x<y) (ux : ¬3 ∣ x) (uy : ¬3 ∣ y) :
    (∃ c, PaperBound (3^k*x) (3^k*y) c) ↔ x%2=1 ∧ y%12=x%12 := by
  have pos : 0<k := by omega
  constructor
  · rintro ⟨c,hc⟩
    have hp : 0<3^k := Nat.pow_pos (by decide)
    have hx : 0<x := by omega
    have d : 3 ∣ 3^k := Nat.dvd_trans (by decide : 3 ∣ 3^1) (Nat.pow_dvd_pow _ pos)
    obtain ⟨a,b,e⟩ := ThirdOrbit.necessary (Nat.mul_pos hp hx)
      (Nat.mul_lt_mul_of_pos_left lt hp) (Nat.dvd_mul_right_of_dvd d _)
      (Nat.dvd_mul_right_of_dvd d _) hc
    rw [Nat.mul_mod,ThirdLayers.pow_odd,Nat.one_mul,Nat.mod_mod] at a b
    have same : y%4=x%4 := by
      have o := ThirdLayers.pow_odd k
      have q : 3^k%4=1 ∨ 3^k%4=3 := by omega
      rw [Nat.mul_mod,Nat.mul_mod (3^k) y] at e
      rcases q with r|r <;> rw [r] at e <;> omega
    have nine : ¬9 ∣ x+y :=
      fun bad => SumLayers.scaled_eighteen k hx lt (by omega) ux c hc
    by_cases s : x%3=y%3
    · exact ⟨a,by omega⟩
    have t : 3 ∣ x+y := by
      have q : x%3=1 ∧ y%3=2 ∨ x%3=2 ∧ y%3=1 := by omega
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
      rcases q with ⟨p,r⟩|⟨p,r⟩ <;> rw [p,r] <;> decide
    exact False.elim ((opposite odd lt a same ux t nine).2 ⟨c,hc⟩)
  exact fun h => ⟨_,ThirdLayers.family pos lt h.1 ux h.2⟩

/-- One arithmetic test for every equal positive order, with no
coprimality or ratio hypothesis. -/
theorem classification (pos : 0<k) (lt : x<y) (ux : ¬3 ∣ x) (uy : ¬3 ∣ y) :
    (∃ c, PaperBound (3^k*x) (3^k*y) c) ↔
      x%2=1 ∧ y%4=x%4 ∧ (x%3=y%3 ∨ (2 ∣ k ∧ ¬9 ∣ x+y)) := by
  by_cases even : 2 ∣ k
  · rw [Opposite.even_classification pos even lt ux uy]
    have ne : x%3=y%3 → ¬9 ∣ x+y := by
      intro s d
      have e : 3 ∣ x+y := by omega
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,s] at e
      omega
    omega
  rw [odd_classification even lt ux uy]
  omega

theorem equal_order (pos : 0<k) (lt : u<v)
    (eu : ThirdLayers.Exact k u) (ev : ThirdLayers.Exact k v) :
    (∃ c, PaperBound u v c) ↔
      u%2=1 ∧ v%4=u%4 ∧ (¬3^(k+1) ∣ u+v ∨ (2 ∣ k ∧ ¬3^(k+2) ∣ u+v)) := by
  obtain ⟨⟨x,rfl⟩,ux⟩ := eu
  obtain ⟨⟨y,rfl⟩,uy⟩ := ev
  have hp : 0<3^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left hp] at ux uy
  have same : x%3=y%3 ↔ ¬3 ∣ x+y := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
    omega
  have four : (3^k*y)%4=(3^k*x)%4 ↔ y%4=x%4 := by
    have o := ThirdLayers.pow_odd k
    have q : 3^k%4=1 ∨ 3^k%4=3 := by omega
    rw [Nat.mul_mod,Nat.mul_mod (3^k) x]
    rcases q with r|r <;> rw [r] <;> omega
  rw [classification pos (Nat.lt_of_mul_lt_mul_left lt) ux uy,same,four,← Nat.mul_add,
    Nat.pow_add,Nat.mul_dvd_mul_iff_left hp,Nat.pow_add,Nat.mul_dvd_mul_iff_left hp,
    Nat.mul_mod,ThirdLayers.pow_odd,Nat.one_mul,Nat.mod_mod]

/-- The same odd exponent exhibits both nonuniform behaviours. -/
theorem contrast (odd : ¬2 ∣ k) :
    Rank.Pointwise (3^k) (3^k*5) ∧ ¬(∃ c, PaperBound (3^k) (3^k*5) c) ∧
      ¬Rank.Pointwise (3^k) (3^k*65) ∧ ¬∃ c, PaperBound (3^k) (3^k*65) c := by
  refine ⟨?_,?_,SixtyFive.failure odd⟩
  · rw [Nat.mul_comm (3^k) 5]
    exact SixWaves.all_pointwise k
  rw [Nat.mul_comm (3^k) 5,SixWaves.classification]
  exact odd

end IMark.Long.OddOrder
