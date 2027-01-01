import IMark.Research.FifthStairRates23Sharp

/-!
# Small exact reduction factors

Away from the exceptional base the gcds reduce to a gcd with 48 and
a gcd with 6. Each sharp additive constant is divisible by the same
factor as the corresponding rate. This follows from attainment.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

def upFactor (d : Nat) := Nat.gcd (upNum d) (upDen d)
def downFactor (d : Nat) := Nat.gcd (downNum d) (downDen d)

private theorem gcd_up {p q k : Nat} (e : 49*p=k*q+48) :
    Nat.gcd p q = Nat.gcd 48 q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right p q)
    apply (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right p q) k)).mp
    rw [← e]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left p q) 49
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right 48 q)
  apply (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left 48 q) p)).mp
  rw [show 48*p+p=49*p by omega,e]
  exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right 48 q) k) (Nat.gcd_dvd_left 48 q)

private theorem gcd_down {p q : Nat} (e : 5*p+6=2*q) :
    Nat.gcd p q = Nat.gcd 6 q := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right p q)
    apply (Nat.dvd_add_right (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left p q) 5)).mp
    rw [e]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right p q) 2
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right 6 q)
  have five : Nat.gcd 6 q ∣ 5*p := by
    apply (Nat.dvd_add_left (Nat.gcd_dvd_left 6 q)).mp
    rw [e]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right 6 q) 2
  apply (Nat.dvd_add_right five).mp
  rw [show 5*p+p=6*p by omega]
  exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left 6 q) p

theorem factors (hd : 6 ≤ d) :
    upFactor d=(if d=6 then 1 else Nat.gcd 48 (7*d-4)) ∧
    downFactor d=(if d=6 then 1 else Nat.gcd 6 (5*d-2)) := by
  by_cases six : d=6
  · subst d
    decide
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hd
  simp only [upFactor,downFactor,upNum,upDen,downNum,downDen,ite_eq_right six]
  constructor
  · apply gcd_up (k:=21*d-37)
    rw [show d-1=k+5 by omega,show 3*d-4=3*k+14 by omega,
      show 21*d-37=21*k+89 by omega,show 7*d-4=7*k+38 by omega]
    grind
  apply gcd_down
  omega

theorem factors_positive (hd : 6 ≤ d) : 0 < upFactor d ∧ 0 < downFactor d :=
  ⟨Nat.gcd_pos_of_pos_right _ (positive hd).1,Nat.gcd_pos_of_pos_right _ (positive hd).2⟩

theorem reduced (hd : 6 ≤ d) :
    (upNum d / upFactor d).Coprime (upDen d / upFactor d) ∧
    (downNum d / downFactor d).Coprime (downDen d / downFactor d) :=
  ⟨Nat.coprime_div_gcd_div_gcd (factors_positive hd).1,
    Nat.coprime_div_gcd_div_gcd (factors_positive hd).2⟩

private theorem divides {p q x y z : Nat} (e : q*y=p*x+z) : Nat.gcd p q ∣ z := by
  apply (Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left p q) x)).mp
  rw [← e]
  exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right p q) y

theorem factors_constants (hd : 6 ≤ d) (hm : d%5=1) :
    upFactor d ∣ upConstant d ∧ downFactor d ∣ downGap d ∧ downFactor d ∣ tailGap d := by
  have form := lookup_formula hd
  obtain ⟨a,hi⟩ := (upper_sharp hd hm form).reached
  obtain ⟨c,lo⟩ := (lower_sharp hd hm form).reached
  obtain ⟨t,_,later⟩ := late_often hd 0
  exact ⟨divides ((spec hd hm form a).1.2.mpr hi),
    divides ((spec hd hm form c).2.1.2.mpr lo).symm,
    divides ((spec hd hm form t).2.2.2.mpr later).symm⟩

end IMark.Driven.Fifth.Stair.Second
