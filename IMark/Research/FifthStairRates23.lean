import IMark.Research.FifthStairRates23Test
import IMark.Research.FifthStairRates23Factors

/-!
# Exact waiting-time rates on the second fifth staircase

For d = 6 the rates are 5/19 and 5/2. For d >= 11, d = 1 mod 5,
they are 2(d-1)/(5d-2) and (d-1)(3d-4)/(7d-4).

The executable formula is lookup, with lookup_correct and formula_iff.
The tests upper_test and lower_test compare any competing slope even
when the proposed bound only needs to hold eventually. The two Sharp
certificates include every equality case and the earliest cutoff.
This module gives the reduced versions with the same equality sets.
All statements about the game are conditional on Formula23.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

private theorem mul_scale {p g : Nat} (div : g ∣ p) (x : Nat) :
    (g:Int)*(((p/g)*x:Nat):Int)=((p*x:Nat):Int) := by
  rw [← Int.natCast_mul,← Nat.mul_assoc,Nat.mul_div_cancel' div]

private theorem scale_constant {g c : Nat} (div : g ∣ c) :
    (g:Int)*((c/g:Nat):Int)=(c:Int) := by
  rw [← Int.natCast_mul,Nat.mul_div_cancel' div]

theorem Sharp.divide {s t : Nat → Int} {u v x y : Int} {N : Nat}
    {g : Int} {P R : Nat → Prop} (h : Sharp s u v N P R)
    (pos : 0 < g) (same : ∀ a, g*t a=s a) (full : g*x=u) (late : g*y=v) :
    Sharp t x y N P R := by
  have ne : g ≠ 0 := by omega
  refine ⟨?_,h.reached,?_,h.repeats,?_,?_⟩
  · intro a
    apply Int.le_of_mul_le_mul_left _ pos
    rw [same,full]
    exact h.cap _
  · intro a
    rw [← h.peaks a,← same,← full]
    exact ⟨congrArg _,Int.eq_of_mul_eq_mul_left ne⟩
  · intro a
    rw [← h.equal a,← same,← late]
    exact ⟨congrArg _,Int.eq_of_mul_eq_mul_left ne⟩
  intro m
  rw [← h.earliest m]
  constructor
  · intro bound a lo
    rw [← same,← late]
    exact Int.mul_le_mul_of_nonneg_left (bound a lo) (Int.le_of_lt pos)
  intro bound a lo
  apply Int.le_of_mul_le_mul_left _ pos
  rw [same,late]
  exact bound a lo

def reducedTop (d : Nat) (F : Nat → Nat) (a : Nat) : Int :=
  ((upDen d / upFactor d * F a:Nat):Int) - ((upNum d / upFactor d * a:Nat):Int)

def reducedBottom (d : Nat) (F : Nat → Nat) (a : Nat) : Int :=
  ((downNum d / downFactor d * a:Nat):Int) - ((downDen d / downFactor d * F a:Nat):Int)

theorem reduced_upper (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Sharp (reducedTop d F) ((upConstant d / upFactor d:Nat):Int)
      ((upConstant d / upFactor d:Nat):Int) 0 (TopHit d) (TopHit d) := by
  have e := scale_constant (factors_constants hd hm).1
  apply (upper_sharp hd hm form).divide (Int.natCast_pos.mpr (factors_positive hd).1) _ e e
  intro a
  rw [reducedTop,Int.mul_sub,upFactor,mul_scale (Nat.gcd_dvd_right _ _),
    mul_scale (Nat.gcd_dvd_left _ _)]
  rfl

theorem reduced_lower (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    Sharp (reducedBottom d F) (-((downGap d / downFactor d:Nat):Int))
      (-((tailGap d / downFactor d:Nat):Int)) (cutoff d) (BottomHit d) (LateHit d) := by
  obtain ⟨_,full,late⟩ := factors_constants hd hm
  apply (lower_sharp hd hm form).divide (Int.natCast_pos.mpr (factors_positive hd).2)
  · intro a
    rw [reducedBottom,Int.mul_sub,downFactor,mul_scale (Nat.gcd_dvd_left _ _),
      mul_scale (Nat.gcd_dvd_right _ _)]
    rfl
  · rw [Int.mul_neg,scale_constant full]
  · rw [Int.mul_neg,scale_constant late]

/-- Two-sided summary with the displayed, possibly unreduced, fractions. -/
theorem rates (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) :
    F=lookup d ∧
    Joint.Lower F (downNum d) (downDen d) (tailGap d) ∧
    Joint.Upper F (upNum d) (upDen d) (upConstant d) ∧
    Sharp (downScore d F) (-(downGap d:Int)) (-(tailGap d:Int)) (cutoff d)
      (BottomHit d) (LateHit d) ∧
    Sharp (upScore d F) (upConstant d) (upConstant d) 0 (TopHit d) (TopHit d) :=
  ⟨(formula_iff hd).mp form,lower hd hm form,upper hd hm form,
    lower_sharp hd hm form,upper_sharp hd hm form⟩

end IMark.Driven.Fifth.Stair.Second
