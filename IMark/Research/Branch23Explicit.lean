import IMark.Research.Branch23Loss
import IMark.Research.RayScalePrefix

/-!
# Explicit bounds at all slopes through 1963050

Apply the existing interpolation theorem for the two starred games.
In particular there is a finite quadratic regime, followed by a
linear-in-the-exponent estimate with an explicit additive term.
-/

namespace IMark.Long.Branch23

open Density OutcomeLoss Cascade.ScaleCost

variable {p j N M w : Nat}

theorem lower (hp : p ≤ 1963050) : Direction.Lower 2 3 p := by
  apply Direction.lower (.inr ⟨rfl,rfl⟩)
  intro r h
  obtain ⟨_,_,_⟩ := slope h
  omega

theorem family (hp : p ≤ 1963050) (hn : 3^j ≤ N) :
    p*j + 5*count 2 3 0 N ≤ 2*N+7+p*(1685*p+1754) := by
  have e := explicit (u := 2) (v := 3) (.inr ⟨rfl,rfl⟩) (lower hp) hn
  rw [allowance,show (rateAt 2+5)*(p+1)+69 = 1685*p+1754 by
    rw [show rateAt 2 = 1680 by decide]
    omega] at e
  exact e

theorem numeric (hn : 3^j ≤ N) :
    1963050*j + 5*count 2 3 0 N ≤ 2*N+6493260977902207 := by
  have e := family (Nat.le_refl _) hn
  rw [Nat.add_assoc,show 7+1963050*(1685*1963050+1754) = 6493260977902207
    by decide +kernel] at e
  exact e

theorem shifted (hn : 3^(3307741005+j) ≤ N) :
    1963050*j + 5*count 2 3 0 N ≤ 2*N := by
  have := numeric hn
  omega

theorem quadratic (hp : p ≤ 1963050) (hn : 3^(3370*p+1754) ≤ N) :
    1685*p^2 + 5*count 2 3 0 N ≤ 2*N+7 := by
  have := family hp hn
  rw [Nat.mul_add,Nat.mul_left_comm p 3370,Nat.mul_add p (1685*p),
    Nat.mul_left_comm p 1685] at this
  rw [Nat.pow_two]
  omega

theorem moving_window (hm : 3^6595848055 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    1963050*j + 5*count 2 3 M w ≤ 2*w :=
  moving (.inr ⟨rfl,rfl⟩) prefix_bound (by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show exponentAt 2 1963050 ≤ 6595848055 by decide)) hm) hw

end IMark.Long.Branch23
