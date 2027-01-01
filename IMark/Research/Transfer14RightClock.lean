import IMark.Research.Transfer14RightClockBook0
import IMark.Research.Transfer14RightClockBook1
import IMark.Research.Transfer14RightClockArithmetic

/-!
# Congruence restrictions on periods of the right samples

The copied observations lie in 162 fixed positions of the actual
opening. The clock exclusions apply to an individual sufficiently
late occurrence. Applying them to multiples of a common shift forces
divisibility by 2^8 * 3^6. For every D dividing twenty, an eventual
period on the progression 1+Dn gives such a common shift.
-/

namespace IMark.Long.PeriodClock

open Neighbours23 Neighbours23.Reverse SamplePeriod

variable {X D A p b : Nat}

theorem exclude_half (hb : 30 ≤ b) : ¬ Agree (186624*b+93312) := by
  intro copy
  let w : Attempt 0 := ⟨b,hb,by decide,copy⟩
  exact Piece0.impossible w.models

theorem exclude_thirds (hb : 30 ≤ b) : ¬ Agree (186624*b+124416) := by
  intro copy
  let w : Attempt 1 := ⟨b,hb,by decide,copy⟩
  exact Piece1.impossible w.models

theorem finite_clock (hx : 0 < X) (copy : Copies X) : 186624 ∣ X :=
  divisor_of_exclusion hx copy (fun w => Piece0.impossible w.models)
    (fun w => Piece1.impossible w.models)

/-- Full residue and size constraints. Here p counts sample steps. -/
theorem clock (dv : D ∣ 20) (tail : Tail 2 3 D 1 A p) (hp : 0 < p) :
    186624 ∣ D*p ∧ 1306368 ≤ D*p ∧ (5 ∣ D*p → 4665600 ≤ D*p) := by
  obtain ⟨pure,all,_⟩ := RightTwenty.periodic dv tail hp
  have hd := Nat.pos_of_dvd_of_pos dv (by decide)
  have pos := Nat.mul_pos hd hp
  have divides := finite_clock pos (copies_of_pure dv pure)
  exact ⟨divides,size_of_divisor pos all divides⟩

/-- If the sample has any eventual period, that period contains a
large smooth factor even when the cutoff is unrestricted. -/
theorem twenty (tail : Tail 2 3 20 1 A p) (hp : 0 < p) :
    46656 ∣ p ∧ 233280 ≤ p := by
  obtain ⟨dv,_,bound⟩ := clock (by decide) tail hp
  have := bound (by omega)
  omega

end IMark.Long.PeriodClock
