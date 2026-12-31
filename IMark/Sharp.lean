import IMark.Extreme
import IMark.Even
import IMark.Generate
import IMark.Three
import IMark.TwoFour

/-!
# Exact bounds for all ten converging single-subtraction rows of Table 1

Each proof pairs a uniform theorem with two legal seeds at a concrete
starting heap. The witness computations are checked in the kernel.
-/

namespace IMark

theorem sharp23 : Sharp 1 [2, 3] 10 := by
  apply Bits.sharp_checked (a := 60) (k := 6)
    (planes := planes% 1 [2, 3] 10 at 60) (by decide) (two_divisors (by decide : 1 < 2) 3) (by decide)
  decide +kernel

theorem sharp24 : Sharp 1 [2, 4] 5 := by
  apply Bits.sharp_checked (a := 4) (k := 3)
    (planes := planes% 1 [2, 4] 5 at 4) (by decide) bound24 (by decide)
  decide +kernel

theorem sharp25 : Sharp 1 [2, 5] 10 := by
  apply Bits.sharp_checked (a := 46) (k := 5)
    (planes := planes% 1 [2, 5] 10 at 46) (by decide) (two_divisors (by decide : 1 < 2) 5) (by decide)
  decide +kernel

theorem sharp34 : Sharp 1 [3, 4] 14 := by
  apply Bits.sharp_checked (a := 795) (k := 9)
    (planes := planes% 1 [3, 4] 14 at 795) (by decide) (two_divisors (by decide : 1 < 3) 4) (by decide)
  decide +kernel

theorem sharp35 : Sharp 1 [3, 5] 13 := by
  apply Bits.sharp_checked (a := 5781) (k := 12)
    (planes := planes% 1 [3, 5] 13 at 5781) (by decide) bound35 (by decide)
  decide +kernel

theorem sharp45 : Sharp 1 [4, 5] 18 := by
  apply Bits.sharp_checked (a := 5768) (k := 12)
    (planes := planes% 1 [4, 5] 18 at 5768) (by decide) (two_divisors (by decide : 1 < 4) 5) (by decide)
  decide +kernel

theorem sharp235 : Sharp 1 [2, 3, 5] 12 := by
  apply Bits.sharp_checked (a := 28066) (k := 14)
    (planes := planes% 1 [2, 3, 5] 12 at 28066) (by decide) bound235 (by decide)
  decide +kernel

theorem sharp2_23 : Sharp 2 [2, 3] 14 := by
  apply Bits.sharp_checked (a := 2) (k := 3)
    (planes := planes% 2 [2, 3] 14 at 2) (by decide) bound2_23 (by decide)
  decide +kernel

theorem sharp2_34 : Sharp 2 [3, 4] 18 := by
  apply Bits.sharp_checked (a := 3) (k := 4)
    (planes := planes% 2 [3, 4] 18 at 3) (by decide) TwoFour.bound (by decide)
  decide +kernel

theorem sharp3_23 : Sharp 3 [2, 3] 24 := by
  apply Bits.sharp_checked (a := 4357) (k := 12)
    (planes := planes% 3 [2, 3] 24 at 4357) (by decide) Three.bound (by decide)
  decide +kernel

end IMark
