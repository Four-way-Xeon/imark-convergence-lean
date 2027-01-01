import IMark.Research.SixStep14
import IMark.Research.SixStep23
import IMark.Research.RayInterlace14

/-!
# Fresh losing centres at a multiple of thirty

For the first game a losing centre following a winning one has a
two-mark source. At odd multiples of thirty these are exactly the odd
interlacings. The second game has three possible ways to restart.
Neither result needs a regular half window.
-/

namespace IMark.Long.SixStep

variable {m : Nat}

open FirstEvent14.Interlace (Pair)
open FirstEvent14.Drift (Z)

theorem first (hm : 0 < m) :
    Z (30*m) ↔ ¬ Z (15*m) ∧ ¬ Z (10*m) ∧
      (Z (30*m-5) ∨ (Z (15*m-2) ∧ Z (30*m-7))) := by
  have h := SixStep14.actual (t := 5*m) (by omega)
  rw [show 6*(5*m)=30*m by omega,show 3*(5*m)=15*m by omega,
    show 2*(5*m)=10*m by omega] at h
  exact h

/-- In particular the preceding centre alone suffices as a local
history assumption at an odd multiple of thirty. -/
theorem odd (h : ¬ 2 ∣ m) (p : ¬ Z (30*m-5)) :
    Z (30*m) ↔ Pair (15*m-2) ∧ ¬ Z (15*m) ∧ ¬ Z (10*m) := by
  rw [first (by omega),Pair,FirstEvent14.Mark.Hit,show 2*(15*m-2)-3=30*m-7 by omega]
  have : (15*m-2)%10=3 := by omega
  unfold Z at *
  grind

/-- In the second game a fresh centre has two true quotient
neighbours or one such neighbour together with an earlier loss. -/
theorem second (hm : 0 < m) :
    SixStep23.Z 1 (30*m) ↔ ¬ SixStep23.Z 1 (15*m) ∧ ¬ SixStep23.Z 1 (10*m) ∧
      (SixStep23.Z 1 (30*m-5) ∨ (SixStep23.Z 1 (15*m-1) ∧ SixStep23.Z 1 (10*m-1)) ∨
       (SixStep23.Z 1 (15*m-1) ∧ SixStep23.Z 1 (30*m-6)) ∨
       (SixStep23.Z 1 (10*m-1) ∧ SixStep23.Z 1 (30*m-4))) := by
  have h := SixStep23.actual (t := 5*m) (by omega)
  unfold SixStep23.condition at h
  rw [show 6*(5*m)=30*m by omega,show 3*(5*m)=15*m by omega,
    show 2*(5*m)=10*m by omega] at h
  exact h

end IMark.Long.SixStep
