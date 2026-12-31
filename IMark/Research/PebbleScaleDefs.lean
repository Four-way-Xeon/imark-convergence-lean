import Std

/-!
# Covering finite prefixes by ternary directions

The predicate is evaluated at actual heap indices. All inequalities
use integers, including those controlling the approximation error.
-/

namespace IMark.Long.PebbleScale

/-- Every bounded part of the tail has a cover by a uniformly bounded
number of ternary directions. The coordinates may depend on the upper
cutoff. The error in the units of the original point does not. -/
def ForwardCover (P : Nat → Prop) : Prop :=
  ∃ K E B : Nat, ∀ Y : Nat, B ≤ Y → ∃ coords : Nat → Nat, ∀ x : Nat,
    B ≤ x → x ≤ Y → P x → ∃ i j : Nat, i < K ∧ 3^j*x ≤ coords i + E*3^j ∧
      coords i ≤ 3^j*x + E*3^j

end IMark.Long.PebbleScale
