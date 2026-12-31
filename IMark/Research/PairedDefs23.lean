import IMark.Research.Tracks

/-!
# The eight possible half-scale profiles for the {2,3} game

In this file X is an actual heap. A stored index i denotes the
position X + i − 120. Every entry in a deviation list is even.
-/

namespace IMark.Long.Paired23

/-- Indices where an exact half differs from the two standard zero classes. -/
def deviations : Nat → List Nat
  | 0 => []
  | 1 => [114,118,124]
  | 2 => [116,122,126]
  | 3 => [124]
  | 4 => [114,118,124,128,134,144]
  | 5 => [116,122,126,136,142,146,186]
  | 6 => [124,164]
  | 7 => [114,118,124,164]
  | _ => []

/-- The zero indicator at the exact half, for an even index. -/
def expected (p i : Nat) : Bool :=
  xor (i/2%5 == 2 || i/2%5 == 3) ((deviations p).contains i)

/-- Profile in the inclusive interval from X − 100 through X + 100. -/
def HalfProfile (X p : Nat) : Prop :=
  ∀ i, 20 ≤ i → i ≤ 220 → 2 ∣ i →
    (value 2 3 ((X+i-120)/2) = 0 ↔ expected p i = true)

/-- A zero at some centre after the nonzero left endpoint. -/
def Active (X : Nat) : Prop :=
  value 2 3 (X-100) ≠ 0 ∧
  ∃ k, 1 ≤ k ∧ k ≤ 39 ∧ value 2 3 (X+5*k-100) = 0

/-- Local consequences needed to pass to other scales. -/
structure Forced (X p : Nat) : Prop where
  pair : p = 4
  either : value 2 3 X = 0 ∨ value 2 3 (X/3) = 0
  at29 : value 2 3 (X+29) = 0
  at59 : value 2 3 (X+59) = 0
  miss80 : value 2 3 (X+80) ≠ 0
  miss85 : value 2 3 (X+85) ≠ 0
  double : value 2 3 X = 0 →
    value 2 3 (2*X+59) = 0 ∧ value 2 3 (2*X+60) = 0

end IMark.Long.Paired23
