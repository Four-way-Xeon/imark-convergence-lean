import Std

/-!
# The finite window for subtractions 2 and 3

The root offset is B = 36 × start. A stream at divisor d uses *root*
offsets. Index i of that stream refers to (B + i - 3d) / d, with the
divisibility condition included by `read`. Thus at root position B+i
the two subtraction inputs have indices i+d and i in the same stream.

An alternative layer-1 trace remains different in every triple of
consecutive positions from B through B+602. Six layer-0 traces take
seeds at B+267 and update over the central 63 positions, B+270 through
B+332. The resolution certificate excludes their simultaneous agreement
with truth on the last three positions.
-/

namespace IMark.Long.Rank.Transfer.Local23

def seed (s : Nat) : Nat := if s = 5 then 6 else s

structure Model where
  start : Nat
  val : Nat → Nat → Nat → Bool
  one : Nat → Bool
  zero : Nat → Nat → Bool

namespace Model

variable (x : Model)

def active (d i : Nat) : Bool := decide (d ∣ 36*x.start + i)

def read (d b i : Nat) : Bool := x.active d i && x.val d b i

def blocked (d b i : Nat) : Bool :=
  x.read (2*d) b (i+6*d) || x.read (3*d) b (i+9*d)

def different (i : Nat) : Bool := x.one (i+3) != x.read 1 1 (i+3)

structure Laws : Prop where
  actual : ∀ d, 0 < d → d ≤ 81 → ∀ b, b < 2 → ∀ i, i < 603 →
    x.read d b (i+3*d) = (x.active d i &&
      !((b == 1 && x.read d 0 (i+3*d)) || x.read d b (i+d) ||
        x.read d b i || x.blocked d b i))
  other : ∀ i, i < 603 → x.one (i+3) =
      !(x.read 1 0 (i+3) || x.one (i+1) || x.one i || x.blocked 1 1 i)
  different_in : ∀ i, 2 ≤ i → i < 603 →
      (x.different i || x.different (i-1) || x.different (i-2)) = true
  initial : ∀ s, s < 6 → ∀ i, i < 3 → x.zero s i = (seed s).testBit (2-i)
  update : ∀ s, s < 6 → ∀ i, 3 ≤ i → i < 66 →
      x.zero s i = !(x.zero s (i-2) || x.zero s (i-3) || x.blocked 1 0 (267+i))
  merged : ∀ s, s < 6 → ∀ i, 63 ≤ i → i < 66 →
      x.zero s i = x.read 1 0 (270+i)

end Model
end IMark.Long.Rank.Transfer.Local23
