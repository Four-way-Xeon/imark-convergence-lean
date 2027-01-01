import IMark.Research.SmoothDropClause

import IMark.Research.Tracks
/-!
# Tests for the next loss one below a multiple of forty

The affine variable is an arbitrary natural k. The source heap is
d*(k+64)+r. A row with coefficient a and column t represents

    a*(k+64) + floor(r*a/d) + t - 216.

The three packed numbers below merely suggest slopes and the row
indices of their halves and thirds. Every division edge checks the
slope and intercept algebraically before allowing the corresponding
input clause. Correctness places no trust in the packed tables.
-/

namespace IMark.Long.Pulse.Forty

def Hit (x : Nat) := value 2 3 x = 0 ∧ 40 ∣ x+1

def Later (x : Nat) := ∃ y, x < y ∧ y+1 ≤ 6*(x+1) ∧ Hit y

def Reject (d r : Nat) := ∀ k, Hit (d*k+(64*d+r)) → Later (d*k+(64*d+r))

namespace Check

open Rank.Transfer.Check
open AffineSample.Scheme (play)

def slope (i : Nat) :=
  (0x10e002d000780014008700168003c000a00ca8021c005a000f00028097e01950043800b4001e0005012fc032a008700168003c000a071e812fc032a008700168003c000a071e812fc032a008700168003c000a155b838f4097e01950043800b4001e000520094556e0e3d025f80654010e002d0007800148025155b838f4097e01950043800b4001e0005 >>> (17*i))%131072

def parent (i q : Nat) :=
  let data := if q = 2 then
    0x3c76e9cb76cd5a3262c17ae5ab15aa52a1325488d121407cf1d386cd182e58a94264880f1c3460b14244070c14203040400000000000000000
  else
    0x3f7cf403b74e40376cd5a0064c582f5c0162b54a54004c95223448401f3c74e1b3400c172c54a13240080f1c3460b14240070c142030404000
  (data >>> (7*i))%128

def center (d r i : Nat) := 64*slope i+r*slope i/d
def base (d r i t : Nat) := center d r i+t-216

def col (d r i t q : Nat) := base d r i t/q+216-center d r (parent i q)

def exactRow (d r i t q : Nat) :=
  slope i = q*slope (parent i q) ∧ col d r i t q < 448 ∧
  base d r (parent i q) (col d r i t q) = base d r i t/q

instance (d r i t q : Nat) : Decidable (exactRow d r i t q) := by
  unfold exactRow
  infer_instance

def candidate (d r a b : Nat) :=
  d ≤ a ∧ 64*d+r < b ∧ a ≤ 6*d ∧ b+1 ≤ 6*(64*d+r+1) ∧ 40 ∣ a ∧ 40 ∣ b+1

instance (d r a b : Nat) : Decidable (candidate d r a b) := by
  unfold candidate
  infer_instance

def pt (i t : Nat) := 1+448*i+t

def row (d r i t j : Nat) : Clause :=
  if 3 ≤ t ∧ t < 448 ∧ 4 ≤ base d r i t then
    let a := slope i
    let b := base d r i t
    let z := pt i t
    let x := pt (parent i 2) (col d r i t 2)
    let y := pt (parent i 3) (col d r i t 3)
    if j = 0 ∧ exactRow d r i t 2 ∧ exactRow d r i t 3 then
      play z (pt i (t-2)) (pt i (t-3)) x y b
    else if j = 1 then neg z ||| neg (pt i (t-2))
    else if j = 2 then neg z ||| neg (pt i (t-3))
    else if j = 3 ∧ 2 ∣ b ∧ exactRow d r i t 2 then neg z ||| neg x
    else if j = 4 ∧ 3 ∣ b ∧ exactRow d r i t 3 then neg z ||| neg y
    else if j = 5 ∧ candidate d r a b then neg z
    else if j = 6 ∧ a = d ∧ b = 64*d+r then pos z
    else top
  else top

def inputs (d r z : Nat) := row d r ((z-1)/3584) ((z-1)/8%448) ((z-1)%8)

end Check
end IMark.Long.Pulse.Forty
