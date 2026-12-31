import IMark.Research.Transfer14FrontTripleClause
import IMark.Research.Transfer14FrontTrainClause

/-!
# Six-divisible centres on quotient rows

Reuse the row geometry, option variables and clocks from the triple
test. On each scale at most 432, exclude a zero centre in the offsets
from -9 to 9 exactly when its block index is divisible by six.
-/

namespace IMark.Long.Train.SixTest

open Rank.Transfer.Check

abbrev atom := TripleTest.atom
abbrev p := TripleTest.p
abbrev half := TripleTest.half
abbrev third := TripleTest.third
abbrev clk := TripleTest.clk
abbrev gates := TripleTest.gates
abbrev clock := TripleTest.clock

def row (u v k i j : Nat) : Clause :=
  if i < 4 ∨ 120 < i then top else
  if j < 5 then Front.Local.nor (p k i) (p k (i-u)) (p k (i-v)) (half k i) (third k i) j
  else if j < 8 then gates k i 2 (j-5)
  else if j < 11 then gates k i 3 (j-8)
  else if 15 ≤ i ∧ i ≤ 105 ∧ i%5 = 0 ∧ scale k ≤ 432 then
    neg (p k i) ||| neg (clk k 2 ((24-i/5)%2)) ||| neg (clk k 3 ((24-i/5)%3))
  else top

def part (u v k i j : Nat) : Clause :=
  if k < 25 then row u v k i j
  else if k = 25 then clock i j
  else if j = 0 then pos (p 0 60)
  else if u = 2 then pos (clk 0 3 0) ||| neg (p 1 65)
  else top

def input (u v t : Nat) : Clause :=
  part u v ((t-1)/32768) (((t-1)/128)%256) ((t-1)%128)

end IMark.Long.Train.SixTest
