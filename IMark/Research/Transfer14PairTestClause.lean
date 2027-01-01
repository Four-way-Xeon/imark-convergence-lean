import IMark.Research.ThreeBridge23Clause

/-!
# Two positive residue tests for gaps at multiples of twelve

A group at x tests 4x plus the offsets 1,12 modulo 30 on a block
of length 60, and 6x plus 12,25 modulo 30 on a block of length 90.
The six forward cases take x=18b+12+3q. The six reverse cases take
x=18b+3q, each with a second group at x+15.
-/

namespace IMark.Long.Train.Twelve.PairTest

open Rank.Transfer.Check ThreeBridge23.Local

def tag (q : Nat) := 8200+q

def four (i : Nat) := 30*(i/2)+(if i%2 = 0 then 1 else 12)
def six (i : Nat) := 30*((i-4)/2)+(if i%2 = 0 then 12 else 25)

def site (d i : Nat) :=
  if i < 4 then atom 1 (4*d+four i) else atom 4 (6*d+six i)

def someTag : Nat → Clause
  | 0 => 0
  | k+1 => pos (tag k) ||| someTag k

def failure (d : Nat) : Nat → Clause
  | 0 => 0
  | i+1 => neg (site d i) ||| failure d i

def found (d : Nat) : Nat → Clause
  | 0 => 0
  | i+1 => pos (atom 0 (12*(d+2+i))) ||| found d i

def clause (r i j : Nat) : Clause :=
  if r < 16 then rule r i j
  else if r = 16 then someTag 12
  else if r = 17 ∧ 1 ≤ i ∧ i ≤ 42 ∧ j < 6 then
    neg (tag j) ||| neg (atom 0 (12*i))
  else if r = 18 ∧ i < 6 ∧ j < 5 ∧
      ((20+j+1)%5 = (3*i+12)%5 ∨ (20+j)%5 = (3*i+12+1)%5) then
    neg (tag i) ||| neg (atom 9 (20+j))
  else if r = 19 ∧ i < 6 then neg (tag i) ||| failure (3*i+12) 10
  else if r = 20 ∧ i < 20 ∧ j < 6 then
    neg (tag (j+6)) ||| pos (site (3*j+15*(i/10)) (i%10))
  else if r = 21 ∧ i < 6 then neg (tag (i+6)) ||| found (3*i) 26
  else top

def input (n : Nat) : Clause :=
  clause ((n-1)/4096) (((n-1)/8)%512) ((n-1)%8)

end IMark.Long.Train.Twelve.PairTest
