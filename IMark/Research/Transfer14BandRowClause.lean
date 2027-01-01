import IMark.Research.Transfer14FrontClause

/-!
# Sparse conditions on a single row

The top is centred at X = 216h. Each active row 4i+j has origin
X/(2^i·3^j). Column 90 is its origin. To test one complete period
of 216 steps of length five we use forty consecutive blocks of 30
heaps, beginning at X−60. In each block one of the required zero
positions can be chosen independently of all the other blocks.
-/

namespace IMark.Long.Train.SingleRow

open Rank.Transfer.Check

def p (r i : Nat) := 1+1280*r+i
def tag (i : Nat) := 19001+i
def blocked := 19999

def gate (r i d : Nat) :=
  if i%d = 0 then p (if d = 2 then r+4 else r+1) (90-90/d+i/d)
  else blocked

def someTag : Nat → Clause
  | 0 => 0
  | i+1 => pos (tag i) ||| someTag i

def select (i j : Nat) : Clause :=
  if j = 0 then neg blocked
  else if j = 1 then someTag 216
  else if i < 216 then
    let k := 90+5*i
    neg (tag i) ||| pos (p 0 k) ||| pos (gate 0 k 2) ||| pos (gate 0 k 3)
  else top

def slots (u i j : Nat) : Clause :=
  if i < 40 then
    let k := 30+30*i
    if u = 1 then
      if j = 0 then pos (p 0 (k+14))
      else pos (p 0 (k+6)) ||| pos (p 0 (k+11)) ||| pos (p 0 (k+21))
    else
      if j = 0 then pos (p 0 (k+2))
      else if j = 1 then pos (p 0 (k+3))
      else pos (p 0 (k+12)) ||| pos (p 0 (k+17)) ||| pos (p 0 (k+22))
  else top

def part (u v r i j : Nat) : Clause :=
  if r = 16 then select i j
  else if r = 17 then slots u i j
  else if r/4 < 3 ∧ r%4 < 3 ∧ 30 ≤ i ∧ i ≤ 1230 then
    Front.Local.nor (p r i) (p r (i-u)) (p r (i-v)) (gate r i 2) (gate r i 3) j
  else top

def input (u v t : Nat) : Clause :=
  part u v ((t-1)/65536) (((t-1)/32)%2048) ((t-1)%32)

end IMark.Long.Train.SingleRow
