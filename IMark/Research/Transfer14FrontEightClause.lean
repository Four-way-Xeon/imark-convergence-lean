import IMark.Research.Transfer14FrontClause

/-!
# Three local tests for eight consecutive centres in the (1,4) game

The origin is a multiple of 6^7. Row 8i+j corresponds to its
quotient by 2^i · 3^j. The column of the origin in each row is 210.
Only shifts −205 through 320 are used for recurrence clauses. The
last seven rows are read solely via halving and use a shorter stride.

In a window with no eight hits the first test looks one centre back.
The second propagates this observation to the sixth and twelfth parts.
The third turns a square of such observations into positive offsets
that can be used directly in a protected grid.
-/

namespace IMark.Long.Train.Eight

open Rank.Transfer.Check

def p (r i : Nat) :=
  if r < 56 then 1+536*r+i else 1+536*56+276*(r-56)+(i-100)

def blocked := 32767

def gate (r i d : Nat) :=
  if i%d = 0 then p (if d = 2 then r+8 else r+1) (210-210/d+i/d)
  else blocked

def roots (mode j : Nat) : Clause :=
  if j = 1 then neg blocked
  else if mode = 1 then
    if j = 0 then pos (p 0 210) else neg (p 0 205)
  else if mode = 2 then
    if j = 0 then pos (p 0 205) else neg (p 9 205) ||| neg (p 17 205)
  else top

def signs (mode i j : Nat) : Clause :=
  if mode = 3 then
    if j = 0 then
      if i/8 < 5 ∧ i%8 < 5 then pos (p i 205) else top
    else if j = 1 then neg (p 0 212) ||| neg (p 8 212) ||| neg (p 1 213)
    else neg (p 0 213) ||| neg (p 8 213) ||| neg (p 1 212)
  else top

def part (mode r i j : Nat) : Clause :=
  if r = 64 then roots mode j
  else if r = 65 then signs mode i j
  else if r/8 < 7 ∧ r%8 < 7 ∧ 5 ≤ i ∧ i ≤ 530 then
    if j < 5 then Front.Local.nor (p r i) (p r (i-1)) (p r (i-4))
      (gate r i 2) (gate r i 3) j
    else if i%5 = 0 ∧ i ≤ 495 then
      neg (p r i) ||| neg (p r (i+5)) ||| neg (p r (i+10)) |||
      neg (p r (i+15)) ||| neg (p r (i+20)) ||| neg (p r (i+25)) |||
      neg (p r (i+30)) ||| neg (p r (i+35))
    else top
  else top

def input (mode t : Nat) : Clause :=
  part mode ((t-1)/32768) (((t-1)/32)%1024) ((t-1)%32)

end IMark.Long.Train.Eight
