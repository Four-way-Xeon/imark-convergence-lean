import IMark.Research.Transfer14FrontClause

/-!
# Zero-free runs on the multiples of twelve in the (2,3) game

Column 504 is the centre of each row. Row 4a+b is centred at
216h/(2^a·3^b). Row 9 therefore has centre 18h. We test two adjacent
blocks there. Tag zero proposes that the left block hits all five pairs
of residues. Tag q+1 proposes that pair q is missed on the left but hit
on the right. Pair q consists of the two columns q±1 modulo five.

Interior rows obey the full game rule. At b=3 we only use the fact that
zeros cannot be two or three apart. No rules are imposed at a=3.
-/

namespace IMark.Long.Train.Twelve

open Rank.Transfer.Check

def p (r i : Nat) := 1+1024*r+i
def tag (i : Nat) := 16001+i
def blocked := 16383
def factor (r : Nat) := 2^(3-r/4)*3^(3-r%4)

def gate (r i d : Nat) :=
  if i%d = 0 then p (if d = 2 then r+4 else r+1) (504-504/d+i/d)
  else blocked

def someTag : Nat → Clause
  | 0 => 0
  | i+1 => pos (tag i) ||| someTag i

def select (i j : Nat) : Clause :=
  if j = 0 then neg blocked
  else if j = 1 then someTag 6
  else if i%12 = 0 ∧ 24 ≤ i ∧ i ≤ 984 then neg (p 0 i)
  else top

def hitClause (base q : Nat) : Nat → Clause
  | 0 => 0
  | k+1 =>
    if (base+k+1)%5 = q%5 ∨ (base+k)%5 = (q+1)%5 then
      pos (p 9 (base+k)) ||| hitClause base q k
    else hitClause base q k

def slots (q j : Nat) : Clause :=
  if q < 5 then
    if j = 0 then neg (tag 0) ||| hitClause 486 q 18
    else if j = 1 then neg (tag (q+1)) ||| hitClause 504 q 18
    else if j < 20 ∧ ((486+(j-2)+1)%5 = q%5 ∨ (486+(j-2))%5 = (q+1)%5) then
      neg (tag (q+1)) ||| neg (p 9 (486+(j-2)))
    else top
  else top

def part (r i j : Nat) : Clause :=
  if r = 16 then select i j
  else if r = 17 then slots i j
  else if r/4 < 3 ∧ 18 ≤ i ∧ i ≤ 990 ∧ 507 ≤ factor r*10+i then
    if r%4 < 3 then
      Front.Local.nor (p r i) (p r (i-2)) (p r (i-3)) (gate r i 2) (gate r i 3) j
    else neg (p r i) ||| neg (p r (i-(if j = 1 then 2 else 3)))
  else top

def input (t : Nat) : Clause :=
  part ((t-1)/32768) (((t-1)/32)%1024) ((t-1)%32)

end IMark.Long.Train.Twelve
