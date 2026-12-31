import IMark.Research.FloorPairClause

/-!
# Thirty-heap patterns at the lower density

In each pattern the six multiples of five are zero. For {1,4} there
is a zero at 13 and one at each pair {3,7} and {22,23}. For {2,3}
there are zeros at 19 and 29 and one at the pair {9,11}. Every other
position is nonzero. The first member of a pair is free and the second
has opposite zero status. Choices can vary from tile to tile.

The local comparison uses 72 heaps. The phase r selects offset 6r as
a tile boundary, so the next phase should be (r+3) mod 5.
-/

namespace IMark.Long.Tiles

open Floor Floor.Diagram Rank.Transfer.Check

inductive Kind where
  | free
  | present
  | absent
  | opposite (distance : Nat)

def Kind.allows (p : Nat → Nat) (n : Nat) : Kind → Prop
  | .free => True
  | .present => p n = 0
  | .absent => p n ≠ 0
  | .opposite d => (p n = 0 ↔ p (n-d) ≠ 0)

def kind (u z : Nat) : Kind :=
  if z%5 = 0 then .present
  else if u = 1 then
    if z = 3 ∨ z = 22 then .free
    else if z = 7 then .opposite 4
    else if z = 23 then .opposite 1
    else if z = 13 then .present
    else .absent
  else
    if z = 9 then .free
    else if z = 11 then .opposite 2
    else if z = 19 ∨ z = 29 then .present
    else .absent

def residue (r t : Nat) := (t+30-6*r)%30

def Piece (u : Nat) (p : Nat → Nat) (a : Nat) : Prop :=
  ∀ z, z < 30 → (kind u z).allows p (a+z)

def Long (u v : Nat) : Prop :=
  ∀ k : Nat, ∃ a, 6 ∣ a ∧ ∀ i, i < k → Piece u (value u v) (a+30*i)

namespace Test

def phase (e r : Nat) := 1+(40+5*e+r)
def off := 1+50
def error (t : Nat) := 1+(64+t)

def phases (m : Monitor) (e z : Nat) : Clause :=
  m.seed.differs e z m.seed.width ||| pos (phase e (m.seed.table z))

def focus (x y : Nat) : Clause :=
  neg (state 0 x) ||| neg (state 1 y) |||
    (if 5 ∣ 108+x-y then neg (ge 72 ((108+x-y)/5+1)) else 0)

def mistakes : Nat → Clause
  | 0 => 0
  | i+1 => mistakes i ||| pos (error i)

def grades (x y : Nat) : Clause :=
  if x ≤ y then neg (Monitor.level 0 x) ||| neg (Monitor.level 1 y) |||
    (if x = y then pos off ||| mistakes 72 else 0)
  else top

def mismatch (r : Nat) : Clause :=
  neg off ||| neg (phase 0 r) ||| neg (phase 1 ((r+3)%5))

def violation (t j : Nat) : Kind → Clause
  | .free => 0
  | .present => neg (bit 1 (144+t))
  | .absent => pos (bit 1 (144+t))
  | .opposite d =>
    if j = 0 then neg (bit 1 (144+t)) ||| pos (bit 1 (144+t-d))
    else pos (bit 1 (144+t)) ||| neg (bit 1 (144+t-d))

def check (m : Monitor) (r t j : Nat) : Clause :=
  neg (phase 0 r) ||| neg (error t) ||| violation t j (kind m.game.u (residue r t))

def part (m : Monitor) (k n : Nat) : Clause :=
  if k < 3 then m.game.part k n
  else if k = 3 then
    if n%1024 < 2^m.grade.width then m.record (n/1024%2) (n%1024) else top
  else if k = 4 then
    if n%8 < 2^m.seed.width then phases m (n/8%2) (n%8) else top
  else if k = 5 then
    if n/16%16 < 10 ∧ n%16 < 10 then focus (n/16%16) (n%16) else top
  else if k = 6 then grades (n/4%4) (n%4)
  else if k = 7 then
    if n < 5 then mismatch n else top
  else if n/256 < 5 ∧ n/2%128 < 72 then check m (n/256) (n/2%128) (n%2)
  else top

def input (m : Monitor) (x : Nat) := part m ((x-1)/131072) ((x-1)%131072)

end Test
end IMark.Long.Tiles
