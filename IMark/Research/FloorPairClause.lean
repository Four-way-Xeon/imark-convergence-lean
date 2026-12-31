import IMark.Research.FloorClause

/-!
# A second score and a distinguished alternative history

The original score controls the zero count. When that comparison is
exact, a second grade can only increase. If both comparisons are exact,
the proposed alternative initial history propagates to the proposed
final history and differs from the true history at least once there.

Atoms below 32 are the original scores. Offsets 32–137 describe grades,
the guessed trajectory, the proposed final history, mismatch bits, and
the two ways the test could fail. The old game and count atoms start
at 256. All offsets refer to the atom number minus one.
-/

namespace IMark.Long.Floor

open Rank.Transfer.Check Diagram

structure Lookup where
  width : Nat
  den : Nat → Nat
  dist : Nat → Nat
  table : Nat → Nat

namespace Lookup

variable (l : Lookup) (g : Diagram)

def digit (n i : Nat) : Bool :=
  decide (value g.u g.v (n/l.den i-l.dist i) = 0)

def read (n : Nat) := l.table (pack (l.digit g n) l.width)

def Valid : Prop :=
  ∀ e : Fin 2, ∀ i : Fin l.width,
    g.Active (l.den i.val) ∧
    l.dist i.val ≤ (144+72*e.val)/l.den i.val ∧
    (144+72*e.val)/l.den i.val < 256

def query (e i : Nat) := bit (l.den i) ((144+72*e)/l.den i-l.dist i)

def differs (e x : Nat) : Nat → Clause
  | 0 => 0
  | i+1 => differs e x i ||| (if x.testBit i then neg (l.query e i) else pos (l.query e i))

end Lookup

structure Monitor where
  game : Diagram
  grade : Lookup
  seed : Lookup

namespace Monitor

variable (m : Monitor)

structure Valid : Prop where
  game : m.game.Valid
  grade : m.grade.Valid m.game
  seed : m.seed.Valid m.game
  small : ∀ x, m.grade.table x < 4
  half : m.game.Active 2
  third : m.game.Active 3

def level (e z : Nat) := 1+(32+4*e+z)
def alt (i : Nat) := 1+(48+i)
def final (k : Nat) := 1+(128+k)
def err (k : Nat) := 1+(132+k)
def equal := 1+136
def low := 1+137

def record (e x : Nat) : Clause :=
  m.grade.differs e x m.grade.width ||| pos (level e (m.grade.table x))

def initial (e x k : Nat) : Clause :=
  let a := if e = 0 then alt (3-k) else final k
  m.seed.differs e x m.seed.width ||| (if (m.seed.table x).testBit k then pos a else neg a)

def play (t j : Nat) : Clause :=
  if t < 72 then
    if j = 0 then
      pos (alt (4+t)) ||| pos (alt (4+t-m.game.u)) ||| pos (alt (4+t-m.game.v)) |||
        (if 2 ∣ t then pos (bit 2 (72+t/2)) else 0) |||
        (if 3 ∣ t then pos (bit 3 (48+t/3)) else 0)
    else if j = 1 then neg (alt (4+t)) ||| neg (alt (4+t-m.game.u))
    else if j = 2 then neg (alt (4+t)) ||| neg (alt (4+t-m.game.v))
    else if j = 3 ∧ 2 ∣ t then neg (alt (4+t)) ||| neg (bit 2 (72+t/2))
    else if j = 4 ∧ 3 ∣ t then neg (alt (4+t)) ||| neg (bit 3 (48+t/3))
    else top
  else top

def focus (x y : Nat) : Clause :=
  neg (state 0 x) ||| neg (state 1 y) ||| neg (ge 72 ((108+x-y)/5+1))

def strict (x y : Nat) : Clause :=
  neg low ||| neg (state 0 x) ||| neg (state 1 y) ||| neg (ge 72 ((108+x-y+4)/5))

def anyError : Nat → Clause
  | 0 => 0
  | k+1 => anyError k ||| pos (err k)

def test (x y : Nat) : Clause :=
  if x ≤ y then
    neg (level 0 x) ||| neg (level 1 y) ||| pos low |||
      (if x = y then pos equal ||| anyError m.game.v else 0)
  else top

def mismatch (k j : Nat) : Clause :=
  let a := alt (75-k)
  let b := final k
  let z := bit 1 (215-k)
  match j with
  | 0 => neg (err k) ||| neg a ||| neg b
  | 1 => neg (err k) ||| pos a ||| pos b
  | 2 => neg equal ||| neg a ||| pos z
  | _ => neg equal ||| pos a ||| neg z

def part (k n : Nat) : Clause :=
  if k < 3 then m.game.part k n
  else if k = 3 then
    if n%1024 < 2^m.grade.width then m.record (n/1024%2) (n%1024) else top
  else if k = 4 then
    if n%4 < m.game.v ∧ n/4%32 < 2^m.seed.width then
      m.initial (n/128%2) (n/4%32) (n%4) else top
  else if k = 5 then m.play (n/8) (n%8)
  else if k = 6 then
    if n/16%16 < 10 ∧ n%16 < 10 then focus (n/16%16) (n%16) else top
  else if k = 7 then
    if n/16%16 < 10 ∧ n%16 < 10 then strict (n/16%16) (n%16) else top
  else if k = 8 then m.test (n/4%4) (n%4)
  else if n/4 < m.game.v then mismatch (n/4) (n%4) else top

def input (x : Nat) := m.part ((x-1)/131072) ((x-1)%131072)

end Monitor
end IMark.Long.Floor
