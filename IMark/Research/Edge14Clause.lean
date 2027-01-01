import IMark.Research.Edge23Clause

/-!
# One-sided boundary clauses for the first starred game

The variable p i j t says that n−t is divisible by d = 2^i 3^j and
that the exact quotient is losing. All offsets are nonnegative.
Clock variables record n modulo the small powers of two and three.
One of fifteen local obstructions is assumed to hold.

The only information about a long interval is the lower bound
124 on the projection weight at n−5. The current centre n is not
assumed to have positive weight. In particular, n can be losing.
-/

namespace IMark.Long.Edge14

open Rank.Transfer.Check
open Edge23 (d clock distinct)

def p (i j t : Nat) := 640+1024*(5*i+j)+t
def a (i t : Nat) := 16+32*i+t%2^i
def b (j t : Nat) := 208+81*j+t%3^j

def localRule (i j t q : Nat) : Clause :=
  let z := p i j t
  let l := p i j (t+1*d i j)
  let r := p i j (t+4*d i j)
  let h := p (i+1) j t
  let w := p i (j+1) t
  if 5 < i ∨ 4 < j ∨ 1024 ≤ t then top
  else if q = 0 ∧ i < 5 ∧ j < 4 ∧ t+4*d i j < 1024 then
    neg (a i t) ||| neg (b j t) ||| pos z ||| pos l ||| pos r ||| pos h ||| pos w
  else if q = 1 ∧ t+4*d i j < 1024 then neg z ||| neg l
  else if q = 2 ∧ t+4*d i j < 1024 then neg z ||| neg r
  else if q = 3 ∧ i < 5 then neg z ||| neg h
  else if q = 4 ∧ j < 4 then neg z ||| neg w
  else if q = 5 ∧ 0 < t ∧ t%5 = 0 ∧ d i j+2^i+2*(t/5) < 252 then neg z
  else if q = 6 then neg z ||| pos (a i t)
  else if q = 7 then neg z ||| pos (b j t)
  else top

/-- The first two tests in each row choose either a pair of
neighbours or a losing centre and its parity. The last test denies
the proposed implication. -/
def req (t q : Nat) : Clause :=
  if q = 0 then
    if 2 ≤ t ∧ t ≤ 5 then pos (p 0 0 0)
    else if t = 8 ∨ t = 9 then pos (p 0 0 3)
    else if t = 12 then pos (a 2 2)
    else if t = 13 then pos (p 0 1 6)
    else if t = 14 then pos (a 2 3)
    else if t = 15 then pos (p 0 1 9)
    else pos (p 0 0 2)
  else if q = 1 then
    if t = 2 ∨ t = 3 then pos (a 1 0)
    else if t = 4 ∨ t = 5 then pos (a 1 1)
    else if t = 8 ∨ t = 9 then pos (p 1 0 1)
    else if t = 12 then pos (p 1 1 12)
    else if t = 14 ∨ t = 15 then pos (p 1 1 3)
    else pos (p 1 0 4)
  else if t = 1 then pos (a 3 0)
  else if t = 2 then neg (p 0 0 2)
  else if t = 3 then neg (p 1 0 4)
  else if t = 4 then neg (p 0 0 3)
  else if t = 5 then neg (p 1 0 1)
  else if t = 6 then neg (p 0 1 6)
  else if t = 7 then neg (p 1 1 12)
  else if t = 8 then neg (p 0 1 9)
  else if t = 9 then neg (p 1 1 3)
  else if t = 10 then pos (p 1 0 0)
  else if t = 11 then pos (p 2 0 8)
  else if t = 12 then neg (p 1 0 4)
  else if t = 13 then neg (p 0 0 2)
  else if t = 14 then neg (p 1 0 1)
  else neg (p 0 0 3)

def fault (t q : Nat) : Clause :=
  if t = 0 then
    pos 1 ||| pos 2 ||| pos 3 ||| pos 4 ||| pos 5 |||
    pos 6 ||| pos 7 ||| pos 8 ||| pos 9 ||| pos 10 |||
    pos 11 ||| pos 12 ||| pos 13 ||| pos 14 ||| pos 15
  else if t ≤ 15 then neg t ||| req t q else top

def row (k t q : Nat) : Clause :=
  if k < 30 then localRule (k/5) (k%5) t q
  else if k < 36 then clock 2 a (k-30) t q
  else if k < 41 then clock 3 b (k-36) t q
  else if k = 640 then fault t q
  else if q = 0 ∧ (k-44)%7 ≤ 5 then distinct 2 a ((k-44)%7) ((k-44)/7) t
  else if q = 1 ∧ (k-44)%7 ≤ 4 then distinct 3 b ((k-44)%7) ((k-44)/7) t
  else top

def input (u : Nat) : Clause := row ((u-1)/8192) ((u-1)/8%1024) ((u-1)%8)

end IMark.Long.Edge14
