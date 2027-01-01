import IMark.Research.Transfer14Check

/-!
# One-sided boundary clauses for the second starred game

The variable p i j t says that n−t is divisible by d = 2^i 3^j and
that the exact quotient is losing. All offsets are nonnegative.
Clock variables record n modulo the small powers of two and three.
One of five local obstructions is assumed to hold.

The only information about a long interval is the lower bound
36 on the projection weight at n−5. The current centre n is not
assumed to have positive weight. In particular, n can be losing.
-/

namespace IMark.Long.Edge23

open Rank.Transfer.Check

def p (i j t : Nat) := 640+512*(5*i+j)+t
def a (i t : Nat) := 8+32*i+t%2^i
def b (j t : Nat) := 200+81*j+t%3^j
def d (i j : Nat) := 2^i*3^j

def localRule (i j t q : Nat) : Clause :=
  let z := p i j t
  let l := p i j (t+2*d i j)
  let r := p i j (t+3*d i j)
  let h := p (i+1) j t
  let w := p i (j+1) t
  if 5 < i ∨ 4 < j ∨ 512 ≤ t then top
  else if q = 0 ∧ i < 5 ∧ j < 4 ∧ t+3*d i j < 512 then
    neg (a i t) ||| neg (b j t) ||| pos z ||| pos l ||| pos r ||| pos h ||| pos w
  else if q = 1 ∧ t+3*d i j < 512 then neg z ||| neg l
  else if q = 2 ∧ t+3*d i j < 512 then neg z ||| neg r
  else if q = 3 ∧ i < 5 then neg z ||| neg h
  else if q = 4 ∧ j < 4 then neg z ||| neg w
  else if q = 5 ∧ 0 < t ∧ t%5 = 0 ∧ d i j+2^i+2*(t/5) < 76 then neg z
  else if q = 6 then neg z ||| pos (a i t)
  else if q = 7 then neg z ||| pos (b j t)
  else top

def someClock (f : Nat → Nat) : Nat → Clause
  | 0 => 0
  | r+1 => someClock f r ||| pos (f r)

def clock (v : Nat) (f : Nat → Nat → Nat) (i t q : Nat) : Clause :=
  if q = 0 then someClock (f i) (v^i)
  else if q = 1 ∧ 0 < i then neg (f i t) ||| pos (f (i-1) t)
  else top

def distinct (v : Nat) (f : Nat → Nat → Nat) (i r s : Nat) : Clause :=
  if s < r ∧ r < v^i then neg (f i r) ||| neg (f i s) else top

/-- The choices are a losing centre off the multiples of twelve,
two failures of subtraction or quotient propagation, a failed
left-neighbour implication, and a wrong residue for a left neighbour. -/
def fault (t q : Nat) : Clause :=
  if t = 0 then pos 1 ||| pos 2 ||| pos 3 ||| pos 4 ||| pos 5
  else if t = 1 then
    if q = 0 then neg 1 ||| pos (p 0 0 0)
    else neg 1 ||| neg (a 2 0) ||| neg (b 1 0)
  else if t ≤ 5 then
    if q = 0 then neg t ||| pos (a 1 0)
    else if q = 1 then neg t ||| pos (b 1 (if t = 5 then 1 else 0))
    else if t = 2 then neg 2 ||| neg (if q = 2 then p 0 0 2 else p 1 0 2)
    else if t = 3 then neg 3 ||| neg (if q = 2 then p 0 0 3 else p 0 1 3)
    else if t = 4 then
      if q = 2 then neg 4 ||| neg (p 0 0 1) else neg 4 ||| pos (p 0 1 3)
    else neg 5 ||| pos (p 0 0 1)
  else top

def row (k t q : Nat) : Clause :=
  if k < 30 then localRule (k/5) (k%5) t q
  else if k < 36 then clock 2 a (k-30) t q
  else if k < 41 then clock 3 b (k-36) t q
  else if k = 640 then fault t q
  else if q = 0 ∧ (k-44)%7 ≤ 5 then distinct 2 a ((k-44)%7) ((k-44)/7) t
  else if q = 1 ∧ (k-44)%7 ≤ 4 then distinct 3 b ((k-44)%7) ((k-44)/7) t
  else top

def input (u : Nat) : Clause := row ((u-1)/8192) ((u-1)/8%1024) ((u-1)%8)

end IMark.Long.Edge23
