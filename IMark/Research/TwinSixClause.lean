import IMark.Research.Transfer14Check

/-!
# Reading a position modulo six from a zero word

Each root has a 6 by 6 rectangle of descendants. Row 36*k+6*h+j
is centred at the k-th root divided by 2^h * 3^j. The two root words
share their bits, while their quotient words and residues are separate.
The subtraction pair is supplied as a parameter to the checker.
-/

namespace IMark.Long.TwinSix

open Rank.Transfer.Check

def atom (r t : Nat) := 1+320*r+t
def zero (r t : Nat) := atom (if r = 36 then 0 else r) t
def clk (r d s : Nat) := atom r (if d = 2 then 310+s else 312+s)
def duo (i : Nat) := atom 72 i
def flag (i : Nat) := atom 72 (20+i)

def residue (r i d : Nat) := clk r d ((d-i%d)%d)
def child (r i d : Nat) :=
  zero (if d = 2 then r+6 else r+1) (154-150/d+(i+(d-i%d)%d)/d)

/-- A gate requires both the right residue and a zero at the quotient.
Distributing the two conjunctions gives the four positive clauses. -/
def rule (z a b e f x y j : Nat) : Clause :=
  if j = 0 then neg z ||| neg a
  else if j = 1 then neg z ||| neg b
  else if j = 2 then neg z ||| neg e ||| neg x
  else if j = 3 then neg z ||| neg f ||| neg y
  else pos z ||| pos a ||| pos b ||| pos (if j%2 = 0 then e else x) |||
    pos (if j < 6 then f else y)

def row (u v r i j : Nat) : Clause :=
  if 300 < i ∨ 30 ≤ r%36 ∨ 5 ≤ r%6 then top
  else rule (zero r (i+4)) (zero r (i+4-u)) (zero r (i+4-v))
    (residue r i 2) (residue r i 3) (child r i 2) (child r i 3) j

def clock (r j : Nat) : Clause :=
  if 72 ≤ r then top
  else if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 40 ≤ j ∧ j < 46 ∧ r%36 < 30 then
    let s := j-40
    neg (clk r 2 (s%2)) ||| neg (clk (r+6) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if 50 ≤ j ∧ j < 56 ∧ r%6 < 5 then
    let s := j-50
    neg (clk r 3 (s%3)) ||| neg (clk (r+1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def different (i : Nat) : Clause :=
  neg (clk 0 2 (i%2)) ||| neg (clk 36 2 (i%2)) |||
  neg (clk 0 3 (i%3)) ||| neg (clk 36 3 (i%3))

/-- At least two of four samples are zeros. -/
def two (z a b c d j : Nat) : Clause :=
  if j = 0 then pos z ||| neg b ||| neg a
  else if j = 1 then pos z ||| neg c ||| neg a
  else if j = 2 then pos z ||| neg c ||| neg b
  else if j = 3 then pos z ||| neg d ||| neg a
  else if j = 4 then pos z ||| neg d ||| neg b
  else if j = 5 then pos z ||| neg d ||| neg c
  else if j = 6 then neg z ||| pos b ||| pos c ||| pos d
  else if j = 7 then neg z ||| pos a ||| pos c ||| pos d
  else if j = 8 then neg z ||| pos a ||| pos b ||| pos d
  else neg z ||| pos a ||| pos b ||| pos c

def sample (i j : Nat) : Clause :=
  if 9 < i then top
  else two (duo i) (zero 0 (142+i)) (zero 0 (147+i)) (zero 0 (152+i))
    (zero 0 (157+i)) j

def marker (u i j : Nat) : Clause :=
  if 5 < i then top
  else if j = 0 then pos (flag i) ||| neg (duo (i+2-u)) ||| neg (duo (i+2+u))
  else if j = 1 then neg (flag i) ||| pos (duo (i+2-u))
  else if j = 2 then neg (flag i) ||| pos (duo (i+2+u))
  else if i < 5 then neg (flag i) ||| pos (flag 0)
  else top

def failure (i : Nat) : Clause :=
  neg (flag 0) ||| neg (flag 5) ||| pos (zero 0 154) |||
    pos (if i%2 = 0 then residue 0 150 2 else child 0 150 2) |||
    pos (if i < 2 then residue 0 150 3 else child 0 150 3)

def input (u v n : Nat) : Clause :=
  let r := (n-1)/32768
  let i := (n-1)/64%512
  let j := (n-1)%64
  if r < 72 then row u v r i j
  else if r = 72 then clock i j
  else if r = 73 then different i
  else if r = 74 then sample i j
  else if r = 75 then marker u i j
  else failure i

end IMark.Long.TwinSix
