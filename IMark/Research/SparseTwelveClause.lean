import IMark.Research.Transfer14Check

/-!
# A second quotient table for multiples of twelve

Use the reference integer 6*n, so n itself lies in row 8.
In the eight by seven table the first seven by six rows obey the
subtraction update. The remaining rows provide exact quotient options.
Each row uses offsets from -108 through 108. A candidate at the centre
of a five-block is tested against two binary digits and one ternary digit.
-/

namespace IMark.Long.Train

def scale12 (r : Nat) := 2^(r/7)*3^(r%7)

namespace TwelveTest

open Rank.Transfer.Check

def p (r i : Nat) := 1+r*224+i
def clk (r d e : Nat) := 12545+5*r+(if d = 2 then e else 2+e)

/-- Each division option requires both a clock and a zero-valued
quotient. Distribute this conjunction directly across the clauses. -/
def update (z a b e h f t j : Nat) : Clause :=
  if j = 0 then neg z ||| neg a
  else if j = 1 then neg z ||| neg b
  else if j = 2 then neg z ||| neg e ||| neg h
  else if j = 3 then neg z ||| neg f ||| neg t
  else if j = 4 then pos z ||| pos a ||| pos b ||| pos e ||| pos f
  else if j = 5 then pos z ||| pos a ||| pos b ||| pos e ||| pos t
  else if j = 6 then pos z ||| pos a ||| pos b ||| pos h ||| pos f
  else pos z ||| pos a ||| pos b ||| pos h ||| pos t

/-- A zero five positions back removes both subtraction options. -/
def pass (z q e h f t j : Nat) : Clause :=
  if j = 8 then pos z ||| neg q ||| pos e ||| pos f
  else if j = 9 then pos z ||| neg q ||| pos e ||| pos t
  else if j = 10 then pos z ||| neg q ||| pos h ||| pos f
  else pos z ||| neg q ||| pos h ||| pos t

def half (r i : Nat) := p (r+7) (54+(i+5*(i%2))/2)
def third (r i : Nat) := p (r+1) (72+(i+5*(i%3))/3)

def row (u v r i j : Nat) : Clause :=
  if 49 ≤ r ∨ 6 ≤ r%7 ∨ i < 4 ∨ 216 < i then top else
  if j < 8 then update (p r i) (p r (i-u)) (p r (i-v))
    (clk r 2 (i%2)) (half r i) (clk r 3 (i%3)) (third r i) j
  else if j < 12 ∧ 9 ≤ i then pass (p r i) (p r (i-5))
    (clk r 2 (i%2)) (half r i) (clk r 3 (i%3)) (third r i) j
  else if (228-i)%5 = 0 ∧ scale12 r ≤ 2592 then
    let q := (228-i)/5
    neg (p r i) ||| neg (clk r 2 (q%2)) |||
      neg (clk (r+7) 2 ((q/2)%2)) ||| neg (clk r 3 (q%3))
  else top

def clock (r j : Nat) : Clause :=
  if 56 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if r < 49 ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r+7) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%7 < 6 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r+1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def root (j : Nat) : Clause :=
  if j = 0 then pos (p 8 108)
  else if j = 1 then pos (clk 8 2 0)
  else if j = 2 then pos (clk 8 3 0)
  else if j = 3 then pos (clk 15 2 1)
  else if j = 4 then pos (clk 0 2 0)
  else if j = 5 then pos (clk 0 3 0)
  else if j = 6 then pos (clk 1 2 0)
  else pos (clk 7 3 0)

def part (u v k i j : Nat) : Clause :=
  if k < 56 then row u v k i j
  else if k = 56 then clock i j
  else root j

def input (u v t : Nat) : Clause :=
  part u v ((t-1)/32768) (((t-1)/128)%256) ((t-1)%128)

end TwelveTest
end IMark.Long.Train
