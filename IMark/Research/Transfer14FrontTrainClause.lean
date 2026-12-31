import IMark.Research.Transfer14Check

/-!
# A finite obstruction to isolated zero-valued multiples of five

For X = 5n+255, atom p(r,i) says that X−i is divisible by the scale
d of row r and that the quotient is a zero. Each clock c(r,i)
expresses X ≡ i mod d, without any assertion about the game.
The two subtraction moves increase i by d times the subtraction.
The two division moves increase the exponents in the row number.
-/

namespace IMark.Long.Train

open Rank.Transfer.Check

def scale (r : Nat) := 2^(r/5)*3^(r%5)
def p (r i : Nat) := 1+512*r+i
def c (r i : Nat) := p (25+r) (i%scale r)

def clocks (r i j : Nat) : Clause :=
  let d := scale r
  if j = 0 then (if r = 0 then pos (c r i) else top)
  else if j < 3 then
    if r+5 < 25 ∧ scale (r+5) < 512 then
      if j = 1 then neg (c r i) ||| pos (c (r+5) i) ||| pos (c (r+5) (i+d))
      else neg (c (r+5) i) ||| neg (c (r+5) (i+d))
    else top
  else if j < 8 then
    if r%5 < 4 ∧ r+1 < 25 ∧ scale (r+1) < 512 then
      if j = 4 then neg (c r i) ||| pos (c (r+1) i) ||| pos (c (r+1) (i+d)) |||
        pos (c (r+1) (i+2*d))
      else if j = 5 then neg (c (r+1) i) ||| neg (c (r+1) (i+d))
      else if j = 6 then neg (c (r+1) i) ||| neg (c (r+1) (i+2*d))
      else neg (c (r+1) (i+d)) ||| neg (c (r+1) (i+2*d))
    else top
  else if j = 16 ∧ 5 ≤ r then neg (c r i) ||| pos (c (r-5) i)
  else if j = 17 ∧ r%5 ≠ 0 then neg (c r i) ||| pos (c (r-1) i)
  else top

def play (u v r i j : Nat) : Clause :=
  let d := scale r
  let y := p r i
  let a := p r (i+u*d)
  let b := p r (i+v*d)
  let s := p (r+5) i
  let t := p (r+1) i
  if j = 10 then neg (c r i) ||| pos y ||| pos a ||| pos b ||| pos s ||| pos t
  else if j = 11 then neg y ||| neg a
  else if j = 12 then neg y ||| neg b
  else if j = 13 then neg y ||| neg s
  else neg y ||| neg t

def part (u v r i j : Nat) : Clause :=
  let d := scale r
  if r = 25 then pos (p 0 255)
  else if 25 ≤ r ∨ 512 ≤ d then top
  else if j < 8 ∨ 16 ≤ j then (if i < d then clocks r i j else top)
  else if 510 < i then top
  else if j = 8 then neg (p r i) ||| pos (c r i)
  else if j = 9 then
    if d ≤ 6 ∧ 5*d ≤ i ∧ i ≤ 255+20*d ∧ 255 ≤ i+20*d ∧ i%5 = 0 then
      neg (p r i) ||| neg (p r (i-5*d))
    else top
  else if r < 20 ∧ r%5 < 4 ∧ 3*d < 512 ∧ i+v*d ≤ 510 then play u v r i j
  else top

def input (u v k : Nat) : Clause :=
  part u v ((k-1)/32768) (((k-1)/32)%1024) ((k-1)%32)

end IMark.Long.Train
