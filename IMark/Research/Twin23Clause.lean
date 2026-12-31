import IMark.Research.Transfer14Check

/-!
# Local constraints for recognising parity in the second game

There are two copies of a four-by-three rectangle. The cell with
row r is centred at a quotient by 2^((r/3)%4) * 3^(r%3). The second
rectangle starts at row 12. Subtraction and division rules are
recorded at offsets from -120 to 120, with three preceding bits.
-/

namespace IMark.Long.Twin23

open Rank.Transfer.Check

def atom (a r t : Nat) := 1+6144*a+256*r+t
def zero (r t : Nat) := atom 0 r t
def half (r t : Nat) := atom 1 r t
def third (r t : Nat) := atom 2 r t
def clk (r d s : Nat) := atom 3 r (if d = 2 then s else 2+s)

def nor (z a b c d j : Nat) : Clause :=
  if j = 0 then pos z ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg z ||| neg a
  else if j = 2 then neg z ||| neg b
  else if j = 3 then neg z ||| neg c
  else neg z ||| neg d

def gates (r i d j : Nat) : Clause :=
  let b := if d = 2 then half r i else third r i
  let e := (d-i%d)%d
  let c := clk r d e
  let a := zero (if d = 2 then r+3 else r+1) (123-120/d+(i+e)/d)
  if j = 0 then neg b ||| pos c
  else if (if d = 2 then r%12 < 9 else r%3 < 2) then
    if j = 1 then neg b ||| pos a else pos b ||| neg c ||| neg a
  else top

def row (r i j : Nat) : Clause :=
  if 240 < i then top
  else if j < 5 then
    nor (zero r (i+3)) (zero r (i+1)) (zero r i) (half r i) (third r i) j
  else if j < 8 then gates r i 2 (j-5)
  else gates r i 3 (j-8)

def clock (r j : Nat) : Clause :=
  if 24 ≤ r then top
  else if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 50 ≤ j ∧ j < 56 ∧ r%12 < 9 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r+3) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if 60 ≤ j ∧ j < 66 ∧ r%3 < 2 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r+1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def premises (i j : Nat) : Clause :=
  if 243 < i then top
  else if j = 0 then neg (zero 0 i) ||| pos (zero 12 i)
  else if j = 1 then pos (zero 0 i) ||| neg (zero 12 i)
  else if j = 2 then pos (clk 0 2 0)
  else if j = 3 then pos (clk 12 2 1)
  else if j = 4 then neg (zero 0 123)
  else if j = 5 then neg (zero 0 121)
  else neg (zero 0 120)

def input (n : Nat) : Clause :=
  let r := (n-1)/32768
  let i := (n-1)/128%256
  let j := (n-1)%128
  if r < 24 then row r i j
  else if r = 24 then clock i j
  else premises i j

end IMark.Long.Twin23
