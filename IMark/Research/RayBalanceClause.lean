import IMark.Research.Transfer14Check

/-!
# Local inputs for the threefold growth test

Rows 0 through 19 correspond to the centres
`5 * floor(m * 2^i * 3^j / 216)` with 0 ≤ i ≤ 3 and 0 ≤ j ≤ 4.
The observed centre `5*m` is on row 18 and its triple is on row 19.
Column 66 is the centre of each row. A block begins at a column
divisible by five.

Away from three exceptional block residues, a deficient block must
have a deficient parent and at least one of its siblings must be full.
-/

namespace IMark.Long.RayBalance.Local

open Rank.Transfer.Check

def p (r i : Nat) := 1 + 128*r + i
def gate (r d i : Nat) := p (r+20*(d-1)) i
def clk (r d e : Nat) := p (60+r) ((if d = 2 then 0 else if d = 3 then 2 else 5)+e)

def available (r d : Nat) := if d = 2 then decide (5 ≤ r) else decide (r%5 ≠ 0)
def parent (r d : Nat) := if d = 2 then r-5 else r-1
def column (i d : Nat) := (i+5*(i%d)+66*(d-1))/d

def division (r i d j : Nat) : Clause :=
  let g := gate r d i
  let z := clk r d (i%d)
  let x := p (parent r d) (column i d)
  if j = 0 then neg (p r i) ||| neg g
  else if j = 1 then neg g ||| pos z
  else if available r d then
    if j = 2 then neg g ||| pos x
    else pos g ||| neg z ||| neg x
  else top

def row (r i j : Nat) : Clause :=
  if 6 ≤ i ∧ i ≤ 126 then
    if j = 0 then pos (p r i) ||| pos (p r (i-2)) ||| pos (p r (i-3)) |||
      pos (gate r 2 i) ||| pos (gate r 3 i)
    else if j = 1 then neg (p r i) ||| neg (p r (i-2))
    else if j = 2 then neg (p r i) ||| neg (p r (i-3))
    else if j < 7 then division r i 2 (j-3)
    else division r i 3 (j-7)
  else top

def clock (r d i j : Nat) : Clause :=
  if j = 0 then
    if d = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
    else if d = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
    else pos (clk r 9 0) ||| pos (clk r 9 1) ||| pos (clk r 9 2) |||
      pos (clk r 9 3) ||| pos (clk r 9 4) ||| pos (clk r 9 5) |||
      pos (clk r 9 6) ||| pos (clk r 9 7) ||| pos (clk r 9 8)
  else if j ≤ i ∧ i < d then neg (clk r d i) ||| neg (clk r d (j-1))
  else top

def inherit (r d i e : Nat) : Clause :=
  if available r d ∧ e < d then
    neg (clk (parent r d) 9 i) ||| neg (clk r d e) ||| pos (clk r 9 ((i*d+e)%9))
  else top

def cross (r d i : Nat) : Clause :=
  if available r d ∧ i < 6 then
    neg (clk (parent r d) (5-d) (i/d)) ||| neg (clk r d (i%d)) ||| pos (clk r (5-d) (i%(5-d)))
  else top

def link (r i j : Nat) : Clause :=
  if i < 9 then
    if j = 0 then neg (clk r 9 i) ||| pos (clk r 3 (i%3))
    else if j < 3 then inherit r 2 i (j-1)
    else if j < 6 then inherit r 3 i (j-3)
    else if j = 6 then cross r 2 i
    else if j = 7 then cross r 3 i
    else if r = 19 then pos (clk 19 3 0)
    else top
  else top

def except (r i j : Nat) : Nat → Clause
  | 0 => 0
  | k+1 => if j = k then except r i j k else pos (p r (i+k)) ||| except r i j k


def lost (r i : Nat) := p (80+r) i

def shortage (r i j : Nat) : Clause :=
  if 6 ≤ i ∧ i ≤ 122 ∧ i%5 = 0 then
    if j < 5 then pos (lost r i) ||| except r i j 5
    else if 10 ≤ j ∧ j < 35 ∧ (j-10)%5 < (j-10)/5 then
      neg (lost r i) ||| neg (p r (i+(j-10)/5)) ||| neg (p r (i+(j-10)%5))
    else top
  else top

def shift (i e : Nat) := 3*i - 130 - 5*e

def option (r i h : Nat) := clk r 9 ((h+40-i/5)%9)

def passes (r e i j : Nat) : Clause :=
  let a := shift i e
  if r%5 ≠ 4 ∧ 6 ≤ i ∧ i ≤ 122 ∧ i%5 = 0 ∧ 6 ≤ a ∧ a+14 ≤ 126 then
    let c := neg (clk (r+1) 3 e) ||| pos (option r i 0) ||| pos (option r i 1) |||
      pos (option r i 2)
    if j < 3 then c ||| pos (lost r i) ||| neg (lost (r+1) (a+5*j))
    else c ||| neg (lost (r+1) a) ||| neg (lost (r+1) (a+5)) ||| neg (lost (r+1) (a+10))
  else top

def clause (k i j : Nat) : Clause :=
  if k < 20 then row k i j
  else if k < 80 then
    let t := k-20
    clock (t/3) (if t%3 = 0 then 2 else if t%3 = 1 then 3 else 9) i j
  else if k < 100 then link (k-80) i j
  else if k < 120 then shortage (k-100) i j
  else if k < 180 then passes ((k-120)/3) ((k-120)%3) i j
  else if i = 0 then pos (p 18 66)
  else neg (p 18 61)

def input (x : Nat) := clause ((x-1)/32768) ((x-1)/128%256) ((x-1)%128)

end IMark.Long.RayBalance.Local
