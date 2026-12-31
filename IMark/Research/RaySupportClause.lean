import IMark.Research.Transfer14Check

/-!
# A local test for starts of runs of losing multiples of five

The sixteen rows are centred at `5 * floor(m * 2^i * 3^j / 36)`, with
`0 ≤ i,j ≤ 3`. Row 10 is centred at `5*m`. Column 60 is the centre and
positions 21 through 99 obey the recurrence. Quotients that leave this
rectangle only need to respect divisibility.

Outside six exceptional block indices modulo 27, the five positions
from `5*n-1` to `5*n+3` contain two zeros. This is encoded by demanding
that after deleting any one position there still be a zero.
-/

namespace IMark.Long.RaySupport.Local

open Rank.Transfer.Check

def p (r i : Nat) := 1 + 128*r + i
def gate (r d i : Nat) := p (r+16*(d-1)) i
def clk (r d e : Nat) := p (48+r) ((if d = 2 then 0 else if d = 3 then 2 else 5)+e)

def available (r d : Nat) := if d = 2 then decide (4 ≤ r) else decide (r%4 ≠ 0)
def parent (r d : Nat) := if d = 2 then r-4 else r-1
def column (i d : Nat) := (i+5*(i%d)+60*(d-1))/d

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
  if 21 ≤ i ∧ i ≤ 99 then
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
    else top
  else if j ≤ i ∧ i < d then neg (clk r d i) ||| neg (clk r d (j-1))
  else top

def inherit (r d i e : Nat) : Clause :=
  if available r d ∧ e < d then
    neg (clk (parent r d) 27 i) ||| neg (clk r d e) ||| pos (clk r 27 ((i*d+e)%27))
  else top

def link (r i j : Nat) : Clause :=
  if i < 27 then
    if j = 0 then neg (clk r 27 i) ||| pos (clk r 3 (i%3))
    else if j < 3 then inherit r 2 i (j-1)
    else inherit r 3 i (j-3)
  else top

def allowed (r i h : Nat) := clk r 27 ((h+39-(i+1)/5)%27)

def except (r i j : Nat) : Nat → Clause
  | 0 => 0
  | k+1 => if j = k then except r i j k else pos (p r (i+k)) ||| except r i j k

def support (r i j : Nat) : Clause :=
  if 21 ≤ i ∧ i ≤ 95 ∧ (i+1)%5 = 0 ∧ j < 5 then
    pos (allowed r i 26) ||| pos (allowed r i 0) ||| pos (allowed r i 1) |||
    pos (allowed r i 2) ||| pos (allowed r i 4) ||| pos (allowed r i 6) ||| except r i j 5
  else top

def clause (k i j : Nat) : Clause :=
  if k < 16 then row k i j
  else if k < 64 then
    let t := k-16
    clock (t/3) (if t%3 = 0 then 2 else if t%3 = 1 then 3 else 27) i j
  else if k < 80 then link (k-64) i j
  else if k < 96 then support (k-80) i j
  else if i = 0 then pos (p 10 60)
  else neg (p 10 55)

def input (x : Nat) := clause ((x-1)/32768) ((x-1)/128%256) ((x-1)%128)

end IMark.Long.RaySupport.Local
