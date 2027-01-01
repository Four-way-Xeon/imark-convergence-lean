import IMark.Research.Transfer14BalanceClause

/-!
# Nine rows for the one-condition coverage test

This extends the clock and atom layout of Transfer14BalanceClause.
Rows follow the nine divisors of 36, now rooted at 2n. Column 64
is a multiple of five. A marker is allowed only at a multiple of six
with exactly one losing follower. Every tested five-cell block gets
two extra bits, at 5m-7 and 10m-12. At least two of the seven
bits must hold. The two extra atom banks are local to this checker.
-/

namespace IMark.Long.Rank.Phase14.Paid

open Transfer.Check Balance

abbrev singleAt := Balance.loss
abbrev twiceAt := Balance.empty

def gates (k i d j : Nat) : Clause :=
  let e := i%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k-3 else k-1
  let u := p parent (64-60/d+(i+5*e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then 3 ≤ k else k%3 ≠ 0) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def followers (r i t : Nat) :=
  if t=0 then p r i else if t=1 then p r (i+3) else
  if t=2 then half r i else third r i

def certify (r i j : Nat) : Clause :=
  let z := singleAt r i
  if j=11 then neg z ||| pos (clk r 2 (i%2))
  else if j=12 then neg z ||| pos (clk r 3 (i%3))
  else if j=13 then neg z ||| pos (p r i) ||| pos (p r (i+3)) ||| pos (half r i) ||| pos (third r i)
  else
    let l := (j-14)/4
    let s := (j-14)%4
    if l < s then neg z ||| neg (followers r i l) ||| neg (followers r i s)
    else top

def row (r i j : Nat) : Clause :=
  if i ≥ 120 then top else
  if j < 5 then nor (p r (i+4)) (p r i) (p r (i+3)) (half r i) (third r i) j
  else if j < 8 then gates r i 2 (j-5)
  else if j < 11 then gates r i 3 (j-8)
  else certify r i j

def seven (r b t : Nat) :=
  if t < 5 then p r (13+5*b+t) else
  if t=5 then singleAt r (3+5*b) else twiceAt r b

def tie (r b s : Nat) : Clause :=
  if r+3 < 9 ∧ s < 2 ∧ 52+5*s ≤ 10*b ∧ 10*b < 172+5*s then
    neg (twiceAt r b) ||| neg (clk (r+3) 2 s) ||| pos (singleAt (r+3) (10*b-52-5*s))
  else top

def block (r b j : Nat) : Clause :=
  if b ≥ 22 then top else
  if j < 7 then except (seven r b) 0 j 7
  else if j=7 then neg (twiceAt r b) ||| pos (clk r 3 ((22-b)%3))
  else tie r b (j-8)

def basic (j : Nat) : Clause :=
  if j=0 then pos (p 5 64)
  else if j=1 then neg (p 5 59)
  else pos (clk 8 2 0)

def part (r i j : Nat) : Clause :=
  if r < 9 then row r i j
  else if r=9 then clock i j
  else if r=10 then basic j
  else if r < 20 then block (r-11) i j
  else top

def input (x : Nat) : Clause :=
  part ((x-1)/65536) (((x-1)/256)%256) ((x-1)%256)

end IMark.Long.Rank.Phase14.Paid
