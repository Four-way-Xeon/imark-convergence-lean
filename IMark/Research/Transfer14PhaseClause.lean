import IMark.Research.Transfer14PhaseDefs
import IMark.Research.Transfer14Check

/-!
# Resolution input for the integer lift

The 25 rows use quotients at divisors 2^i 3^j, with 0 ≤ i,j ≤ 4.
Column 58 is the row centre. Columns 0 through 112 store offsets
−58 through 54. Each update at column i+4 has subtraction inputs
at i and i+3. The two division observations have separate addresses.

Input references encode three integers k, i and j in order, with
radices 256 and 128. Unused references return a tautology.
-/

namespace IMark.Long.Rank.Phase14.Local
open Transfer.Check

def atom (a r t : Nat) := 1 + a*3200 + r*128 + t

def p := atom 0
def q := atom 1
def dif := atom 2
def half := atom 3
def third := atom 4
def clk (r d e : Nat) := atom 5 r (if d = 2 then e else 2+e)

def mode := atom 6 0
def mainAge := atom 6 1
def subAge := atom 6 2

def disj (f : Nat → Nat) : Nat → Clause
  | 0 => 0
  | i+1 => pos (f i) ||| disj f i

def nor (v a b c d j : Nat) : Clause :=
  if j = 0 then pos v ||| pos a ||| pos b ||| pos c ||| pos d
  else if j = 1 then neg v ||| neg a
  else if j = 2 then neg v ||| neg b
  else if j = 3 then neg v ||| neg c
  else neg v ||| neg d

def gates (k i d j : Nat) : Clause :=
  let e := (d-i%d)%d
  let g := if d = 2 then half k i else third k i
  let parent := if d = 2 then k-5 else k-1
  let u := p parent (58-54/d+(i+e)/d)
  if j = 0 then neg g ||| pos (clk k d e)
  else if (if d = 2 then 5 ≤ k else k%5 ≠ 0) then
    if j = 1 then neg g ||| pos u
    else pos g ||| neg (clk k d e) ||| neg u
  else top

def row (k i j : Nat) : Clause :=
  if i ≥ 109 then top else
  if j < 5 then nor (p k (i+4)) (p k i) (p k (i+3)) (half k i) (third k i) j
  else if j < 10 then nor (q k (i+4)) (q k i) (q k (i+3)) (half k i) (third k i) (j-5)
  else if j = 10 then neg (dif k (i+4)) ||| pos (p k (i+4)) ||| pos (q k (i+4))
  else if j = 11 then neg (dif k (i+4)) ||| neg (p k (i+4)) ||| neg (q k (i+4))
  else if j = 12 then
    if 3 ≤ i then pos (dif k (i+4)) ||| pos (dif k (i+3)) ||| pos (dif k (i+2)) ||| pos (dif k (i+1))
    else top
  else if j < 16 then gates k i 2 (j-13)
  else gates k i 3 (j-16)

def clock (r j : Nat) : Clause :=
  if 25 ≤ r then top else
  if j = 2 then pos (clk r 2 0) ||| pos (clk r 2 1)
  else if j = 3 then pos (clk r 3 0) ||| pos (clk r 3 1) ||| pos (clk r 3 2)
  else if j = 25 then neg (clk r 2 1) ||| neg (clk r 2 0)
  else if j = 34 then neg (clk r 3 1) ||| neg (clk r 3 0)
  else if j = 37 then neg (clk r 3 2) ||| neg (clk r 3 0)
  else if j = 38 then neg (clk r 3 2) ||| neg (clk r 3 1)
  else if 5 ≤ r ∧ 50 ≤ j ∧ j < 56 then
    let s := j-50
    neg (clk r 2 (s%2)) ||| neg (clk (r-5) 3 (s/2)) ||| pos (clk r 3 (s%3))
  else if r%5 ≠ 0 ∧ 60 ≤ j ∧ j < 66 then
    let s := j-60
    neg (clk r 3 (s%3)) ||| neg (clk (r-1) 2 (s/3)) ||| pos (clk r 2 (s%2))
  else top

def pick (i j : Nat) : Clause :=
  if j = 0 then disj mode 9
  else if j = 1 then disj (fun t => mainAge (t+1)) 20
  else if j = 2 then disj (fun t => subAge (t+1)) 20
  else if j = 3 ∧ 1 ≤ i ∧ i ≤ 20 then
    neg (mode 0) ||| neg (p 24 (58-i)) ||| neg (p 24 (56-i))
  else if 4 ≤ j ∧ j ≤ 5 ∧ 1 ≤ i ∧ i ≤ 5 then
    neg (mode i) ||| pos (p (if topStep i then 24 else parent i) (58-2*(j-4)))
  else if j = 6 ∧ (i = 3 ∨ i = 5) then
    neg (mode i) ||| pos (clk 24 (base i) 0)
  else if j = 7 ∧ 1 ≤ i ∧ i ≤ 20 ∧ jumpOK i then
    neg (mode 1) ||| neg (mainAge i)
  else if j = 8 then neg (mode 6) ||| pos (p 24 58)
  else if (j = 9 ∨ j = 10) ∧ i ≤ 70 ∧ i%5 = 0 then
    neg (mode 6) ||| neg (p 24 (23+i)) ||| neg (p 24 (21+i+4*(j-9)))
  else if (j = 11 ∨ j = 12) ∧ (i = 7 ∨ i = 8) then
    neg (mode i) ||| pos (clk 24 (j-9) 0)
  else top

def lastPair (r a i j : Nat) : Clause :=
  if j < 2 then pos (p r (a-i-2*j))
  else if 3 ≤ j ∧ j < i+2 then
    neg (p r (a-(j-2))) ||| neg (p r (a-2-(j-2)))
  else top

def recent (s i j : Nat) : Clause :=
  if 1 ≤ i ∧ i ≤ 20 then
    neg (mode s) ||| neg (mainAge i) ||| lastPair 24 58 i j
  else top

def earlier (s e i j : Nat) : Clause :=
  if e < base s ∧ 1 ≤ i ∧ i ≤ 20 then
    neg (mode s) ||| neg (clk 24 (base s) e) ||| neg (subAge i) |||
      lastPair (parent s) (58+off e) i j
  else top

def motion (s e i j : Nat) : Clause :=
  if e < base s ∧ 1 ≤ i ∧ i ≤ 20 ∧ 1 ≤ j ∧ j ≤ 20 ∧
      small (old s e i j + change s i j) then
    neg (mode s) ||| neg (clk 24 (base s) e) ||| neg (mainAge i) ||| neg (subAge j)
  else top

def side (s i r : Nat) : Clause :=
  if i ≤ 84 ∧ rootRow r ∧ ¬zone s i then
    neg (mode s) ||| neg (p r (i+16)) ||| neg (p r (i+14))
  else top

def part (k i j : Nat) : Clause :=
  if k < 25 then row k i j
  else if k = 25 then clock i j
  else if k = 26 then pick i j
  else if 28 ≤ k ∧ k ≤ 32 then recent (k-27) i j
  else if 39 ≤ k ∧ k ≤ 50 then earlier ((k-33)/3) ((k-33)%3) i j
  else if 66 ≤ k ∧ k ≤ 77 then motion ((k-60)/3) ((k-60)%3) i j
  else if k = 87 ∨ k = 88 then side (k-80) i j
  else top

def input (x : Nat) : Clause :=
  part ((x-1)/32768) (((x-1)/128)%256) ((x-1)%128)

end IMark.Long.Rank.Phase14.Local
