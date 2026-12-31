import IMark.Research.Transfer14Clause

/-!
# A five-level obstruction to a late handover

In a span of 612 updates, a final zero discrepancy is sought inside the
central 36 positions, while a one discrepancy persists beyond the right
end. Positions are relative to an origin B divisible by 36. For the
stream at divisor d, only multiples of g = gcd(d,36) can be candidates.
Its index i represents the heap (B+g*i)/d when the division is exact.
Thus the unit subtraction moves back e = d/g indices on this stream.

Each stream has two bits per position. At an ineligible position both
bits are false. Phase variables represent inactive residue classes.
Excluding only pairs of simultaneously active phases with the same
period suffices, even without relating periods to each other.
-/

namespace IMark.Long.Rank.Transfer.Delay

open Check
open IMark.Long.Rank.Transfer.Local (norClause disj)

def inner : List Nat := [1,2,3,4,6,9,8,12,18,27,16,24,36,54,81]
def outer : List Nat := [32,48,72,108,162,243]
def periods : List Nat := [2,3,4,8,9,27]

-- The tables below are used only on the listed divisors.
def scale (d : Nat) : Nat :=
  match d with
  | 8 | 16 | 32 => 4
  | 24 | 48 => 12
  | 27 | 81 | 243 => 9
  | 54 | 162 => 18
  | 72 | 108 => 36
  | _ => d

def period (d : Nat) := d / scale d

-- Multiplicative inverse of 36/g modulo e when e > 1.
def inv (d : Nat) : Nat :=
  match d with
  | 48 => 3
  | 54 => 2
  | 81 | 243 => 7
  | 162 => 5
  | _ => 1

def tag (d : Nat) := 4 + 2*(inner ++ outer).idxOf d

def addr (t i : Nat) : Nat :=
  if t < 6 then 1 + t*620 + i
  else if t < 8 then 3721 + (t-6)*314 + i
  else if t < 46 then 4349 + (t-8)*208 + i
  else 12253 + (t-46)*27 + i

def src (d b i : Nat) := addr (tag d+b) i
def alt (b i : Nat) := addr b i
def diff (b i : Nat) := addr (2+b) i
def ph (e i : Nat) := addr (46+periods.idxOf e) i
def mark (d i : Nat) := ph (period d) (inv d*i % period d)

def up (d k b i : Nat) : List Nat :=
  let r := scale (d*k) / scale d
  if i%r = 0 then [src (d*k) b (i/r + 4*period (d*k))] else []

def parents (d b i : Nat) := up d 2 b i ++ up d 3 b i

def body (d b i : Nat) :=
  let e := period d
  let before := src d b (i+3*e) :: src d b i :: parents d b i
  let low := if b = 0 then before else src d 0 (i+4*e) :: before
  if e > 1 then low ++ [mark d i] else low

def truth (d b i j : Nat) : Clause :=
  if i*scale d < 612 then
    let y := src d b (i+4*period d)
    if d ∈ inner then norClause y (body d b i) j
    else if d ∈ outer then neg (mark d i) ||| neg y
    else top
  else top

def phases (e i j : Nat) : Clause :=
  if e ∈ periods ∧ i < j ∧ j < e then pos (ph e i) ||| pos (ph e j)
  else top

def alternative (b i j : Nat) : Clause :=
  if (b = 0 ∧ i < 328) ∨ (b = 1 ∧ 288 ≤ i ∧ i < 612) then
    let xs := alt b (i+3) :: alt b i :: parents 1 b i
    let z := if i < 324 then alt 0 (i+4) else src 1 0 (i+4)
    norClause (alt b (i+4)) (if b = 0 then xs else z :: xs) j
  else top

def merged (i j : Nat) : Clause :=
  if 324 ≤ i ∧ i < 328 then
    if j = 0 then neg (alt 0 (i+4)) ||| pos (src 1 0 (i+4))
    else pos (alt 0 (i+4)) ||| neg (src 1 0 (i+4))
  else top

def discrepancy (b i j : Nat) : Clause :=
  if b < 2 ∧ i < 612 then
    if j = 0 then neg (diff b i) ||| pos (alt b (i+4)) ||| pos (src 1 b (i+4))
    else neg (diff b i) ||| neg (alt b (i+4)) ||| neg (src 1 b (i+4))
  else top

def live (b i : Nat) : Clause :=
  if (b = 0 ∧ 3 ≤ i ∧ i ≤ 288) ∨ (b = 1 ∧ 327 ≤ i ∧ i < 612) then
    pos (diff b i) ||| pos (diff b (i-1)) ||| pos (diff b (i-2)) ||| pos (diff b (i-3))
  else top

def central : Clause := disj ((List.range 36).map fun i => diff 0 (288+i))

def input (u : Nat) : Clause :=
  let k := u / 8192
  let i := u / 8 % 1024
  let j := u % 8
  if k < 500 then truth (k/2) (k%2) i j
  else if k < 550 then phases (k-500) (i/32) (i%32)
  else if k < 552 then alternative (k-550) i j
  else if k = 552 then merged i j
  else if k < 555 then discrepancy (k-553) i j
  else if k < 557 then live (k-555) i
  else if k = 557 then central
  else top

end IMark.Long.Rank.Transfer.Delay
