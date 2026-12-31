import IMark.Research.Transfer14Check

/-!
# Clauses for detecting exceptional high values at arbitrary origins

Each row d records exponents d/6 and d%6. Its origin is a multiple
of six. Two residue selectors record its quotient by six modulo 2
and modulo 3. They specify the landing positions of legal divisions.
The first 180 atoms are these selectors, the next 36 pick a deficient
window, and the remaining atoms record the values 0, 1 and 2.

The exceptional values excluded here are at least three with *some*
nonzero subtraction option. At multiples of six a value of three with
both subtraction options zero is still possible.
-/

namespace IMark.Long.GrowthRough

open Rank.Transfer.Check

def flag (d a : Nat) := 1+5*d+a
def pick (q : Nat) := 181+q
def atom (d i z : Nat) := 217+3*(108*d+i)+z

def Axis (d : Nat) := 0 < d/6 ∧ d/6 ≤ 5 ∧ 0 < d%6

def Active (d i : Nat) := Axis d ∧ 5 ≤ i ∧ i ≤ 103

instance (d : Nat) : Decidable (Axis d) := by unfold Axis; infer_instance
instance (d i : Nat) : Decidable (Active d i) := by unfold Active; infer_instance

def link (d a b : Nat) (half : Bool) : Clause :=
  neg (flag d a) ||| neg (flag d (2+b)) |||
    if half then pos (flag (d-6) (2+(2*b+a)%3)) else pos (flag (d-1) ((b+a)%2))

def axisClauses (d j : Nat) : Clause :=
  if j = 0 then pos (flag d 0) ||| pos (flag d 1)
  else if j = 1 then pos (flag d 2) ||| pos (flag d 3) ||| pos (flag d 4)
  else if j = 2 then neg (flag d 0) ||| neg (flag d 1)
  else if j < 6 then neg (flag d (2+(j-3))) ||| neg (flag d (2+(j-3+1)%3))
  else if j < 12 then link d ((j-6)/3) ((j-6)%3) true
  else if j < 18 then link d ((j-12)/3) ((j-12)%3) false
  else if j = 18 ∧ 3 < d/6 ∧ 3 ≤ d%6 then pos (flag d 0)
  else if j = 19 ∧ 3 ≤ d/6 ∧ 3 < d%6 then pos (flag d 2)
  else top

def low (d i : Nat) := pos (atom d i 0) ||| pos (atom d i 1) ||| pos (atom d i 2)

def edge (u d i z e : Nat) : Clause :=
  if e = 0 then neg (atom d i z) ||| neg (atom d (i-u) z)
  else if e = 1 then neg (atom d i z) ||| neg (atom d (i-(5-u)) z)
  else if e < 4 ∧ 2 ∣ i then
    neg (flag d (e-2)) ||| neg (atom d i z) ||| neg (atom (d-6) (27+i/2+3*(e-2)) z)
  else if 4 ≤ e ∧ e < 7 ∧ 3 ∣ i then
    neg (flag d (e-2)) ||| neg (atom d i z) ||| neg (atom (d-1) (36+i/3+2*(e-4)) z)
  else top

def need (u d i a b : Nat) (pre : Clause) (y : Nat) : Clause :=
  pre ||| pos (atom d (i-u) y) ||| pos (atom d (i-(5-u)) y) |||
    (if 2 ∣ i then neg (flag d a) ||| pos (atom (d-6) (27+i/2+3*a) y) else 0) |||
    (if 3 ∣ i then neg (flag d (2+b)) ||| pos (atom (d-1) (36+i/3+2*b) y) else 0)

def options (u d i k a b : Nat) : Clause :=
  if k = 0 then need u d i a b (neg (atom d i 1)) 0
  else if k = 1 then need u d i a b (neg (atom d i 2)) 0
  else if k = 2 then need u d i a b (neg (atom d i 2)) 1
  else if k < 6 then need u d i a b (low d i) (k-3)
  else top

def clauses (u d i j : Nat) : Clause :=
  if i = 108 ∧ Axis d then axisClauses d j
  else if i < 108 ∧ j < 3 then neg (atom d i j) ||| neg (atom d i ((j+1)%3))
  else if Active d i then
    if j = 3 ∧ ¬ 6 ∣ i then low d i
    else if j = 4 then low d i ||| pos (atom d (i-u) 0)
    else if j = 5 then low d i ||| pos (atom d (i-(5-u)) 0)
    else if 6 ≤ j ∧ j < 12 then edge u d i ((j-6)/2) ((j-6)%2)
    else if 12 ≤ j ∧ j < 27 then edge u d i ((j-12)/5) (2+(j-12)%5)
    else if 27 ≤ j ∧ j < 63 then options u d i ((j-27)/6) (((j-27)%6)/3) ((j-27)%3)
    else top
  else top

def choose : Nat → Clause
  | 0 => 0
  | q+1 => choose q ||| pos (pick q)

def shortage (q i j : Nat) : Clause :=
  if q < 36 ∧ j < i ∧ i < 5 then
    neg (pick q) ||| neg (atom 28 (36+q+i) 0) ||| neg (atom 28 (36+q+j) 0)
  else if q = 36 then choose 36
  else top

def input (u n : Nat) : Clause :=
  let d := (n-1)/8192
  let i := ((n-1)/64)%128
  let j := (n-1)%64
  if d < 36 then clauses u d i j
  else if d = 36 then shortage i (j/5) (j%5)
  else top

/-- A page of the input dictionary stores up to 64 indices in
twenty-bit slots. Every lookup still returns an instance of input. -/
def readInput (u : Nat) (keys : Book) (i : Nat) : Clause :=
  input u (((keys.get (i/64)).clause >>> (20*(i%64)))%0x100000)

def coding : Coding := ⟨0x10000,0x10000,0x8000,0xa000⟩

end IMark.Long.GrowthRough
