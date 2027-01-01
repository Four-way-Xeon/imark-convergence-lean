import IMark.Research.Reverse23Clause

/-!
# A direct outcome decoder for the second game

The decision diagram was obtained by interpolation from a resolution
proof comparing two independent copies of the game. Reverse23Proof
and Reverse23Decoder verify it on a single copy from the game rules.

At the anchor x, the 18 allowed offsets are
* 3x plus −26, 3, 9, 10, 12 or 30, and
* 2x plus −28, −24, −11, −6, −2, 0, 1, 2, 10, 18, 22 or 34.
A run follows at most 16 edges before reaching a terminal.
-/

namespace IMark.Long.Reverse23.Program

open Rank.Transfer.Check

/-- Entries 0 and 1 are terminals. Entry i+2 reads a digit and jumps
to the second or third component according to that digit. -/
def nodes : List (Nat × Nat × Nat) :=
  [(16,1,0), (5,2,0), (17,3,2), (15,4,3), (0,5,2),
   (17,2,3), (15,4,7), (0,0,8), (3,6,9), (4,10,0),
   (2,11,0), (9,1,12), (8,13,1), (4,1,0), (9,1,15),
   (8,16,1), (1,14,17), (9,0,1), (8,16,19), (14,18,20),
   (9,1,0), (16,0,1), (17,23,1), (7,1,24), (9,25,1),
   (6,26,1), (8,22,27), (2,15,0), (9,25,29), (8,30,19),
   (14,28,31), (11,21,32), (14,17,20), (13,33,34), (15,24,0),
   (4,36,0), (9,0,29), (8,29,38), (14,37,39), (11,0,40),
   (14,17,39), (11,34,42), (13,41,43), (12,35,44), (10,45,0)]

def entry (i : Nat) := nodes.getD (i-2) (0,0,0)

private def heights : List Nat :=
  [0,0,1,2,3,4,5,3,4,5,6,7,8,9,10,1,2,3,11,1,3,12,1,1,2,3,4,5,6,2,4,5,7,13,4,14,3,4,3,4,5,6,5,6,7,15,16]

def height (i : Nat) := heights.getD i 0

/-- Indices 0 through 5 refer to the triple row. The remaining 12
observations refer to the double row. -/
def run (read : Nat → Bool) : Nat → Nat → Bool
  | 0,i => i == 1
  | fuel+1,i =>
    if i < 2 then i == 1
    else
      let e := entry i
      run read fuel (if read e.1 then e.2.2 else e.2.1)

def predict (read : Nat → Bool) := run read 16 46

theorem table (i : Nat) (hi : i < 47) :
    height i ≤ 16 ∧ (2 ≤ i →
      let e := entry i
      e.1 < 18 ∧ e.2.1 < i ∧ e.2.2 < i ∧
      height e.2.1 < height i ∧ height e.2.2 < height i) := by
  have data : ∀ i : Fin 47, height i.val ≤ 16 ∧ (2 ≤ i.val →
      let e := entry i.val
      e.1 < 18 ∧ e.2.1 < i.val ∧ e.2.2 < i.val ∧
      height e.2.1 < height i.val ∧ height e.2.2 < height i.val) := by decide +kernel
  exact data ⟨i,hi⟩

variable {i k l : Nat} {read : Nat → Bool}

private theorem stable (hi : i < 47) (hk : height i ≤ k) (hl : height i ≤ l) :
    run read k i = run read l i := by
  induction k generalizing l i with
  | zero =>
    by_cases h : i < 2
    · cases l <;> simp [run,h]
    obtain ⟨_,_,_,_,_⟩ := (table i hi).2 (by omega)
    omega
  | succ k ih =>
    by_cases h : i < 2
    · cases l <;> simp [run,h]
    obtain ⟨_,l₁,l₂,h₁,h₂⟩ := (table i hi).2 (by omega)
    cases l with
    | zero => omega
    | succ l =>
      simp only [run,ite_eq_right h]
      split <;> exact ih (by omega) (by omega) (by omega)

theorem advance (hi : 2 ≤ i) (bound : i < 47) :
    run read 16 i =
      if read (entry i).1 then run read 16 (entry i).2.2 else run read 16 (entry i).2.1 := by
  have ok := (table i bound).1
  rw [stable (read := read) bound ok (by omega : height i ≤ 17)]
  rw [show (17 : Nat)=16+1 by decide,run,ite_eq_right (by omega : ¬ i < 2)]
  dsimp only
  split <;> rfl

/-- The argument x is the positive aligned anchor itself. -/
def query (x i : Nat) :=
  if i < 6 then 3*x + triple.getD i 0 - 60
  else 2*x + twice.getD (i-6) 0 - 60

/-- Given an outcome oracle, make at most 16 calls to 18 possible
positions. This definition never asks for a quotient below x. -/
def decode (oracle : Nat → Bool) (x : Nat) :=
  predict (fun i => oracle (query x i))

theorem has_range {x : Nat} (hx : 1296 ≤ x) {j : Nat} (hj : j < 18) :
    2*x-28 ≤ query x j ∧ query x j ≤ 3*x+30 := by
  have bounds : ∀ i : Fin 18,
      (i.val < 6 → 34 ≤ triple.getD i.val 0 ∧ triple.getD i.val 0 ≤ 90) ∧
      (6 ≤ i.val → 32 ≤ twice.getD (i.val-6) 0 ∧ twice.getD (i.val-6) 0 ≤ 94) :=
    by decide +kernel
  obtain ⟨high,low⟩ := bounds ⟨j,hj⟩
  dsimp only at high low
  rw [query]
  split
  · have := high (by omega)
    omega
  have := low (by omega)
  omega

private theorem run_congr {other : Nat → Bool} (h : ∀ j < 18, read j = other j)
    (hi : i < 47) : run read k i = run other k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    by_cases small : i < 2
    · simp [run,small]
    obtain ⟨visible,lo,up,_,_⟩ := (table i hi).2 (by omega)
    simp only [run,ite_eq_right small,h _ visible]
    split <;> exact ih (by omega)

/-- Only the 18 displayed inputs matter, even for arbitrary oracles. -/
theorem decode_congr {x y : Nat} {f g : Nat → Bool}
    (h : ∀ j < 18, f (query x j) = g (query y j)) : decode f x = decode g y :=
  run_congr h (by decide)

/-- Input variables describe one genuine quotient tower. Wires
numbered 5000 and above describe the decision diagram. -/
def signal (i : Nat) :=
  if i < 6 then atom 29 (triple.getD i 0) else atom 34 (twice.getD (i-6) 0)
def wire (i : Nat) := 5000+i

def branch (i j : Nat) : Clause :=
  if i < 2 ∨ 46 < i then top
  else
    let e := entry i
    let s := signal e.1
    if j = 0 then neg s ||| neg (wire i) ||| pos (wire e.2.2)
    else if j = 1 then neg s ||| pos (wire i) ||| neg (wire e.2.2)
    else if j = 2 then pos s ||| neg (wire i) ||| pos (wire e.2.1)
    else pos s ||| pos (wire i) ||| neg (wire e.2.1)

def goal (j : Nat) : Clause :=
  if j = 0 then neg 1
  else if j = 1 then neg (wire 0)
  else if j = 2 then pos (wire 1)
  else if j = 3 then pos (atom 28 59) ||| pos (wire 46)
  else neg (atom 28 59) ||| neg (wire 46)

def input (n : Nat) : Clause :=
  let r := (n-1)/32768
  let t := (n-1)/128%256
  let j := (n-1)%128
  if r < 36 then row r t j
  else if r = 36 then branch t j
  else goal j

end IMark.Long.Reverse23.Program
