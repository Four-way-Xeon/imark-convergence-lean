import IMark.Research.Transfer14Check

/-!
# Inputs for a local inheritance lemma

Take 131 consecutive root positions. Atom P(d,i) means that the position
at offset i is divisible by d and has a true zero at its quotient. A(d,i)
records divisibility alone. The two candidate exceptions are at offsets
103 and 107, two steps either side of the centre 105.

The formula tests for an exception without its specified source. No
assumption is made about which residue modulo a power of six the first
position occupies.
-/

namespace IMark.Long.Waves14.Local

open Rank.Transfer.Check

def P (d i : Nat) := 1+131*d+i
def A (d i : Nat) := 11000+97*d+i%d

def small (d : Nat) : Prop :=
  d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 12 ∨
  d = 16 ∨ d = 18 ∨ d = 24

instance (d : Nat) : Decidable (small d) := by unfold small; infer_instance

def exposure (d i : Nat) (a : Nat → Nat → Nat) : Clause :=
  neg (A d i) ||| pos (P d i) ||| pos (P d (i-d)) ||| pos (P d (i-4*d)) |||
    pos (a (2*d) i) ||| pos (a (3*d) i)

def truth (d i j : Nat) : Clause :=
  if 0 < d ∧ d ≤ 81 ∧ i < 131 then
    let y := P d i
    match j with
    | 0 => neg y ||| pos (A d i)
    | 1 => if 5 ∣ i ∧ small d then neg y else top
    | 2 => if d ≤ i then neg y ||| neg (P d (i-d)) else top
    | 3 => if 4*d ≤ i then neg y ||| neg (P d (i-4*d)) else top
    | 4 => if d ≤ 27 then neg y ||| neg (P (2*d) i) else top
    | 5 => if d ≤ 27 then neg y ||| neg (P (3*d) i) else top
    | 6 => if d ≤ 27 ∧ 4*d ≤ i then exposure d i P else top
    | 7 => if d ≤ 32 ∧ 4*d ≤ i then exposure d i A else top
    | _ => top
  else top

def disj : List Nat → Clause
  | [] => 0
  | x::xs => pos x ||| disj xs

def occupancy (d : Nat) : Clause :=
  if 0 < d ∧ d ≤ 96 then disj ((List.range d).map (A d)) else top

def unique (d i j : Nat) : Clause :=
  if d ≤ 96 ∧ i < j ∧ j < d then neg (A d i) ||| neg (A d j) else top

def nested (d i j : Nat) : Clause :=
  if 0 < d ∧ d ≤ 96 ∧ 0 < j ∧ j ∣ d then neg (A d i) ||| pos (A (d/j) i)
  else top

def exception (j : Nat) : Clause :=
  if j = 0 then pos (P 1 103) ||| pos (P 1 107)
  else if j = 1 then neg (P 1 103) ||| neg (P 3 99)
  else neg (P 1 107) ||| neg (P 3 106)

def input (r : Nat) : Clause :=
  let k := (r-1)/32768
  let i := (r-1)/128%256
  let j := (r-1)%128
  if k < 82 then truth k i j
  else if k = 82 then occupancy i
  else if k < 180 then unique (k-83) i j
  else if k < 277 then nested (k-180) i j
  else if k = 300 then exception j
  else top

end IMark.Long.Waves14.Local
