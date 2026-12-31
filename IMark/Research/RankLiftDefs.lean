import IMark.Research.Tracks

/-!
# Local tests for a permanent zero discrepancy in the {2,3} game

An adjacent pair of true zeros ending at heap `m` has phase `m+2`
modulo five. The two zeros are at phase minus two and phase plus two.
We use the most recent such pair and count how far back it is.

`Fault` lists the finite obstructions to lifting the phase to an integer.
The next files certify that none can occur far out in a permanently
disagreeing pair of traces. The statements here refer to actual heaps.
-/

namespace IMark.Long.Rank.Lift

def zeroAt (f : Nat → Nat) (m : Nat) : Bool := decide (f m = 0)

/-- Every three consecutive positions contain a disagreement with truth. -/
def Separate (a : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, a ≤ m → ∃ i, i < 3 ∧ zeroAt (value 2 3) (m+i) ≠ zeroAt f (m+i)

def Pair (m : Nat) : Prop :=
  zeroAt (value 2 3) m = true ∧ zeroAt (value 2 3) (m-1) = true

instance (m : Nat) : Decidable (Pair m) := by unfold Pair; infer_instance

/-- Distance from `n` to the last pair ending strictly before `n`. -/
structure Recent (n g : Nat) : Prop where
  pos : 1 ≤ g
  le : g ≤ 20
  hit : Pair (n-g)
  clear : ∀ j, 1 ≤ j → j < g → ¬ Pair (n-j)

/-- The unique representative in the interval from −2 to 2. -/
def bal (x : Int) := (x+2)%5 - 2

def base (s : Nat) := if s ≤ 3 then 2 else 3

def sign (s : Nat) : Int := if s ≤ 3 then 1 else -1

def topStep (s : Nat) : Bool := s == 1 || s == 2 || s == 4

def off (j : Nat) : Nat := if j = 0 then 0 else 1

/-- If `j=n%d`, this is the residue just before the update at `n`.
It equals the balanced representative of twice the main phase plus
(for halves) or minus (for thirds) the upstream phase. -/
def old (s j g h : Nat) : Int :=
  bal (2 * (2 + (j : Int) - g) + sign s * (2 + (off j : Int) - h))

def change (s g h : Nat) : Int :=
  if topStep s then 2 * bal g else sign s * bal h

def small (a : Int) : Prop := -2 ≤ a ∧ a ≤ 2

instance (a : Int) : Decidable (small a) := by unfold small; infer_instance

def jumpOK (g : Nat) : Prop := -1 ≤ bal g ∧ bal g ≤ 1

instance (g : Nat) : Decidable (jumpOK g) := by unfold jumpOK; infer_instance

def zone (s i : Nat) : Prop :=
  if s = 7 then i%5 = 1 ∨ i%5 = 2 else i%5 = 3 ∨ i%5 = 4

instance (s i : Nat) : Decidable (zone s i) := by unfold zone; infer_instance

def den : Nat → Nat
  | 0 => 36
  | 1 => 12
  | 2 => 4
  | 3 => 18
  | 4 => 6
  | 5 => 2
  | 6 => 9
  | 7 => 3
  | _ => 1

def parent (s : Nat) : Nat := if s ≤ 3 then 5 else 7

def rootRow (r : Nat) : Prop := r = 5 ∨ r = 7 ∨ r = 8

instance (r : Nat) : Decidable (rootRow r) := by unfold rootRow; infer_instance

/-- Modes 2 and 4 are main-row jumps. Modes 3 and 5 are upstream jumps
at exact multiples. A row of the final two tests is centred at one of
`n/2,n/3,n` and covers offsets −42 through 42. -/
inductive Fault (n : Nat) : Nat → Nat → Nat → Prop
  | gap (bad : ∀ i, 1 ≤ i → i ≤ 20 → ¬ Pair (n-i)) : Fault n 0 1 1
  | jump {g : Nat} (hg : Recent n g) (hit : Pair n) (bad : ¬ jumpOK g) : Fault n 1 g 1
  | link {s g h : Nat} (hs : 2 ≤ s ∧ s ≤ 5) (hg : Recent n g)
      (hh : Recent ((n-1)/base s + 1) h)
      (hit : if topStep s then Pair n else base s ∣ n ∧ Pair (n/base s))
      (bad : ¬ small (old s (n%base s) g h + change s g h)) : Fault n s g h
  | isolated (hz : zeroAt (value 2 3) n = true)
      (bad : ∀ i, i ≤ 70 → i%5 = 0 → ¬Pair (n-35+i) ∧ ¬Pair (n-35+i+1)) :
      Fault n 6 1 1
  | side {s : Nat} (hs : s = 7 ∨ s = 8) (hd : 6 ∣ n)
      (bad : ∀ r, rootRow r → ∀ i, i ≤ 84 →
        Pair (n/den r + i - 42) → zone s i) : Fault n s 1 1

/-- A single threshold suffices for every local test. -/
def Valid (n : Nat) : Prop := ∀ s g h, ¬ Fault n s g h

end IMark.Long.Rank.Lift
