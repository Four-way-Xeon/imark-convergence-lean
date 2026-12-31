import IMark.Research.RankLiftDefs

/-!
# Common local interface for the two phase lifts

`P m` marks a pair of true zeros ending at `m`. The class of the pair is
`mul*m + bias` modulo five. In either game a pair that contains a multiple
of five has centred class +2 or −2.
-/

namespace IMark.Long.Rank.Phase

open Lift

structure Recent (P : Nat → Prop) (n g : Nat) : Prop where
  pos : 1 ≤ g
  le : g ≤ 20
  hit : P (n-g)
  clear : ∀ j, 1 ≤ j → j < g → ¬ P (n-j)

def old (mul bias : Int) (s j g h : Nat) : Int :=
  bal (2 * (mul * ((j : Int) - g) + bias) +
    sign s * (mul * ((off j : Int) - h) + bias))

def change (mul : Int) (s g h : Nat) : Int :=
  if topStep s then 2 * bal (mul*g) else sign s * bal (mul*h)

def zone (mul bias : Int) (s i : Nat) : Prop :=
  let x := (mul * ((i : Int) - 42) + bias) % 5
  if s = 7 then x = 1 ∨ x = 2 else x = 3 ∨ x = 4

instance (mul bias : Int) (s i : Nat) : Decidable (zone mul bias s i) := by
  unfold zone
  dsimp only
  infer_instance

structure Rules (P : Nat → Prop) (u : Nat) (mul bias : Int) (N : Nat) : Prop where
  gap : ∀ n, N ≤ n → ∃ g, Recent P n g
  jump : ∀ n g, N ≤ n → Recent P n g → P n →
    -1 ≤ bal (mul*g) ∧ bal (mul*g) ≤ 1
  link : ∀ s n g h, 2 ≤ s ∧ s ≤ 5 → N ≤ n →
    Recent P n g → Recent P ((n-1)/base s+1) h →
    (if topStep s then P n else base s ∣ n ∧ P (n/base s)) →
    small (old mul bias s (n%base s) g h + change mul s g h)
  isolated : ∀ n, N ≤ n → value u (5-u) n = 0 →
    ∃ i, i ≤ 70 ∧ i%5 = 0 ∧ (P (n-35+i) ∨ P (n-35+i+(3-u)))
  side : ∀ n s, N ≤ n → (s = 7 ∨ s = 8) → 6 ∣ n →
    ∃ r i, rootRow r ∧ i ≤ 84 ∧ P (n/den r+i-42) ∧ ¬ zone mul bias s i

end IMark.Long.Rank.Phase
