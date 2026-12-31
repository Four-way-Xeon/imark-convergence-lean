import IMark.Research.RankLiftGeneral

/-!
# The local phase rules on a finite interval

The start and end of the interval constrain the root position n in
each test. Test inputs may lie outside it, as in the unbounded rules.
-/

namespace IMark.Long.Rank.Phase

open Lift

structure Band (P : Nat → Prop) (u : Nat) (mul bias : Int) (N M : Nat) : Prop where
  gap : ∀ n, N ≤ n → n ≤ M → ∃ g, Recent P n g
  jump : ∀ n g, N ≤ n → n ≤ M → Recent P n g → P n →
    -1 ≤ bal (mul*g) ∧ bal (mul*g) ≤ 1
  link : ∀ s n g h, 2 ≤ s ∧ s ≤ 5 → N ≤ n → n ≤ M →
    Recent P n g → Recent P ((n-1)/base s+1) h →
    (if topStep s then P n else base s ∣ n ∧ P (n/base s)) →
    small (old mul bias s (n%base s) g h + change mul s g h)
  isolated : ∀ n, N ≤ n → n ≤ M → value u (5-u) n = 0 →
    ∃ i, i ≤ 70 ∧ i%5 = 0 ∧ (P (n-35+i) ∨ P (n-35+i+(3-u)))
  side : ∀ n s, N ≤ n → n ≤ M → (s = 7 ∨ s = 8) → 6 ∣ n →
    ∃ r i, rootRow r ∧ i ≤ 84 ∧ P (n/den r+i-42) ∧ ¬ zone mul bias s i

end IMark.Long.Rank.Phase
