import IMark.Research.Transfer14BalanceClause
import IMark.Research.Density

/-!
# Soundness of the common eight-literal count encoding

The first s literals are negated. If their eight indicators sum to two,
then each seven-element subset contains a true literal and no three
distinct literals can all be true.
-/

namespace IMark.Long.Rank.Phase14.Balance

open Transfer.Check Density

def digit (x : Env) (f : Nat → Nat) (s i : Nat) : Nat :=
  (if i < s then !(x (f i)) else x (f i)).toNat

variable {x : Env} {f : Nat → Nat} {s i j a b c n : Nat}

private theorem digit_cap (x : Env) (f : Nat → Nat) (s i : Nat) :
    digit x f s i ≤ 1 := by
  unfold digit
  split <;> cases x (f i) <;> decide

private theorem yes_iff : Holds x (yes f s i) ↔ digit x f s i = 1 := by
  unfold yes digit
  split <;> simp only [holds_neg, holds_pos] <;> cases x (f i) <;> decide

private theorem no_iff : Holds x (no f s i) ↔ digit x f s i = 0 := by
  unfold no digit
  split <;> simp only [holds_neg, holds_pos] <;> cases x (f i) <;> decide

private theorem low (h : ¬ Holds x (except f s j n)) :
    total (digit x f s) 0 n ≤ if j < n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [except, holds_union, not_or] at h
    have ht := ih h.2
    rw [total_add, Nat.zero_add, total, total, Nat.add_zero]
    by_cases he : n = j
    · have := digit_cap x f s n
      split at ht <;> split <;> omega
    · have hh := h.1
      rw [ite_eq_right he,yes_iff] at hh
      have := digit_cap x f s n
      split at ht <;> split <;> omega

private theorem split_at (g : Nat → Nat) (hl : a ≤ i) (hr : i < a+n) :
    total g a n = total g a (i-a) + (g i + total g (i+1) (a+n-i-1)) := by
  rw [show n = i-a + (a+n-i-1+1) by omega, total_add, Nat.add_sub_of_le hl, total]
  congr 3
  omega

private theorem three (g : Nat → Nat) (hab : a < b) (hbc : b < c) (hc : c < 8) :
    g a + g b + g c ≤ total g 0 8 := by
  rw [split_at g (Nat.zero_le a) (by omega),
    split_at (a := a+1) (i := b) g (by omega) (by omega), split_at (a := b+1) (i := c) g (by omega) (by omega)]
  omega

theorem atMostTwo_ok (h : total (digit x f s) 0 8 ≤ 2) (j : Nat) :
    Holds x (atMostTwo f s j) := by
  unfold atMostTwo
  dsimp only
  split
  · rename_i hh
    have := three (digit x f s) hh.1 hh.2 (by omega)
    simp only [holds_union,no_iff]
    omega
  · exact holds_top

theorem exactlyTwo_ok (h : total (digit x f s) 0 8 = 2) (j : Nat) :
    Holds x (exactlyTwo f s j) := by
  unfold exactlyTwo
  split
  · apply Classical.byContradiction
    intro he
    have := low he
    split at this <;> omega
  · exact atMostTwo_ok (Nat.le_of_eq h) _

end IMark.Long.Rank.Phase14.Balance
