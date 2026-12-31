import IMark.Game

/-!
# Checking many follower sets in parallel

Bit i of a natural number represents a fact about heap i. This file
implements propagation from children to parents and proves its meaning
one bit at a time. It is used only for finite lower-bound witnesses.
-/

namespace IMark.Bits

variable {d i s n k x : Nat} {D : List Nat}

/-- Spread the low 2^k bits of x, sending bit q to bit d*q.
Split the input in half to keep the recursion depth logarithmic. -/
def spread (d : Nat) : Nat → Nat → Nat
  | 0, x => x % 2
  | k + 1, x =>
    let w := 2 ^ k
    spread d k (x % (2 ^ w)) ||| (spread d k (x >>> w) <<< (d * w))

theorem spread_spec (hd : 0 < d) (k x i : Nat) :
    (spread d k x).testBit i = true ↔
      i < d * 2 ^ k ∧ d ∣ i ∧ x.testBit (i / d) = true := by
  induction k generalizing x i with
  | zero =>
    rw [spread, show 2 = 2 ^ 1 by decide, Nat.testBit_mod_two_pow]
    by_cases he : i = 0
    · subst i
      simp [hd]
    · have hn : ¬ (i < d ∧ d ∣ i) := by
        rintro ⟨hi, hdiv⟩
        have := Nat.le_of_dvd (show 0 < i by omega) hdiv
        omega
      simp [show ¬ i < 1 by omega]
      omega
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, Nat.testBit_mod_two_pow,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight, Nat.pow_succ, ← Nat.mul_assoc]
    by_cases h : i < d * 2 ^ k
    · have hdiv := Nat.div_lt_of_lt_mul h
      simp [h, show ¬ i ≥ d * 2 ^ k by omega, hdiv,
        show i < d * 2 ^ k * 2 by omega]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [Nat.add_sub_cancel_left, Nat.mul_add_div hd,
        ← Nat.dvd_add_iff_right (Nat.dvd_mul_right d (2 ^ k))]
      have hlt : d * 2 ^ k + j < d * 2 ^ k * 2 ↔ j < d * 2 ^ k := by omega
      simp [h, hlt]

/-- Division signals. Condition `m > 0` is handled at the end. -/
def divBits (D : List Nat) (k x : Nat) : Nat :=
  D.foldr (fun d acc => if 1 < d then spread d k x ||| acc else acc) 0

theorem divBits_spec (hi : i < 2 * 2 ^ k) (D : List Nat) (x : Nat) :
    (divBits D k x).testBit i = true ↔
      ∃ d ∈ D, 1 < d ∧ d ∣ i ∧ x.testBit (i / d) = true := by
  induction D with
  | nil => simp [divBits]
  | cons d ds ih =>
    change (if 1 < d then spread d k x ||| divBits ds k x else divBits ds k x).testBit i = true ↔ _
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    split
    · rename_i hd
      have hmul := Nat.mul_le_mul_right (2 ^ k) (show 2 ≤ d by omega)
      rw [Nat.testBit_or, Bool.or_eq_true, spread_spec (by omega), ih]
      simp [hd, show i < d * 2 ^ k by omega]
    · rename_i hd
      simp [hd, ih]

/-- A 1 at m means some legal move has a 1 at its target. Shifting
right and then left by one clears the spurious division at heap zero. -/
def signals (s : Nat) (D : List Nat) (k x : Nat) : Nat :=
  (x <<< s) ||| ((divBits D k x >>> 1) <<< 1)

theorem signals_spec (hs : 0 < s) (hi : i < 2 ^ k) (D : List Nat) (x : Nat) :
    (signals s D k x).testBit i = true ↔
      ∃ q ∈ moves s D i, x.testBit q = true := by
  have hdiv : ((divBits D k x >>> 1) <<< 1).testBit i = true ↔
      ∃ q ∈ divisions D i, x.testBit q = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
    by_cases hp : 0 < i
    · rw [show 1 + (i - 1) = i by omega, divBits_spec (show i < 2 * 2 ^ k by omega)]
      constructor
      · rintro ⟨_, d, hd, hd', hdv, hx⟩
        exact ⟨_, mem_divisions.mpr ⟨d, hd, hd', hp, hdv, rfl⟩, hx⟩
      · rintro ⟨q, hq, hx⟩
        obtain ⟨d, hd, hd', _, hdv, rfl⟩ := mem_divisions.mp hq
        exact ⟨hp, d, hd, hd', hdv, hx⟩
    · simp [show i = 0 by omega, mem_divisions]
  rw [signals, Nat.testBit_or, Bool.or_eq_true, hdiv, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases hl : s ≤ i <;> simp [moves, hs, hl]

end IMark.Bits
