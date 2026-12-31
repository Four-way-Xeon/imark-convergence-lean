import IMark.Bits

/-!
# Bit spreading by parallel shifts

Starting with one block, split every block in two simultaneously.
After k stages each original bit has a block of its own. This variant
of `spread` makes it practical to check million-heap prefixes inside
the kernel. Its specification is the same as the simpler recursive
implementation used in the small witnesses.
-/

namespace IMark.Bits

/-- The low w bits of each of 2^k blocks of length b. -/
def bands (b w : Nat) : Nat → Nat
  | 0 => (1 <<< w) - 1
  | k+1 =>
    let m := bands b w k
    m ||| (m <<< (b * 2 ^ k))

private theorem bands_spec {b w i : Nat} (hw : w ≤ b) (hi : i < b) (k j : Nat) :
    (bands b w k).testBit (b * j + i) = true ↔ j < 2 ^ k ∧ i < w := by
  induction k generalizing j with
  | zero =>
    rw [bands, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    by_cases hj : j = 0
    · simp [hj]
    · have := Nat.mul_le_mul_left b (show 1 ≤ j by omega)
      simp only [Nat.mul_one, Nat.pow_zero] at *
      omega
  | succ k ih =>
    rw [bands, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.pow_succ]
    by_cases hj : j < 2 ^ k
    · have hlt := Nat.mul_le_mul_left b (show j + 1 ≤ 2 ^ k by omega)
      rw [Nat.mul_succ] at hlt
      omega
    · obtain ⟨q, he⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
      have hp : b * j + i = b * 2 ^ k + (b * q + i) := by
        rw [he, Nat.mul_add, Nat.add_assoc]
      rw [hp, Nat.add_sub_cancel_left, ih]
      omega

/-- Width-w groups are separated by gaps of width (d-1)w.
Only the first 2^k input groups are used. -/
def striped (d : Nat) : Nat → Nat → Nat → Nat
  | 0, w, x => x % (1 <<< w)
  | k+1, w, x =>
    let y := striped d k (2*w) x
    (y ||| (y <<< (d*w - w))) &&& bands (d*w) w (k+1)

private theorem even_slot {d w i : Nat} (hd : 2 ≤ d) (hi : i < w)
    {x y k : Nat} (j : Nat)
    (ih : ∀ j i, i < d * (2*w) →
      (y.testBit (d * (2*w) * j + i) = true ↔
        j < 2 ^ k ∧ i < 2*w ∧ x.testBit (2*w*j + i) = true)) :
    (y ||| (y <<< (d*w - w))).testBit (d*w*(2*j) + i) = true ↔
      j < 2 ^ k ∧ x.testBit (w*(2*j) + i) = true := by
  have hw := Nat.mul_le_mul_right w hd
  have hw' : d * (2*w) = 2 * (d*w) := by ac_rfl
  have hpos : d*w*(2*j) = d*(2*w)*j := by ac_rfl
  rw [hpos, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, ih j i (by omega), show w*(2*j) = 2*w*j by ac_rfl]
  cases j with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add]
    simp [show i < 2 * w by omega, show ¬ i ≥ d*w-w by omega]
  | succ j =>
    have he : d*(2*w)*(j+1) + i - (d*w-w) = d*(2*w)*j + (d*w+w+i) := by
      rw [Nat.mul_succ]
      omega
    rw [he, ih j (d*w+w+i) (by omega)]
    simp [show i < 2 * w by omega, show ¬ d*w+w+i < 2*w by omega]

private theorem odd_slot {d w i : Nat} (hd : 2 ≤ d) (hi : i < w)
    {x y k : Nat} (j : Nat)
    (ih : ∀ j i, i < d * (2*w) →
      (y.testBit (d * (2*w) * j + i) = true ↔
        j < 2 ^ k ∧ i < 2*w ∧ x.testBit (2*w*j + i) = true)) :
    (y ||| (y <<< (d*w - w))).testBit (d*w*(2*j+1) + i) = true ↔
      j < 2 ^ k ∧ x.testBit (w*(2*j+1) + i) = true := by
  have hw := Nat.mul_le_mul_right w hd
  have hw' : d * (2*w) = 2 * (d*w) := by ac_rfl
  have hpos : d*w*(2*j+1) + i = d*(2*w)*j + (d*w+i) := by
    rw [Nat.mul_succ, Nat.add_assoc, show d*w*(2*j) = d*(2*w)*j by ac_rfl]
  have he : d*(2*w)*j + (d*w+i) - (d*w-w) = d*(2*w)*j + (w+i) := by omega
  rw [hpos, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, ih j (d*w+i) (by omega), he, ih j (w+i) (by omega),
    Nat.mul_succ w, Nat.add_assoc, show w*(2*j) = 2*w*j by ac_rfl]
  simp [show ¬ d*w+i < 2*w by omega, show w+i < 2*w by omega,
    show d*(2*w)*j + (d*w+i) ≥ d*w-w by omega]

theorem striped_spec {d : Nat} (hd : 2 ≤ d) (k x w j i : Nat) (hi : i < d*w) :
    (striped d k w x).testBit (d*w*j+i) = true ↔
      j < 2 ^ k ∧ i < w ∧ x.testBit (w*j+i) = true := by
  induction k generalizing w j i with
  | zero =>
    rw [striped, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq, Nat.pow_zero]
    by_cases hj : j = 0
    · simp [hj]
    · have h₁ := Nat.mul_le_mul_right w hd
      have h₂ := Nat.mul_le_mul_left (d*w) (show 1 ≤ j by omega)
      rw [Nat.mul_one] at h₂
      simp [show ¬ d*w*j+i < w by omega, show ¬ j < 1 by omega]
  | succ k ih =>
    have h₁ := Nat.mul_le_mul_right w hd
    rw [striped, Nat.testBit_and, Bool.and_eq_true,
      bands_spec (by omega : w ≤ d*w) hi]
    by_cases h : i < w
    case neg => simp [h]
    have cases_j : ∃ j', j = 2*j' ∨ j = 2*j'+1 := ⟨j/2, by omega⟩
    obtain ⟨r, hr | hr⟩ := cases_j
    · subst j
      rw [even_slot hd h r (ih (2*w)), Nat.pow_succ]
      simp [h, show 2*r < 2^k*2 ↔ r < 2^k by omega, and_comm]
    · subst j
      rw [odd_slot hd h r (ih (2*w)), Nat.pow_succ]
      simp [h, show 2*r+1 < 2^k*2 ↔ r < 2^k by omega, and_comm]

/-- The parallel implementation has the same semantics as `spread`. -/
theorem striped_eq_spread {d : Nat} (hd : 2 ≤ d) (k x : Nat) :
    striped d k 1 x = spread d k x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hp : 0 < d := by omega
  have he := striped_spec hd k x 1 (i / d) (i % d) (by simpa using Nat.mod_lt i hp)
  simp only [Nat.mul_one, Nat.one_mul] at he
  rw [Nat.div_add_mod] at he
  apply Bool.eq_iff_iff.mpr
  rw [he, spread_spec hp, Nat.div_lt_iff_lt_mul hp, Nat.mul_comm (2^k)]
  by_cases h : d ∣ i
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · have hh : ¬ i % d < 1 := fun he => h (Nat.dvd_of_mod_eq_zero (by omega))
    simp [h, hh]

end IMark.Bits
