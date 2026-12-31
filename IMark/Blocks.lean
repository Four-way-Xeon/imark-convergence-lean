import IMark.Scatter
import IMark.Certificate

/-!
# Reading certificate planes in small blocks

Block boundaries are multiples of six, so both division grids start
at offset zero. Any interval of one block's length can be read from
at most two adjacent blocks. No large intermediate bit strings are
needed for cross-checking the long witnesses.
-/

namespace IMark.Blocks

open Bits

abbrev width : Nat := 49152
abbrev Plane := Nat → Nat

def low : Nat := (1 <<< width) - 1

def bit (p : Plane) (m : Nat) := (p (m / width)).testBit (m % width)

def read (p : Plane) (a : Nat) : Nat :=
  let j := a / width
  ((p j &&& low) ||| (p (j+1) <<< width)) >>> (a % width)

variable {i d s : Nat}

theorem at_block (p : Plane) (j : Nat) (hi : i < width) :
    bit p (width*j+i) = (p j).testBit i := by
  unfold bit
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hi, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem read_bit (p : Plane) (a : Nat) (hi : i < width) :
    (read p a).testBit i = bit p (a + i) := by
  have mask (w j : Nat) : ((1 <<< w : Nat)-1).testBit j = decide (j < w) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  have mask' := mask width
  change ∀ j, low.testBit j = decide (j < width) at mask'
  simp only [read, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, mask']
  by_cases h : a % width + i < width
  · rw [show a+i = width*(a / width) + (a % width+i) by unfold width; omega, at_block p _ h]
    simp [h, Nat.not_le.mpr h]
  · have h' : a % width + i - width < width := by unfold width at *; omega
    rw [show a+i = width*(a / width + 1) + (a % width+i-width) by unfold width at *; omega,
      at_block p _ h']
    simp [h, Nat.le_of_not_lt h]

/-- Signals from one subtraction, including the boundary at zero. -/
def sub (s : Nat) (p : Plane) (j : Nat) : Nat :=
  if j = 0 then read p 0 <<< s else read p (width*j - s)

theorem sub_spec (p : Plane) (j : Nat) (hs : s ≤ width) (hi : i < width) :
    (sub s p j).testBit i = true ↔ s ≤ width*j+i ∧ bit p (width*j+i-s) = true := by
  unfold sub
  split
  · rename_i he
    subst j
    rw [Nat.testBit_shiftLeft, read_bit p 0 (by omega : i-s < width)]
    simp
  · rw [read_bit p _ hi]
    have h : s ≤ width*j := by unfold width at *; omega
    rw [show width*j - s + i = width*j + i - s by omega]
    simp [show s ≤ width*j+i by omega]

/-- Division by d, on a grid starting at a multiple of d. -/
private def grid (d : Nat) (p : Plane) (j : Nat) : Nat :=
  striped d 15 1 (read p (width*j / d))

private theorem grid_spec (hd : 2 ≤ d) (hdw : d ∣ width) (p : Plane) (j : Nat)
    (hi : i < width) :
    (grid d p j).testBit i = true ↔ d ∣ width*j+i ∧ bit p ((width*j+i)/d) = true := by
  have hlt : i < d * 2 ^ 15 := by
    have := Nat.mul_le_mul_right 32768 hd
    unfold width at hi
    omega
  have hiq : i / d < width := Nat.lt_of_le_of_lt (Nat.div_le_self i d) hi
  have hbase : d ∣ width*j := Nat.dvd_mul_right_of_dvd hdw j
  have he : (width*j+i)/d = width*j/d + i/d := by
    obtain ⟨q, hq⟩ := hbase
    rw [hq, Nat.mul_add_div (by omega), Nat.mul_div_cancel_left _ (by omega)]
  rw [grid, striped_eq_spread hd, spread_spec (by omega), read_bit p _ hiq, he,
    ← Nat.dvd_add_iff_right hbase]
  simp [hlt]

def divide (p : Plane) (j : Nat) : Nat :=
  let v := grid 2 p j ||| grid 3 p j
  if j = 0 then (v >>> 1) <<< 1 else v

theorem divide_spec (p : Plane) (j : Nat) (hi : i < width) :
    (divide p j).testBit i = true ↔
      ∃ q ∈ divisions [2, 3] (width*j+i), bit p q = true := by
  have pos : (divide p j).testBit i = true ↔ 0 < width*j+i ∧
      (grid 2 p j ||| grid 3 p j).testBit i = true := by
    unfold divide
    split
    · rename_i he
      subst j
      by_cases h0 : i = 0
      · simp [h0]
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, show 1 + (i-1) = i by omega]
      simp [show 1 ≤ i by omega, show 0 < i by omega]
    · simp [show 0 < width*j+i by unfold width at *; omega]
  rw [pos, Nat.testBit_or, Bool.or_eq_true, grid_spec (by decide) (by decide) _ _ hi,
    grid_spec (by decide) (by decide) _ _ hi]
  constructor
  · rintro ⟨hpos, h | h⟩
    · exact ⟨_, mem_divisions.mpr ⟨2, by decide, by decide, hpos, h.1, rfl⟩, h.2⟩
    · exact ⟨_, mem_divisions.mpr ⟨3, by decide, by decide, hpos, h.1, rfl⟩, h.2⟩
  · rintro ⟨q, hq, hb⟩
    obtain ⟨d, hd, _, hp, hv, rfl⟩ := mem_divisions.mp hq
    simp at hd
    rcases hd with rfl | rfl
    · exact ⟨hp, Or.inl ⟨hv, hb⟩⟩
    · exact ⟨hp, Or.inr ⟨hv, hb⟩⟩

end IMark.Blocks
