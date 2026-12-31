import IMark.Blocks
import IMark.LongGame

/-! Verification of a consecutive prefix in independent bit blocks. -/

namespace IMark.Long

open Blocks Bits

variable {u v a m L : Nat} {p : Plane}

def prefixOK (u v L : Nat) (p : Plane) : Bool :=
  (List.range L).all fun j =>
    p j == flipLow width (sub v p j ||| sub u p j ||| divide p j)

private theorem block_eq (hu : 0 < u) (hv : u < v) (hw : v ≤ width)
    (h : prefixOK u v L p = true) {j i : Nat} (hj : j < L) (hi : i < width) :
    bit p (width*j+i) = true ↔ ¬ ∃ q ∈ moves u v (width*j+i), bit p q = true := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  rw [at_block p _ hi, he, flipLow_spec hi, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true, Bool.or_eq_true, sub_spec p j hw hi,
    sub_spec p j (show u ≤ width by omega) hi, divide_spec p j hi, or_assoc]
  by_cases hs : v ≤ width*j+i <;> by_cases hs' : u ≤ width*j+i <;>
    simp [moves, IMark.moves, hu, show 0 < v by omega, hs, hs']

theorem true_bits (hu : 0 < u) (hv : u < v) (hw : v ≤ width)
    (h : prefixOK u v L p = true) (hm : m < width * L) :
    bit p m = true ↔ value u v m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have he := block_eq hu hv hw h (Nat.div_lt_of_lt_mul hm)
      (Nat.mod_lt m (by decide : 0 < width))
    rw [Nat.div_add_mod] at he
    rw [he, value_eq u v m, mex_eq_zero_iff, List.mem_map]
    apply not_congr
    exact exists_congr fun q => and_congr_right fun hq =>
      ih q (smaller hq) (Nat.lt_trans (smaller hq) hm)

theorem read_divisions (hu : 0 < u) (hv : u < v) (hw : v ≤ width)
    (h : prefixOK u v L p = true) {i : Nat} (hi : i < width)
    (hm : a+i < 2 * (width * L)) :
    (read (divide p) a).testBit i = true ↔ 0 ∈ divValues u v (a+i) := by
  rw [read_bit _ _ hi]
  have he := divide_spec p ((a+i)/width) (Nat.mod_lt (a+i) (by decide : 0 < width))
  rw [Nat.div_add_mod] at he
  rw [bit, he, divValues, List.mem_map]
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  obtain ⟨d, _, hd, _, hdiv, rfl⟩ := mem_divisions.mp hq
  have := Nat.mul_div_cancel' hdiv
  have := Nat.mul_le_mul_right ((a+i)/d) (show 2 ≤ d by omega)
  exact true_bits hu hv hw h (by omega)

end IMark.Long
