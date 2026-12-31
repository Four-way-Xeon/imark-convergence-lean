import IMark.Research.PairedBook23

/-!
# The forced paired profile on five consecutive scales

This file interprets the finite diagram in the true game. It uses one
hypothetical failure of the stated conclusion, with no guess or
assumed continuation of a trace. Each of the five base rows has a
zero somewhere on the central progression and a nonzero left endpoint.
-/

namespace IMark.Long.Paired23

open Tracks

namespace Local

open Rank.Transfer.Check

structure Witness where
  X : Nat
  p : Nat
  divisible : 10*3^5 ∣ X
  large : 16200 ≤ X
  range : p < 8
  profiles : ∀ j, j < 5 → HalfProfile (X/3^j) p
  seen : ∀ j, j < 5 → Active (X/3^j)
  fails : ¬ Forced X p

namespace Witness

variable (x : Witness) {r i j k : Nat}

def center (r : Nat) := if r < 6 then x.X/3^r else 2*(x.X/3^(r-6))
def heap (r i : Nat) := x.center r + i - 120
def zero (r i : Nat) : Bool := decide (value 2 3 (x.heap r i) = 0)

def val (r i : Nat) : Bool :=
  if r = 12 then expected x.p i
  else if r = 13 then x.p == i
  else x.zero r i

def env (a : Nat) := x.val ((a-1)/256) ((a-1)%256)

private theorem at_cell (r : Nat) (hi : i < 256) : x.env (cell r i) = x.val r i := by
  unfold env cell
  congr 1 <;> omega

private theorem game (hr : r < 12) (hi : i < 256) :
    x.env (cell r i) = decide (value 2 3 (x.heap r i) = 0) := by
  rw [x.at_cell _ hi, val, ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

private theorem selected (hi : i < 256) : x.env (pick i) = (x.p == i) := by
  rw [pick, x.at_cell _ hi]
  rfl

private theorem base (hj : j < 5) : 200 ≤ x.X/3^j ∧ 6 ∣ x.X/3^j := by
  have hd : 2430 ∣ x.X := x.divisible
  have hx := x.large
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.reducePow] <;> omega

private theorem bounds (hr : valid r) : 200 ≤ x.center r ∧ 6 ∣ x.center r := by
  unfold center
  rcases hr with h | h
  · rw [ite_eq_left (by omega)]
    exact x.base h
  rw [ite_eq_right (by omega)]
  have := x.base (j := r-6) (by omega)
  omega

private theorem next (hr : valid r) : x.center (r+1) = x.center r/3 := by
  unfold center
  rcases hr with h|h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show r+1-6 = r-6+1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have := x.base (j := r-6) (by omega)
  omega

private theorem half_ok (hr : valid r) (h₀ : 20 ≤ i) (h₁ : i ≤ 220) (he : 2 ∣ i) :
    x.env (half r i) = decide (value 2 3 (x.heap r i/2) = 0) := by
  unfold half
  split
  · rename_i ht
    rw [x.at_cell _ (by omega)]
    change expected x.p i = _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, heap, center, ite_eq_left (by omega)]
    exact (x.profiles r ht i h₀ h₁ he).symm
  · rename_i ht
    unfold valid at hr
    rw [x.game (by omega) (by omega), heap, heap, center, center,
      ite_eq_left (by omega), ite_eq_right (by omega)]
    have := x.base (j := r-6) (by omega)
    rw [show x.X/3^(r-6)+(i/2+60)-120 = (2*(x.X/3^(r-6))+i-120)/2 by omega]

private theorem third_ok (hr : valid r) (h₁ : i ≤ 220) (he : 3 ∣ i) :
    x.env (third r i) = decide (value 2 3 (x.heap r i/3) = 0) := by
  have hr' : r+1 < 12 := by unfold valid at hr; omega
  rw [third, x.game hr' (by omega), heap, heap, x.next hr]
  have := x.bounds hr
  rw [show x.center r/3+(i/3+80)-120 = (x.center r+i-120)/3 by omega]

private theorem row_ok (hr : valid r) (h₀ : 20 ≤ i) (h₁ : i ≤ 220) (j : Nat) :
    Holds x.env (row r i j) := by
  have hr' : r < 12 := by unfold valid at hr; omega
  have hb := x.bounds hr
  have hh : 3 ≤ x.heap r i := by unfold heap; omega
  have h₂ : 2 ∣ x.heap r i ↔ 2 ∣ i := by unfold heap; omega
  have h₃ : 3 ∣ x.heap r i ↔ 3 ∣ i := by unfold heap; omega
  have a : x.heap r (i-2) = x.heap r i-2 := by unfold heap; omega
  have b : x.heap r (i-3) = x.heap r i-3 := by unfold heap; omega
  unfold row
  dsimp only
  split
  · simp only [holds_union, holds_pos, x.game hr' (show i < 256 by omega),
      x.game hr' (show i-2 < 256 by omega), x.game hr' (show i-3 < 256 by omega),
      a, b, decide_eq_true_eq]
    by_cases hz : value 2 3 (x.heap r i) = 0
    · exact .inl (.inl (.inl (.inl hz)))
    by_cases hu : value 2 3 (x.heap r i-2) = 0
    · exact .inl (.inl (.inl (.inr hu)))
    by_cases hv : value 2 3 (x.heap r i-3) = 0
    · exact .inl (.inl (.inr hv))
    rcases gate_cases (gate_of_ne (by decide) (by decide) hh hz hv hu) with ⟨hd,he⟩ | ⟨hd,he⟩
    · have ht := h₂.mp hd
      left; right
      rwa [ite_eq_left ht, holds_pos, x.half_ok hr h₀ h₁ ht, decide_eq_true_eq]
    · have ht := h₃.mp hd
      right
      rwa [ite_eq_left ht, holds_pos, x.third_ok hr h₁ ht, decide_eq_true_eq]
  split
  · rw [holds_union, holds_neg, holds_neg, x.game hr' (by omega), x.game hr' (by omega),
      a, decide_eq_false_iff_not, decide_eq_false_iff_not]
    by_cases hz : value 2 3 (x.heap r i) = 0
    · exact .inr (sub_u_ne (by decide) (by omega) hz)
    exact .inl hz
  split
  · rw [holds_union, holds_neg, holds_neg, x.game hr' (by omega), x.game hr' (by omega),
      b, decide_eq_false_iff_not, decide_eq_false_iff_not]
    by_cases hz : value 2 3 (x.heap r i) = 0
    · exact .inr (sub_v_ne (by decide) hh hz)
    exact .inl hz
  split
  · rename_i e
    rw [holds_union, holds_neg, holds_neg, x.game hr' (by omega), x.half_ok hr h₀ h₁ e.2,
      decide_eq_false_iff_not, decide_eq_false_iff_not]
    have := h₂.mpr e.2
    by_cases hz : value 2 3 (x.heap r i) = 0
    · right
      exact quotient_ne (Or.inl rfl) (by omega) (by rwa [Nat.mul_div_cancel' this])
    exact .inl hz
  split
  · rename_i e
    rw [holds_union, holds_neg, holds_neg, x.game hr' (by omega), x.third_ok hr h₁ e.2,
      decide_eq_false_iff_not, decide_eq_false_iff_not]
    have := h₃.mpr e.2
    by_cases hz : value 2 3 (x.heap r i) = 0
    · right
      exact quotient_ne (Or.inr rfl) (by omega) (by rwa [Nat.mul_div_cancel' this])
    exact .inl hz
  exact holds_top

private theorem any (f : Nat → Nat) (hk : k < j) (he : x.env (f k) = true) :
    Holds x.env (anyPos f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [anyPos, holds_union, holds_pos]
    by_cases h : k = j
    · exact Or.inr (h ▸ he)
    exact Or.inl (ih (by omega))

private theorem profile_ok (hp : k < 8) (hi : i < 256) : Holds x.env (profile k i) := by
  unfold profile
  rw [holds_union, holds_neg, x.selected (by omega), beq_eq_false_iff_ne]
  by_cases hk : x.p = k
  · right
    rw [← hk]
    split <;> rename_i h <;> simp [x.at_cell _ hi, val, h]
  exact Or.inl hk

private theorem active_ok (hi : i < 5) (j : Nat) : Holds x.env (active i j) := by
  obtain ⟨hn,k,hk,hb,hz⟩ := x.seen i hi
  rw [active]
  split
  · rw [holds_neg, x.game (by omega) (by decide), decide_eq_false_iff_not, heap,
      center, ite_eq_left (by omega), show x.X/3^i+20-120 = x.X/3^i-100 by omega]
    exact hn
  apply x.any _ (k := k-1) (by omega)
  rw [x.game (by omega) (by omega), decide_eq_true_eq, heap, center,
    ite_eq_left (by omega), show x.X/3^i+(25+5*(k-1))-120 = x.X/3^i+5*k-100 by omega]
  exact hz

private theorem failure_ok (j : Nat) : Holds x.env (failure j) := by
  have h₀ : x.heap 0 120 = x.X := by simp [heap, center]
  have h₁ : x.heap 1 120 = x.X/3 := by simp [heap, center]
  have h₂ : x.heap 0 149 = x.X+29 := by simp [heap, center]
  have h₃ : x.heap 0 179 = x.X+59 := by simp [heap, center]
  have h₄ : x.heap 0 200 = x.X+80 := by simp [heap, center]
  have h₅ : x.heap 0 205 = x.X+85 := by simp [heap, center]
  have h₆ : x.heap 6 179 = 2*x.X+59 := by simp [heap, center]
  have h₇ : x.heap 6 180 = 2*x.X+60 := by simp [heap, center]
  have no : ¬ (x.p = 4 ∧ (value 2 3 x.X = 0 ∨ value 2 3 (x.X/3) = 0) ∧
      value 2 3 (x.X+29) = 0 ∧ value 2 3 (x.X+59) = 0 ∧
      value 2 3 (x.X+80) ≠ 0 ∧ value 2 3 (x.X+85) ≠ 0 ∧
      (value 2 3 x.X = 0 → value 2 3 (2*x.X+59) = 0 ∧ value 2 3 (2*x.X+60) = 0)) :=
    fun ⟨p,a,b,c,d,e,f⟩ => x.fails ⟨p,a,b,c,d,e,f⟩
  unfold failure
  dsimp only
  split <;> simp only [holds_union, holds_pos, holds_neg, x.selected (show 4 < 256 by decide),
      x.game (r := 0) (by decide) (show 149 < 256 by decide),
      x.game (r := 0) (by decide) (show 179 < 256 by decide),
      x.game (r := 0) (by decide) (show 200 < 256 by decide),
      x.game (r := 0) (by decide) (show 205 < 256 by decide),
      x.game (r := 0) (by decide) (show 120 < 256 by decide),
      x.game (r := 1) (by decide) (show 120 < 256 by decide),
      x.game (r := 6) (by decide) (show 179 < 256 by decide),
      x.game (r := 6) (by decide) (show 180 < 256 by decide),
      h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇, decide_eq_false_iff_not, decide_eq_true_eq,
      beq_eq_false_iff_ne] <;> grind only

theorem models (a : Nat) : Holds x.env (input a) := by
  unfold input clause
  split
  · rename_i h
    exact x.row_ok h.1 h.2.1 h.2.2 _
  split
  · exact x.profile_ok (by omega) (by omega)
  split
  · have hp := x.range
    exact x.any _ hp (by rw [x.selected (by omega)]; simp)
  split
  · exact x.active_ok (by omega) _
  exact x.failure_ok _

end Witness
end Local

/-- Five occupied rows with a common half profile force the paired
case and the indicated true values. -/
theorem force {X p : Nat} (hd : 10*3^5 ∣ X) (hx : 16200 ≤ X) (hp : p < 8)
    (hs : ∀ j, j < 5 → HalfProfile (X/3^j) p)
    (ha : ∀ j, j < 5 → Active (X/3^j)) : Forced X p := by
  apply Classical.byContradiction
  intro he
  let x : Local.Witness := ⟨X,p,hd,hx,hp,hs,ha,he⟩
  exact Local.impossible x.models

end IMark.Long.Paired23
