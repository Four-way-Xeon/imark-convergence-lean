import IMark.Research.Twin23Clause
import IMark.Research.Tracks

/-!
# Interpreting the two quotient rectangles in the actual game

The two base heaps have opposite parity. Their zero words agree for
244 positions, but the central position and both subtraction options
are assumed nonzero. Such a pair would satisfy every input clause.
-/

namespace IMark.Long.Twin23

open Rank.Transfer.Check

def P (x : Nat) := value 2 3 x = 0

structure Pair where
  x : Nat
  y : Nat
  hx : 9000 ≤ x
  hy : 9000 ≤ y
  even : x%2 = 0
  odd : y%2 = 1
  same : ∀ i, i ≤ 243 → (P (x+i-123) ↔ P (y+i-123))
  bad : ¬P x
  two : ¬P (x-2)
  three : ¬P (x-3)

namespace Pair

variable (w : Pair) {r t i d a : Nat}

def factor (r : Nat) := 2^(r/3%4)*3^(r%3)

def center (r : Nat) := (if r < 12 then w.x else w.y) / factor r

def heap (r t : Nat) := w.center r + t - 123

def bit (r t : Nat) := decide (value 2 3 (w.heap r t) = 0)

def gate (r i d : Nat) :=
  let m := w.heap r (i+3)
  decide (d ∣ m) && decide (value 2 3 (m/d) = 0)

def cell (a r t : Nat) := match a with
  | 0 => w.bit r t
  | 1 => w.gate r t 2
  | 2 => w.gate r t 3
  | _ => if t < 2 then decide (w.center r%2 = t) else decide (w.center r%3 = t-2)

def env (n : Nat) := w.cell ((n-1)/6144) ((n-1)/256%24) ((n-1)%256)

private theorem atom_ok (hr : r < 24) (ht : t < 256) :
    w.env (atom a r t) = w.cell a r t := by
  unfold env atom
  congr 1 <;> omega

private theorem zero_ok (hr : r < 24) (ht : t < 256) :
    w.env (zero r t) = w.bit r t := w.atom_ok hr ht

private theorem gate_ok (hr : r < 24) (hi : i < 256) (hd : d = 2 ∨ d = 3) :
    w.env (if d = 2 then half r i else third r i) = w.gate r i d := by
  rcases hd with rfl | rfl
  · exact w.atom_ok (a := 1) hr hi
  · exact w.atom_ok (a := 2) hr hi

private theorem clk_ok (hr : r < 24) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    w.env (clk r d t) = decide (w.center r%d = t) := by
  rcases hd with rfl|rfl
  · rw [clk,ite_eq_left rfl,w.atom_ok hr (by omega),cell,ite_eq_left ht] <;> decide
  · rw [clk,ite_eq_right (by decide : ¬3 = 2),w.atom_ok hr (by omega),cell,
      ite_eq_right (by omega),Nat.add_sub_cancel_left] <;> decide

private theorem high (r : Nat) : 123 ≤ w.center r := by
  have bound : 0 < factor r ∧ factor r ≤ 72 := by
    unfold factor
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r/3%4 ≤ 3))
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : r%3 ≤ 2))⟩
  apply (Nat.le_div_iff_mul_le bound.1).mpr
  have := w.hx
  have := w.hy
  split <;> omega

private theorem half_eq (hr : r < 24) (ok : r%12 < 9) :
    w.center (r+3) = w.center r / 2 := by
  have fact : ∀ a : Fin 24, a.val%12 < 9 → factor (a.val+3) = factor a.val*2 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul]
  split <;> split <;> first | rfl | omega

private theorem third_eq (hr : r < 24) (ok : r%3 < 2) :
    w.center (r+1) = w.center r / 3 := by
  have fact : ∀ a : Fin 24, a.val%3 < 2 → factor (a.val+1) = factor a.val*3 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul]
  split <;> split <;> first | rfl | omega

private theorem run (r i : Nat) :
    w.bit r (i+3) = !(w.bit r (i+1) || w.bit r i || w.gate r i 2 || w.gate r i 3) := by
  have hi := w.high r
  have hp : 3 ≤ w.heap r (i+3) := by unfold heap; omega
  have hg : 0 ∈ divValues 2 3 (w.heap r (i+3)) ↔
      w.gate r i 2 = true ∨ w.gate r i 3 = true := by
    simp only [gate,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · exact Tracks.gate_cases
    · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq,Tracks.real_zero_iff (u := 2) (by decide) (by decide) hp,
    show w.heap r (i+3)-2 = w.heap r (i+1) by unfold heap; omega,
    show w.heap r (i+3)-3 = w.heap r i by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem nor_ok {z a b c d : Nat} (j : Nat)
    (he : w.env z = !(w.env a || w.env b || w.env c || w.env d)) :
    Holds w.env (nor z a b c d j) := by
  unfold nor
  repeat' first | split
  all_goals simp only [holds_union,holds_pos,holds_neg,he] <;> grind

private theorem gates_ok (hr : r < 24) (hi : i ≤ 240) (hd : d = 2 ∨ d = 3)
    (j : Nat) : Holds w.env (gates r i d j) := by
  let e := (d-i%d)%d
  have he : e < d := Nat.mod_lt _ (by omega)
  have hh := w.high r
  have legal : d ∣ w.heap r (i+3) ↔ w.center r%d = e := by
    unfold heap e
    rcases hd with rfl | rfl <;> omega
  unfold gates
  dsimp only
  split
  · rw [holds_union,holds_neg,holds_pos,w.gate_ok hr (by omega) hd,w.clk_ok hr hd he]
    simp only [gate,legal,decide_eq_true_eq,Bool.and_eq_false_imp]
    grind
  by_cases inside : (if d = 2 then r%12 < 9 else r%3 < 2)
  · rw [ite_eq_left inside]
    let s := if d = 2 then r+3 else r+1
    let t := 123-120/d+(i+e)/d
    have hs : s < 24 := by
      unfold s
      split <;> split at inside <;> omega
    have ht : t < 256 := by
      unfold t e
      rcases hd with rfl | rfl <;> omega
    have formula (dv : d ∣ w.heap r (i+3)) :
        w.heap s t = w.heap r (i+3)/d := by
      have := legal.mp dv
      unfold heap s t
      rcases hd with rfl | rfl
      · simp only [↓reduceIte] at inside ⊢
        rw [w.half_eq hr inside]
        omega
      · simp only [ite_eq_right (by decide : ¬3 = 2)] at inside ⊢
        rw [w.third_eq hr inside]
        omega
    by_cases hj : j = 1
    · rw [ite_eq_left hj,holds_union,holds_neg,holds_pos,w.gate_ok hr (by omega) hd,w.zero_ok hs ht]
      unfold gate bit
      by_cases dv : d ∣ w.heap r (i+3)
      · rw [formula dv]; simp [dv]; exact (Classical.em _).symm
      · simp [dv]
    · rw [ite_eq_right hj,holds_union,holds_union,holds_pos,holds_neg,holds_neg,
        w.gate_ok hr (by omega) hd,w.clk_ok hr hd he,w.zero_ok hs ht]
      unfold gate bit
      by_cases dv : d ∣ w.heap r (i+3)
      · rw [formula dv]; simp [dv,legal.mp dv]; exact Classical.em _
      · simp [dv,mt legal.mpr dv]
  · rw [ite_eq_right inside]; exact holds_top

private theorem row_ok (hr : r < 24) (i j : Nat) : Holds w.env (row r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i hi
  split
  · apply w.nor_ok
    rw [w.zero_ok hr (by omega),w.zero_ok hr (by omega),w.zero_ok hr (by omega)]
    rw [half,third,w.atom_ok hr (by omega),w.atom_ok hr (by omega)]
    exact w.run r i
  split
  · exact w.gates_ok hr (by omega) (.inl rfl) _
  · exact w.gates_ok hr (by omega) (.inr rfl) _

private theorem clock_ok (r j : Nat) : Holds w.env (clock r j) := by
  unfold clock
  split
  · exact holds_top
  rename_i low
  have h₂ (i : Nat) (hi : i < 2) :
      w.env (clk r 2 i) = decide (w.center r%2 = i) := w.clk_ok (by omega) (.inl rfl) hi
  have h₃ (i : Nat) (hi : i < 3) :
      w.env (clk r 3 i) = decide (w.center r%3 = i) := w.clk_ok (by omega) (.inr rfl) hi
  split
  · simp [h₂ 0 (by decide),h₂ 1 (by decide)]
    omega
  split
  · simp [h₃ 0 (by decide),h₃ 1 (by decide),h₃ 2 (by decide)]
    omega
  split
  · simp [h₂ 1 (by decide),h₂ 0 (by decide)]
    omega
  split
  · simp [h₃ 1 (by decide),h₃ 0 (by decide)]
    omega
  split
  · simp [h₃ 2 (by decide),h₃ 0 (by decide)]
    omega
  split
  · simp [h₃ 2 (by decide),h₃ 1 (by decide)]
    omega
  split
  · rename_i cond
    dsimp only
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,
      h₂ _ (by omega),w.clk_ok (by omega) (.inr rfl) (by omega),
      h₃ _ (by omega),w.half_eq (by omega) cond.2.2]
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  split
  · rename_i cond
    dsimp only
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,
      h₃ _ (by omega),w.clk_ok (by omega) (.inl rfl) (by omega),
      h₂ _ (by omega),w.third_eq (by omega) cond.2.2]
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  exact holds_top

private theorem premises_ok (i j : Nat) : Holds w.env (premises i j) := by
  have eq₀ : w.center 0 = w.x := by simp [center,factor]
  have eq₁ : w.center 12 = w.y := by simp [center,factor]
  unfold premises
  split
  · exact holds_top
  rename_i hi
  have eq : w.bit 0 i = w.bit 12 i := by
    apply Bool.eq_iff_iff.mpr
    simp only [bit,heap,eq₀,eq₁,decide_eq_true_eq]
    exact w.same i (by omega)
  split
  · rw [holds_union,holds_neg,holds_pos,w.zero_ok (by decide) (by omega),
      w.zero_ok (by decide) (by omega),eq]
    cases w.bit 12 i <;> simp
  split
  · rw [holds_union,holds_pos,holds_neg,w.zero_ok (by decide) (by omega),
      w.zero_ok (by decide) (by omega),eq]
    cases w.bit 12 i <;> simp
  split
  · rw [holds_pos,w.clk_ok (by decide) (.inl rfl) (by decide),eq₀,decide_eq_true_eq]
    exact w.even
  split
  · rw [holds_pos,w.clk_ok (by decide) (.inl rfl) (by decide),eq₁,decide_eq_true_eq]
    exact w.odd
  have hx := w.hx
  split
  · rw [holds_neg,w.zero_ok (by decide) (by decide)]
    simpa [bit,heap,eq₀,P] using w.bad
  split
  · rw [holds_neg,w.zero_ok (by decide) (by decide)]
    simpa [bit,heap,eq₀,P,show w.x+121-123 = w.x-2 by omega] using w.two
  · rw [holds_neg,w.zero_ok (by decide) (by decide)]
    simpa [bit,heap,eq₀,P,show w.x+120-123 = w.x-3 by omega] using w.three

theorem satisfies (n : Nat) : Holds w.env (input n) := by
  unfold input
  dsimp only
  split
  · exact w.row_ok (by assumption) _ _
  split
  · exact w.clock_ok _ _
  · exact w.premises_ok _ _

end Pair
end IMark.Long.Twin23
