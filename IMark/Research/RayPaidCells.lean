import IMark.Research.RayPaidClause
import IMark.Research.Transfer14BalanceCells

/-!
# Realizing the nine rows of the coverage test

The coordinate and clock proofs follow Transfer14BalanceCells with
the root doubled, a wider numeric window, and two different atom banks.
The Boolean marker below is a necessary local condition for score four.
-/

namespace IMark.Long.Rank.Phase14.Paid

open Transfer.Check Density
open Balance (atom p half third clk nor clock denom)

/-- One losing option among the four legal followers of a multiple of six. -/
def Single (x : Nat) :=
  6 ∣ x ∧ mark 1 4 (x-4) + mark 1 4 (x-1) + mark 1 4 (x/2) + mark 1 4 (x/3)=1

instance (x : Nat) : Decidable (Single x) := by unfold Single;infer_instance

def Enough (m : Nat) :=
  2 ≤ window 1 4 (5*m-1) + (decide (Single (5*m-7))).toNat +
    (decide (Single (10*m-12))).toNat

instance (m : Nat) : Decidable (Enough m) := by unfold Enough;infer_instance

def Around (n : Nat) := ∀ r, r < 9 → ∀ i, i < 22 → Enough (2*n/denom r+i-10)

structure Witness where
  n : Nat
  large : 270 ≤ n
  law : Around n
  current : value 1 4 (5*n) = 0
  previous : value 1 4 (5*n-5) ≠ 0

namespace Witness

variable (x : Witness) {r i j k t d : Nat}

def center (r : Nat) := 2*x.n / denom r
def heap (r t : Nat) := 5*x.center r + t - 64
def index (r b : Nat) := x.center r + b - 10

def trueBit (r t : Nat) := decide (value 1 4 (x.heap r t) = 0)

def division (r i d : Nat) :=
  let m := x.heap r (i+4)
  decide (d ∣ m) && decide (value 1 4 (m/d) = 0)

private def cell (a r t : Nat) : Bool :=
  match a with
  | 0 => x.trueBit r t
  | 1 => x.division r t 2
  | 2 => x.division r t 3
  | 3 => if t < 2 then decide (x.center r % 2 = t) else decide (x.center r % 3 = t-2)
  | 4 => decide (Single (x.heap r (t+4)))
  | 5 => decide (Single (10*x.index r t-12))
  | _ => false

def env (a : Nat) : Bool := x.cell ((a-1)/1152) (((a-1)/128)%9) ((a-1)%128)

private theorem env_atom (hr : r < 9) (ht : t < 128) :
    x.env (atom k r t) = x.cell k r t := by
  unfold env atom
  congr 1 <;> omega

theorem val_p (hr : r < 9) (ht : t < 128) :
    x.env (p r t) = x.trueBit r t := x.env_atom (k := 0) hr ht

theorem val_half (hr : r < 9) (ht : t < 128) :
    x.env (half r t) = x.division r t 2 := x.env_atom (k := 1) hr ht

theorem val_third (hr : r < 9) (ht : t < 128) :
    x.env (third r t) = x.division r t 3 := x.env_atom (k := 2) hr ht

theorem val_clk (hr : r < 9) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    x.env (clk r d t) = decide (x.center r % d = t) := by
  rcases hd with rfl | rfl
  · rw [clk, ite_eq_left rfl, x.env_atom hr (by omega), cell, ite_eq_left ht]
  · rw [clk, ite_eq_right (by decide : ¬3 = 2), x.env_atom hr (by omega), cell,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem val_single (hr : r < 9) (ht : t < 128) :
    x.env (singleAt r t) = decide (Single (x.heap r (t+4))) := x.env_atom (k := 4) hr ht

theorem val_twice (hr : r < 9) (ht : t < 128) :
    x.env (twiceAt r t) = decide (Single (10*x.index r t-12)) := x.env_atom (k := 5) hr ht

theorem height (hr : r < 9) : 15 ≤ x.center r := by
  have h := x.large
  unfold center
  have e : ∀ r : Fin 9, 0 < denom r.val ∧ denom r.val ≤ 36 := by decide +kernel
  have d := (e ⟨r,hr⟩)
  have hd : 0 < denom r ∧ denom r ≤ 36 := d
  apply (Nat.le_div_iff_mul_le hd.1).mpr
  have hm := Nat.mul_le_mul_left (15) hd.2
  omega

theorem center_two (hr : r < 9) (hr' : 3 ≤ r) :
    x.center (r-3) = x.center r / 2 := by
  have e : ∀ i : Fin 9, decide (3 ≤ i.val) →
      denom (i.val-3) = denom i.val * 2 := by decide +kernel
  rw [center, center, Nat.div_div_eq_div_mul, e ⟨r,hr⟩ (by simpa using hr')]

theorem center_three (hr : r < 9) (hr' : r % 3 ≠ 0) :
    x.center (r-1) = x.center r / 3 := by
  have e : ∀ i : Fin 9, decide (i.val % 3 ≠ 0) →
      denom (i.val-1) = denom i.val * 3 := by decide +kernel
  rw [center, center, Nat.div_div_eq_div_mul, e ⟨r,hr⟩ (by simpa using hr')]

private theorem gate_iff (hr : r < 9) (i : Nat) :
    0 ∈ divValues 1 4 (x.heap r (i+4)) ↔
      x.division r i 2 = true ∨ x.division r i 3 = true := by
  have hh := x.height hr
  have hp : 0 < x.heap r (i+4) := by unfold heap; omega
  simp only [division, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨2, by simp, by decide, hp, hd, rfl⟩, hz⟩
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨3, by simp, by decide, hp, hd, rfl⟩, hz⟩

theorem run (hr : r < 9) (i : Nat) :
    x.trueBit r (i+4) = !(x.trueBit r i || x.trueBit r (i+3) ||
      x.division r i 2 || x.division r i 3) := by
  have hh := x.height hr
  have ht : 4 ≤ x.heap r (i+4) := by unfold heap; omega
  apply Bool.eq_iff_iff.mpr
  simp only [trueBit, decide_eq_true_eq, Tracks.real_zero_iff (by decide : 0 < 1) (by decide) ht,
    show x.heap r (i+4)-4 = x.heap r i by unfold heap; omega,
    show x.heap r (i+4)-1 = x.heap r (i+3) by unfold heap; omega,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  have hg := x.gate_iff hr i
  grind

theorem nor_ok {a b c d y : Nat} (j : Nat)
    (he : x.env y = !(x.env a || x.env b || x.env c || x.env d)) :
    Holds x.env (nor y a b c d j) := by
  unfold nor
  repeat' first | split
  all_goals simp only [holds_union, holds_neg, holds_pos, he] <;> grind

theorem gates_ok (hr : r < 9) (hi : i < 120) (hd : d = 2 ∨ d = 3)
    (j : Nat) : Holds x.env (gates r i d j) := by
  have hh := x.height hr
  have ht : i%d < d := Nat.mod_lt _ (by omega)
  have he : (d ∣ x.heap r (i+4)) ↔ x.center r % d = i%d := by
    unfold heap
    rcases hd with rfl | rfl <;> omega
  have val : x.env (if d = 2 then half r i else third r i) = x.division r i d := by
    rcases hd with rfl | rfl
    · exact x.val_half (by omega) (by omega)
    · exact x.val_third (by omega) (by omega)
  unfold gates
  dsimp only
  split
  · rw [holds_union, holds_neg, holds_pos, val, x.val_clk (by omega) hd ht]
    simp only [division, he]
    grind
  by_cases hp : (if d = 2 then 3 ≤ r else r%3 ≠ 0)
  · rw [ite_eq_left hp]
    let row := if d = 2 then r-3 else r-1
    let col := 64-60/d+(i+5*(i%d))/d
    have hrow : row < 9 := by unfold row; split <;> omega
    have hcol : col < 128 := by unfold col; rcases hd with rfl | rfl <;> omega
    have eq (h : d ∣ x.heap r (i+4)) :
        x.heap row col = x.heap r (i+4)/d := by
      have eh := he.mp h
      unfold heap row col
      rcases hd with rfl | rfl
      · simp only [↓reduceIte] at hp ⊢
        rw [x.center_two hr hp]
        omega
      · simp only [ite_eq_right (by decide : ¬3 = 2)] at hp ⊢
        rw [x.center_three hr hp]
        omega
    by_cases hj : j = 1
    · rw [ite_eq_left hj, holds_union, holds_neg, holds_pos, val, x.val_p hrow hcol]
      unfold trueBit division
      by_cases h : d ∣ x.heap r (i+4)
      · rw [eq h]; simp [h]; exact (Classical.em _).symm
      · simp [h]
    · rw [ite_eq_right hj, holds_union, holds_union, holds_pos, holds_neg, holds_neg,
        val, x.val_p hrow hcol, x.val_clk (by omega) hd ht]
      unfold trueBit division
      by_cases h : d ∣ x.heap r (i+4)
      · rw [eq h]; simp [h, he.mp h]; exact Classical.em _
      · have h' := mt he.mpr h
        simp [h']
  · rw [ite_eq_right hp]
    exact holds_top

theorem clock_ok (r j : Nat) : Holds x.env (clock r j) := by
  unfold clock
  split
  · exact holds_top
  rename_i hr
  have h₀ : ∀ t, t < 2 → x.env (clk r 2 t) = decide (x.center r % 2 = t) :=
    fun _ ht => x.val_clk (by omega) (Or.inl rfl) ht
  have h₁ : ∀ t, t < 3 → x.env (clk r 3 t) = decide (x.center r % 3 = t) :=
    fun _ ht => x.val_clk (by omega) (Or.inr rfl) ht
  split
  · simp only [holds_union, holds_pos, h₀ 0 (by decide), h₀ 1 (by decide), decide_eq_true_eq]
    omega
  split
  · simp only [holds_union, holds_pos, h₁ 0 (by decide), h₁ 1 (by decide),
      h₁ 2 (by decide), decide_eq_true_eq]
    omega
  split
  · simp [h₀ 0 (by decide), h₀ 1 (by decide)]
    omega
  split
  · simp [h₁ 1 (by decide), h₁ 0 (by decide)]
    omega
  split
  · simp [h₁ 2 (by decide), h₁ 0 (by decide)]
    omega
  split
  · simp [h₁ 2 (by decide), h₁ 1 (by decide)]
    omega
  split
  · rename_i h
    dsimp only
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      h₀ _ (by omega), x.val_clk (by omega) (Or.inr rfl) (by omega),
      x.center_two (by omega) h.1, h₁ _ (by omega)]
    simp
    omega
  split
  · rename_i h
    dsimp only
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      h₁ _ (by omega), x.val_clk (by omega) (Or.inl rfl) (by omega),
      x.center_three (by omega) h.1, h₀ _ (by omega)]
    simp
    omega
  · exact holds_top

end Witness
end IMark.Long.Rank.Phase14.Paid
