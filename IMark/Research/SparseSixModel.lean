import IMark.Research.SparseSixClause
import IMark.Research.Transfer14FrontTrainModel

/-!
# From a real zero to the six-divisibility test

The interpretation follows Transfer14FrontTripleModel. The hypotheses
on this witness differ because the forbidden clause now concerns one
zero at a prescribed phase, independently of all other centres.
-/

namespace IMark.Long.Train

/-- A zero at a multiple of 30 near one of the indicated quotients.
Here m is the block number, so the actual heap is 5*m. -/
def SixNear (u v n : Nat) : Prop :=
  ∃ r m, r < 25 ∧ n/scale r ≤ m+12 ∧ m ≤ n/scale r+12 ∧
    6 ∣ m ∧ value u v (5*m) = 0

/-- Stronger numerical bounds used by the single-centre certificates. -/
def SixShort (u v n : Nat) : Prop :=
  ∃ r m, r < 25 ∧ scale r ≤ 432 ∧ n/scale r ≤ m+9 ∧ m ≤ n/scale r+9 ∧
    6 ∣ m ∧ value u v (5*m) = 0

namespace SixTest

open Rank.Transfer.Check

structure Witness where
  u : Nat
  v : Nat
  n : Nat
  large : v ≤ 4
  hu : 0 < u
  hv : u < v
  high : 15552 ≤ n
  root : value u v (5*n) = 0
  missing : ¬ SixShort u v n
  base : u = 2 → n%3 = 0 ∨ value u v (5*(n/3+1)) ≠ 0

namespace Witness

variable (x : Witness) {r i j k t d : Nat}

def center (r : Nat) := x.n/scale r
def heap (r t : Nat) := 5*x.center r + t - 60

def trueBit (r t : Nat) := decide (value x.u x.v (x.heap r t) = 0)

def division (r i d : Nat) :=
  let m := x.heap r i
  decide (d ∣ m) && decide (value x.u x.v (m/d) = 0)

private def cell (a r t : Nat) : Bool :=
  match a with
  | 0 => x.trueBit r t
  | 1 => x.division r t 2
  | 2 => x.division r t 3
  | 3 => if t < 2 then decide (x.center r % 2 = t) else decide (x.center r % 3 = t-2)
  | _ => false

def env (a : Nat) : Bool :=
  x.cell ((a-1)/3200) (((a-1)/128)%25) ((a-1)%128)

private theorem env_atom (hk : k < 5) (hr : r < 25) (ht : t < 128) :
    x.env (atom k r t) = x.cell k r t := by
  unfold env atom TripleTest.atom
  congr 1 <;> omega

theorem val_p (hr : r < 25) (ht : t < 128) :
    x.env (p r t) = x.trueBit r t := x.env_atom (k := 0) (by decide) hr ht

theorem val_half (hr : r < 25) (ht : t < 128) :
    x.env (half r t) = x.division r t 2 := x.env_atom (k := 1) (by decide) hr ht

theorem val_third (hr : r < 25) (ht : t < 128) :
    x.env (third r t) = x.division r t 3 := x.env_atom (k := 2) (by decide) hr ht

theorem val_clk (hr : r < 25) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    x.env (clk r d t) = decide (x.center r % d = t) := by
  rcases hd with rfl | rfl
  · rw [clk, TripleTest.clk, ite_eq_left rfl, x.env_atom (by decide) hr (by omega), cell, ite_eq_left ht]
  · rw [clk, TripleTest.clk, ite_eq_right (by decide : ¬3 = 2), x.env_atom (by decide) hr (by omega), cell,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]


theorem height (hr : r < 25) : 12 ≤ x.center r := by
  have tab : ∀ i : Fin 25, scale i.val ≤ 1296 := by decide +kernel
  have hs : scale r ≤ 1296 := tab ⟨r,hr⟩
  have hp : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := x.high
  exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

theorem center_two (r : Nat) : x.center (r+5) = x.center r / 2 := by
  have he : scale (r+5) = scale r * 2 := by
    unfold scale
    rw [show (r+5)/5 = r/5+1 by omega,show (r+5)%5 = r%5 by omega,Nat.pow_succ]
    ac_rfl
  rw [center,center,he,Nat.div_div_eq_div_mul]

theorem center_three (hr : r%5 < 4) : x.center (r+1) = x.center r / 3 := by
  have he : scale (r+1) = scale r * 3 := by
    unfold scale
    rw [show (r+1)/5 = r/5 by omega,show (r+1)%5 = r%5+1 by omega,Nat.pow_succ]
    ac_rfl
  rw [center,center,he,Nat.div_div_eq_div_mul]

private theorem gate_iff (hr : r < 25) (i : Nat) (hi : 4 ≤ i) :
    0 ∈ divValues x.u x.v (x.heap r i) ↔
      x.division r i 2 = true ∨ x.division r i 3 = true := by
  have hh := x.height hr
  have hp : 0 < x.heap r i := by unfold heap; omega
  simp only [division, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨2, by simp, by decide, hp, hd, rfl⟩, hz⟩
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨3, by simp, by decide, hp, hd, rfl⟩, hz⟩

private theorem run (hr : r < 25) (i : Nat) (hi : 4 ≤ i) :
    x.trueBit r i = !(x.trueBit r (i-x.u) || x.trueBit r (i-x.v) ||
      x.division r i 2 || x.division r i 3) := by
  have hh := x.height hr
  have hu := x.hu
  have hv := x.hv
  have hl := x.large
  have ht : x.v ≤ x.heap r i := by unfold heap; omega
  apply Bool.eq_iff_iff.mpr
  simp only [trueBit, decide_eq_true_eq, Tracks.real_zero_iff hu hv ht,
    show x.heap r i-x.u = x.heap r (i-x.u) by unfold heap; omega,
    show x.heap r i-x.v = x.heap r (i-x.v) by unfold heap; omega,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  have hg := x.gate_iff hr i hi
  grind

private theorem nor_ok {a b c d y : Nat} (j : Nat)
    (he : x.env y = !(x.env a || x.env b || x.env c || x.env d)) :
    Holds x.env (Front.Local.nor y a b c d j) := by
  unfold Front.Local.nor
  repeat' first | split
  all_goals simp only [holds_union, holds_neg, holds_pos, he] <;> grind

private theorem gates_ok (hr : r < 25) (hi : i ≤ 120) (hd : d = 2 ∨ d = 3)
    (j : Nat) : Holds x.env (gates r i d j) := by
  have hh := x.height hr
  have ht : i%d < d := Nat.mod_lt _ (by omega)
  have he : (d ∣ x.heap r i) ↔ x.center r % d = i%d := by
    unfold heap
    rcases hd with rfl | rfl <;> omega
  have val : x.env (if d = 2 then half r i else third r i) = x.division r i d := by
    rcases hd with rfl | rfl
    · exact x.val_half (by omega) (by omega)
    · exact x.val_third (by omega) (by omega)
  unfold gates TripleTest.gates
  dsimp only
  split
  · rw [holds_union, holds_neg, holds_pos, val, x.val_clk (by omega) hd ht]
    simp only [division, he]
    grind
  by_cases hp : (if d = 2 then r < 20 else r%5 < 4)
  · rw [ite_eq_left hp]
    let row := if d = 2 then r+5 else r+1
    let col := 60-60/d+(i+5*(i%d))/d
    have hrow : row < 25 := by
      unfold row
      split at hp <;> split <;> omega
    have hcol : col < 128 := by unfold col; rcases hd with rfl | rfl <;> omega
    have eq (h : d ∣ x.heap r i) :
        x.heap row col = x.heap r i/d := by
      have eh := he.mp h
      unfold heap row col
      rcases hd with rfl | rfl
      · simp only [↓reduceIte] at hp ⊢
        rw [x.center_two r]
        omega
      · simp only [ite_eq_right (by decide : ¬3 = 2)] at hp ⊢
        rw [x.center_three hp]
        omega
    by_cases hj : j = 1
    · rw [ite_eq_left hj, holds_union, holds_neg, holds_pos, val, x.val_p hrow hcol]
      unfold trueBit division
      by_cases h : d ∣ x.heap r i
      · rw [eq h]; simp [h]; exact (Classical.em _).symm
      · simp [h]
    · rw [ite_eq_right hj, holds_union, holds_union, holds_pos, holds_neg, holds_neg,
        val, x.val_p hrow hcol, x.val_clk (by omega) hd ht]
      unfold trueBit division
      by_cases h : d ∣ x.heap r i
      · rw [eq h]; simp [h, he.mp h]; exact Classical.em _
      · have h' := mt he.mpr h
        simp [h']
  · rw [ite_eq_right hp]
    exact holds_top


theorem row_ok (hr : r < 25) (i j : Nat) : Holds x.env (row x.u x.v r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i hi
  split
  · apply x.nor_ok
    rw [x.val_p hr (by omega), x.val_p hr (by omega), x.val_p hr (by omega),
      x.val_half hr (by omega), x.val_third hr (by omega)]
    exact x.run hr i (by omega)
  split
  · exact x.gates_ok hr (by omega) (Or.inl rfl) _
  split
  · exact x.gates_ok hr (by omega) (Or.inr rfl) _
  split
  · rename_i h
    simp only [holds_union,holds_neg,x.val_p hr (by omega : i < 128),
      x.val_clk hr (Or.inl rfl) (show (24-i/5)%2 < 2 by omega),
      x.val_clk hr (Or.inr rfl) (show (24-i/5)%3 < 3 by omega),
      trueBit,decide_eq_false_iff_not]
    apply Classical.byContradiction
    intro no
    rw [not_or,not_or] at no
    have hh := x.height hr
    have h₂ := Classical.not_not.mp no.1.2
    have h₃ := Classical.not_not.mp no.2
    apply x.missing
    let m := x.center r + i/5 - 12
    refine ⟨r,m,hr,h.2.2.2,?_,?_,?_,?_⟩
    · change x.center r ≤ m+9
      unfold m
      omega
    · change m ≤ x.center r+9
      unfold m
      omega
    · unfold m
      omega
    · rw [show 5*m = x.heap r i by unfold heap m; omega]
      exact Classical.not_not.mp no.1.1
  · exact holds_top

theorem clock_ok (r j : Nat) : Holds x.env (clock r j) := by
  unfold clock TripleTest.clock
  by_cases hr : 25 ≤ r
  · rw [ite_eq_left hr]
    exact holds_top
  rw [ite_eq_right hr]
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
      x.center_two r, h₁ _ (by omega)]
    simp
    omega
  split
  · rename_i h
    dsimp only
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      h₁ _ (by omega), x.val_clk (by omega) (Or.inl rfl) (by omega),
      x.center_three h.1, h₀ _ (by omega)]
    simp
    omega
  · exact holds_top

theorem models (m : Nat) : Holds x.env (input x.u x.v m) := by
  unfold input part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · have he : x.heap 0 60 = 5*x.n := by
      rw [heap,center,show scale 0 = 1 by decide,Nat.div_one,Nat.add_sub_cancel]
    rw [holds_pos,x.val_p (by decide) (by decide),trueBit,decide_eq_true_eq,he]
    exact x.root
  split
  · rename_i h
    have hc : x.center 0 = x.n := by rw [center,show scale 0 = 1 by decide,Nat.div_one]
    have he : x.heap 1 65 = 5*(x.n/3+1) := by
      rw [heap,center,show scale 1 = 3 by decide]
      omega
    rw [holds_union,holds_pos,holds_neg,x.val_clk (by decide) (Or.inr rfl) (by decide),
      x.val_p (by decide) (by decide),trueBit,decide_eq_true_eq,decide_eq_false_iff_not,hc,he]
    exact x.base h
  · exact holds_top

end Witness
end SixTest
end IMark.Long.Train
