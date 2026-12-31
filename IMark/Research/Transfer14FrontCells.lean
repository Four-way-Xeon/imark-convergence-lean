import IMark.Research.Transfer14FrontClause

/-!
# Interpreting the forty-nine local rows

A hypothetical failed step gives actual game bits at every entry.
The clock arithmetic uses integer block coordinates, so both directions
of every quotient link are checked with the proper remainder.
-/

namespace IMark.Long.Front.Local

open Rank.Transfer.Check

def factor (r : Nat) := 2^(r/7)*3^(r%7)

structure Witness (g : Config) where
  large : g.v ≤ 4
  hu : 0 < g.u
  hv : g.u < g.v
  root : Nat
  state : Nat
  high : 54000 ≤ root
  valid : g.Valid root state
  stuck : ¬ g.Next root state 2000000

namespace Witness

variable {g : Config} (x : Witness g) {r i j k t d : Nat}

def n := (x.root+2)/5
def id := 30*x.state + x.root%30
def center (r : Nat) := factor r * x.n / 216
def heap (r t : Nat) := 5*x.center r + t - 52

def trueBit (r t : Nat) := decide (value g.u g.v (x.heap r t) = 0)

def division (r i d : Nat) :=
  let m := x.heap r (i+4)
  decide (d ∣ m) && decide (value g.u g.v (m/d) = 0)

private def cell (a r t : Nat) : Bool :=
  match a with
  | 0 => x.trueBit r t
  | 1 => x.division r t 2
  | 2 => x.division r t 3
  | 3 => if t < 2 then decide (x.center r % 2 = t) else decide (x.center r % 3 = t-2)
  | _ => allowed g r x.id t

def env (a : Nat) : Bool :=
  if a < 31361 then x.cell ((a-1)/6272) (((a-1)/128)%49) ((a-1)%128)
  else decide (x.id = a-31361)

private theorem env_atom (hk : k < 5) (hr : r < 49) (ht : t < 128) :
    x.env (atom k r t) = x.cell k r t := by
  unfold env atom
  rw [ite_eq_left (by omega)]
  congr 1 <;> omega

theorem val_p (hr : r < 49) (ht : t < 128) :
    x.env (p r t) = x.trueBit r t := x.env_atom (k := 0) (by decide) hr ht

theorem val_half (hr : r < 49) (ht : t < 128) :
    x.env (half r t) = x.division r t 2 := x.env_atom (k := 1) (by decide) hr ht

theorem val_third (hr : r < 49) (ht : t < 128) :
    x.env (third r t) = x.division r t 3 := x.env_atom (k := 2) (by decide) hr ht

theorem val_clk (hr : r < 49) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    x.env (clk r d t) = decide (x.center r % d = t) := by
  rcases hd with rfl | rfl
  · rw [clk, ite_eq_left rfl, x.env_atom (by decide) hr (by omega), cell, ite_eq_left ht]
  · rw [clk, ite_eq_right (by decide : ¬3 = 2), x.env_atom (by decide) hr (by omega), cell,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem val_ban (hr : r < 49) (ht : t < 128) :
    x.env (ban r t) = allowed g r x.id t := x.env_atom (k := 4) (by decide) hr ht

theorem val_mode (i : Nat) : x.env (mode i) = decide (x.id = i) := by
  rw [mode, env,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem height (r : Nat) : 50 ≤ x.center r := by
  have hn : 10800 ≤ x.n := by have := x.high; unfold n; omega
  have hd : 0 < factor r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_left x.n hd
  unfold center
  omega

theorem center_two (hr : r < 49) (hr' : 7 ≤ r) :
    x.center (r-7) = x.center r / 2 := by
  have hf : ∀ i : Fin 49, 7 ≤ i.val → factor i.val = 2*factor (i.val-7) := by decide +kernel
  have he : factor r = 2*factor (r-7) := hf ⟨r,hr⟩ hr'
  rw [center,center,he,Nat.mul_assoc]
  omega

theorem center_three (hr : r < 49) (hr' : r%7 ≠ 0) :
    x.center (r-1) = x.center r / 3 := by
  have hf : ∀ i : Fin 49, i.val%7 ≠ 0 → factor i.val = 3*factor (i.val-1) := by decide +kernel
  have he : factor r = 3*factor (r-1) := hf ⟨r,hr⟩ hr'
  rw [center,center,he,Nat.mul_assoc]
  omega

private theorem even (hr : r < 49) (ha : 4 ≤ r/7) (hb : 3 ≤ r%7) : x.center r%2 = 0 := by
  have hf : ∀ i : Fin 49, 4 ≤ i.val/7 → 3 ≤ i.val%7 → 432 ∣ factor i.val := by decide +kernel
  have he : 432 ∣ factor r := hf ⟨r,hr⟩ ha hb
  have := Nat.dvd_mul_right_of_dvd he x.n
  unfold center
  omega

private theorem triple (hr : r < 49) (ha : 3 ≤ r/7) (hb : 4 ≤ r%7) : x.center r%3 = 0 := by
  have hf : ∀ i : Fin 49, 3 ≤ i.val/7 → 4 ≤ i.val%7 → 648 ∣ factor i.val := by decide +kernel
  have he : 648 ∣ factor r := hf ⟨r,hr⟩ ha hb
  have := Nat.dvd_mul_right_of_dvd he x.n
  unfold center
  omega

private theorem gate_iff (r : Nat) (i : Nat) :
    0 ∈ divValues g.u g.v (x.heap r (i+4)) ↔
      x.division r i 2 = true ∨ x.division r i 3 = true := by
  have hh := x.height r
  have hp : 0 < x.heap r (i+4) := by unfold heap; omega
  simp only [division, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨2, by simp, by decide, hp, hd, rfl⟩, hz⟩
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨3, by simp, by decide, hp, hd, rfl⟩, hz⟩

private theorem run (r i : Nat) :
    x.trueBit r (i+4) = !(x.trueBit r (i+4-g.u) || x.trueBit r (i+4-g.v) ||
      x.division r i 2 || x.division r i 3) := by
  have hh := x.height r
  have hu := x.hu
  have hv := x.hv
  have hl := x.large
  have ht : g.v ≤ x.heap r (i+4) := by unfold heap; omega
  apply Bool.eq_iff_iff.mpr
  simp only [trueBit, decide_eq_true_eq, Tracks.real_zero_iff hu hv ht,
    show x.heap r (i+4)-g.u = x.heap r (i+4-g.u) by unfold heap; omega,
    show x.heap r (i+4)-g.v = x.heap r (i+4-g.v) by unfold heap; omega,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  have hg := x.gate_iff r i
  grind

private theorem nor_ok {a b c d y : Nat} (j : Nat)
    (he : x.env y = !(x.env a || x.env b || x.env c || x.env d)) :
    Holds x.env (nor y a b c d j) := by
  unfold nor
  repeat' first | split
  all_goals simp only [holds_union, holds_neg, holds_pos, he] <;> grind

private theorem gates_ok (hr : r < 49) (hi : i < 97) (hd : d = 2 ∨ d = 3)
    (j : Nat) : Holds x.env (gates r i d j) := by
  have hh := x.height r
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
  by_cases hp : (if d = 2 then 7 ≤ r else r%7 ≠ 0)
  · rw [ite_eq_left hp]
    let row := if d = 2 then r-7 else r-1
    let col := 52-48/d+(i+5*(i%d))/d
    have hrow : row < 49 := by unfold row; split <;> omega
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

theorem row_ok (hr : r < 49) (i j : Nat) : Holds x.env (row g r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i hi
  have hi' : i < 97 := by omega
  split
  · apply x.nor_ok
    rw [x.val_p (by omega) (by omega), x.val_p (by omega) (by omega),
      x.val_p (by omega) (by omega), x.val_half (by omega) (by omega),
      x.val_third (by omega) (by omega)]
    exact x.run r i
  split
  · exact x.gates_ok hr hi' (Or.inl rfl) _
  · exact x.gates_ok hr hi' (Or.inr rfl) _

theorem clock_ok (r j : Nat) : Holds x.env (clock r j) := by
  unfold clock
  by_cases hr : 49 ≤ r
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
  split
  · rename_i h
    rw [holds_pos,h₀ _ (by decide),decide_eq_true_eq]
    exact x.even (by omega) h.1 h.2.1
  split
  · rename_i h
    rw [holds_pos,h₁ _ (by decide),decide_eq_true_eq]
    exact x.triple (by omega) h.1 h.2.1
  · exact holds_top

end Witness
end IMark.Long.Front.Local
