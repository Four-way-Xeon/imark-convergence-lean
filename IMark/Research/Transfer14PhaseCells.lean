import IMark.Research.Transfer14PhaseClause

/-!
# Semantics of the 25 quotient rows

An environment records actual zeros and the proposed alternative trace.
It also records the two division inputs separately, the residues of the
row centres, and a proposed counterexample to a local test. The proof
does not require arithmetic consistency between arbitrary assignments.
It constructs one consistent assignment from a hypothetical counterexample.
-/

namespace IMark.Long.Rank.Phase14.Local

open Transfer.Check

structure Witness where
  a : Nat
  f : Nat → Nat
  follows : Follows 1 4 a f
  n : Nat
  sep : ∀ m, a ≤ m → m ≤ n+51 → ∃ i, i < 4 ∧ zeroAt (value 1 4) (m+i) ≠ zeroAt f (m+i)
  large : 1296*(a+100) ≤ n
  s : Nat
  g : Nat
  h : Nat
  bad : Fault n s g h

namespace Witness

variable (x : Witness) {r i j k t d : Nat}

def center (r : Nat) := x.n / den r
def heap (r t : Nat) := x.center r + t - 58

def trueBit (r t : Nat) := zeroAt (value 1 4) (x.heap r t)
def guessBit (r t : Nat) := zeroAt x.f (x.heap r t)
def differs (r t : Nat) := x.trueBit r t != x.guessBit r t

def division (r i d : Nat) :=
  let m := x.heap r (i+4)
  decide (d ∣ m) && zeroAt (value 1 4) (m/d)

private def cell (a r t : Nat) : Bool :=
  match a with
  | 0 => x.trueBit r t
  | 1 => x.guessBit r t
  | 2 => x.differs r t
  | 3 => x.division r t 2
  | 4 => x.division r t 3
  | 5 => if t < 2 then decide (x.center r % 2 = t) else decide (x.center r % 3 = t-2)
  | _ => if r = 0 then decide (x.s = t) else
         if r = 1 then decide (x.g = t) else decide (x.h = t)

def env (a : Nat) : Bool := x.cell ((a-1)/3200) (((a-1)/128)%25) ((a-1)%128)

private theorem env_atom (hr : r < 25) (ht : t < 128) :
    x.env (atom k r t) = x.cell k r t := by
  unfold env atom
  congr 1 <;> omega

theorem val_p (hr : r < 25) (ht : t < 128) :
    x.env (p r t) = x.trueBit r t := x.env_atom (k := 0) hr ht

theorem val_q (hr : r < 25) (ht : t < 128) :
    x.env (q r t) = x.guessBit r t := x.env_atom (k := 1) hr ht

theorem val_dif (hr : r < 25) (ht : t < 128) :
    x.env (dif r t) = x.differs r t := x.env_atom (k := 2) hr ht

theorem val_half (hr : r < 25) (ht : t < 128) :
    x.env (half r t) = x.division r t 2 := x.env_atom (k := 3) hr ht

theorem val_third (hr : r < 25) (ht : t < 128) :
    x.env (third r t) = x.division r t 3 := x.env_atom (k := 4) hr ht

theorem val_clk (hr : r < 25) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    x.env (clk r d t) = decide (x.center r % d = t) := by
  rcases hd with rfl | rfl
  · rw [clk, ite_eq_left rfl, x.env_atom hr (by omega), cell, ite_eq_left ht]
  · rw [clk, ite_eq_right (by decide : ¬3 = 2), x.env_atom hr (by omega), cell,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem val_mode (ht : t < 128) :
    x.env (mode t) = decide (x.s = t) := x.env_atom (k := 6) (r := 0) (by decide) ht

theorem val_g (ht : t < 128) :
    x.env (mainAge t) = decide (x.g = t) := x.env_atom (k := 6) (r := 1) (by decide) ht

theorem val_h (ht : t < 128) :
    x.env (subAge t) = decide (x.h = t) := x.env_atom (k := 6) (r := 2) (by decide) ht

theorem height (hr : r < 25) : x.a + 100 ≤ x.center r := by
  have h := x.large
  unfold center
  have e : ∀ r : Fin 25, 0 < den r.val ∧ den r.val ≤ 1296 := by decide +kernel
  have d := (e ⟨r,hr⟩)
  have hd : 0 < den r ∧ den r ≤ 1296 := d
  apply (Nat.le_div_iff_mul_le hd.1).mpr
  have hm := Nat.mul_le_mul_left (x.a+100) hd.2
  omega

theorem center_two (hr : r < 25) (hr' : 5 ≤ r) :
    x.center (r-5) = x.center r / 2 := by
  have e : ∀ i : Fin 25, decide (5 ≤ i.val) →
      den (i.val-5) = den i.val * 2 := by decide +kernel
  rw [center, center, Nat.div_div_eq_div_mul, e ⟨r,hr⟩ (by simpa using hr')]

theorem center_three (hr : r < 25) (hr' : r % 5 ≠ 0) :
    x.center (r-1) = x.center r / 3 := by
  have e : ∀ i : Fin 25, decide (i.val % 5 ≠ 0) →
      den (i.val-1) = den i.val * 3 := by decide +kernel
  rw [center, center, Nat.div_div_eq_div_mul, e ⟨r,hr⟩ (by simpa using hr')]

private theorem gate_iff (hr : r < 25) (i : Nat) :
    0 ∈ divValues 1 4 (x.heap r (i+4)) ↔
      x.division r i 2 = true ∨ x.division r i 3 = true := by
  have hh := x.height hr
  have hp : 0 < x.heap r (i+4) := by unfold heap; omega
  simp only [division, zeroAt, Lift.zeroAt, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨2, by simp, by decide, hp, hd, rfl⟩, hz⟩
    · exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨3, by simp, by decide, hp, hd, rfl⟩, hz⟩

private theorem run {f : Nat → Nat} (hf : Follows 1 4 x.a f) (hr : r < 25) (i : Nat) :
    zeroAt f (x.heap r (i+4)) =
      !(zeroAt f (x.heap r i) || zeroAt f (x.heap r (i+3)) ||
        x.division r i 2 || x.division r i 3) := by
  have hh := x.height hr
  have ht : x.a+4 ≤ x.heap r (i+4) := by unfold heap; omega
  apply Bool.eq_iff_iff.mpr
  simp only [zeroAt, Lift.zeroAt, decide_eq_true_eq, Tracks.zero_iff hf ht,
    show x.heap r (i+4)-4 = x.heap r i by unfold heap; omega,
    show x.heap r (i+4)-1 = x.heap r (i+3) by unfold heap; omega,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  have hg := x.gate_iff hr i
  grind

private theorem nor_ok {a b c d y : Nat} (j : Nat)
    (he : x.env y = !(x.env a || x.env b || x.env c || x.env d)) :
    Holds x.env (nor y a b c d j) := by
  unfold nor
  repeat' first | split
  all_goals simp only [holds_union, holds_neg, holds_pos, he] <;> grind

private theorem unequal (hr : r < 25) (i : Nat) (hi : i < 109) :
    x.differs r (i+4) = true ∨ x.differs r (i+3) = true ∨
      x.differs r (i+2) = true ∨ x.differs r (i+1) = true := by
  have hh := x.height hr
  have hmax : x.center r ≤ x.n := Nat.div_le_self _ _
  obtain ⟨j,hj,hne⟩ := x.sep (x.heap r (i+1)) (by unfold heap; omega)
    (by unfold heap; omega)
  simp only [differs, trueBit, guessBit, bne_iff_ne]
  have he : x.heap r (i+1)+j = x.heap r (i+(j+1)) := by unfold heap; omega
  rw [he] at hne
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr hne))
  · exact Or.inr (Or.inr (Or.inl hne))
  · exact Or.inr (Or.inl hne)
  · exact Or.inl hne

private theorem gates_ok (hr : r < 25) (hi : i < 109) (hd : d = 2 ∨ d = 3)
    (j : Nat) : Holds x.env (gates r i d j) := by
  have hh := x.height hr
  have ht : (d-i%d)%d < d := Nat.mod_lt _ (by omega)
  have he : (d ∣ x.heap r (i+4)) ↔ x.center r % d = (d-i%d)%d := by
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
  by_cases hp : (if d = 2 then 5 ≤ r else r%5 ≠ 0)
  · rw [ite_eq_left hp]
    let row := if d = 2 then r-5 else r-1
    let col := 58-54/d+(i+(d-i%d)%d)/d
    have hrow : row < 25 := by unfold row; split <;> omega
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
      · rw [eq h]; simp [h]
      · simp [h]
    · rw [ite_eq_right hj, holds_union, holds_union, holds_pos, holds_neg, holds_neg,
        val, x.val_p hrow hcol, x.val_clk (by omega) hd ht]
      unfold trueBit division
      by_cases h : d ∣ x.heap r (i+4)
      · rw [eq h]; simp [h, he.mp h]
      · have h' := mt he.mpr h
        simp [h']
  · rw [ite_eq_right hp]
    exact holds_top

theorem row_ok (hr : r < 25) (i j : Nat) : Holds x.env (row r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i hi
  have hi' : i < 109 := by omega
  split
  · apply x.nor_ok
    rw [x.val_p (by omega) (by omega), x.val_p (by omega) (by omega),
      x.val_p (by omega) (by omega), x.val_half (by omega) (by omega),
      x.val_third (by omega) (by omega)]
    exact x.run (real_follows (by decide) (by decide) x.a) hr i
  split
  · apply x.nor_ok
    rw [x.val_q (by omega) (by omega), x.val_q (by omega) (by omega),
      x.val_q (by omega) (by omega), x.val_half (by omega) (by omega),
      x.val_third (by omega) (by omega)]
    exact x.run x.follows hr i
  split
  · rw [holds_union, holds_union, holds_neg, holds_pos, holds_pos,
      x.val_dif (by omega) (by omega), x.val_p (by omega) (by omega), x.val_q (by omega) (by omega)]
    unfold differs
    grind
  split
  · rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg,
      x.val_dif (by omega) (by omega), x.val_p (by omega) (by omega), x.val_q (by omega) (by omega)]
    unfold differs
    grind
  split
  · split
    · rw [holds_union, holds_union, holds_union, holds_pos, holds_pos, holds_pos, holds_pos,
        x.val_dif (by omega) (by omega), x.val_dif (by omega) (by omega), x.val_dif (by omega) (by omega),
        x.val_dif (by omega) (by omega)]
      simpa only [or_assoc] using x.unequal hr i hi'
    · exact holds_top
  split
  · exact x.gates_ok hr hi' (Or.inl rfl) _
  · exact x.gates_ok hr hi' (Or.inr rfl) _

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
end IMark.Long.Rank.Phase14.Local
