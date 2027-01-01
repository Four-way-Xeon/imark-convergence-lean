import IMark.Research.OddBlock23Clause
import IMark.Research.RaySupport

/-!
# Checking the local implication for single-zero blocks

The nine rows use the same quotient links and residue clocks as the
support test. Here a nonexceptional block may contain no zeros at all.
As soon as one entry is zero, the absence of a singleton forces another.
-/

namespace IMark.Long.OddBlock23.Local

open Density Tracks Rank.Transfer.Check RaySupport

structure Witness where
  B : Nat
  m : Nat
  law : ∀ n, B ≤ n → n ≤ m+7 → ¬ Special n → window 2 3 (5*n-1) ≠ 1
  large : 36*(B+20) ≤ m
  empty : window 2 3 (5*m-1) = 0
  off : ¬ Special m

namespace Witness

variable (x : Witness) {r i j d e t : Nat}

private def coeff (r : Nat) := 2^(r/3) * 3^(r%3)
def center (r : Nat) := x.m*coeff r / 36
def heap (r i : Nat) := 5*x.center r+i-60
private abbrev Zero (r i : Nat) := value 2 3 (x.heap r i) = 0
private abbrev Hit (r i d : Nat) := d ∣ x.heap r i ∧ value 2 3 (x.heap r i/d) = 0

private def cell (k r i : Nat) :=
  if k = 0 then decide (x.Zero r i)
  else if k = 1 then decide (x.Hit r i 2)
  else if k = 2 then decide (x.Hit r i 3)
  else if i < 2 then decide (x.center r % 2 = i)
  else if i < 5 then decide (x.center r % 3 = i-2)
  else decide (x.center r % 27 = i-5)

def env (a : Nat) : Bool := x.cell ((a-1)/1152) (((a-1)/128)%9) ((a-1)%128)

private theorem cell_p (hr : r < 9) (hi : i < 128) (k : Nat) :
    x.env (p (r+9*k) i) = x.cell k r i := by
  unfold env p
  congr 1 <;> omega

private theorem val_p (hr : r < 9) (hi : i < 128) :
    x.env (p r i) = decide (x.Zero r i) := x.cell_p hr hi 0

private theorem val_gate (hr : r < 9) (hi : i < 128) (hd : d = 2 ∨ d = 3) :
    x.env (gate r d i) = decide (x.Hit r i d) := by
  rw [gate, x.cell_p hr hi]
  rcases hd with rfl|rfl <;> rfl

private theorem val_clk (hr : r < 9) (hd : d = 2 ∨ d = 3 ∨ d = 27) (he : e < d) :
    x.env (clk r d e) = decide (x.center r % d = e) := by
  unfold clk
  rw [show 27+r = r+9*3 by omega, x.cell_p hr (by split <;> first | omega | split <;> omega)]
  rcases hd with rfl|rfl|rfl
  · simp [cell, he]
  · simp [cell, show ¬ 2+e < 2 by omega, show 2+e < 5 by omega]
  · simp [cell, show ¬ 5+e < 2 by omega, show ¬ 5+e < 5 by omega]

private theorem height (r : Nat) : x.B+20 ≤ x.center r := by
  have hl : 0 < coeff r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_right x.m hl
  have := x.large
  unfold center
  omega

private theorem ceiling (hr : r < 9) : x.center r ≤ x.m := by
  have h : ∀ r : Fin 9, coeff r.val ≤ 36 := by decide +kernel
  have hc : coeff r ≤ 36 := h ⟨r,hr⟩
  have := Nat.mul_le_mul_left x.m hc
  unfold center
  omega

private theorem to_parent (hr : r < 9) (hd : d = 2 ∨ d = 3) (ha : available r d) :
    x.center (parent r d) = x.center r / d := by
  have hmul : coeff r = coeff (parent r d)*d := by
    have test : ∀ r : Fin 9, ∀ d : Fin 4, (d.val = 2 ∨ d.val = 3) →
        available r.val d.val → coeff r.val = coeff (parent r.val d.val)*d.val := by
      decide +kernel
    exact test ⟨r,hr⟩ ⟨d,by omega⟩ hd ha
  unfold center
  rw [hmul, ← Nat.mul_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm 36,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by omega : 0 < d)]

private theorem divides (hd : d = 2 ∨ d = 3) (r i : Nat) :
    d ∣ x.heap r i ↔ x.center r % d = i % d := by
  have := x.height r
  unfold heap
  rcases hd with rfl|rfl <;> omega

private theorem at_parent (hr : r < 9) (hd : d = 2 ∨ d = 3) (ha : available r d)
    (hi : d ∣ x.heap r i) :
    x.heap r i / d = x.heap (parent r d) (column i d) := by
  have := x.height r
  unfold heap column at *
  rw [x.to_parent hr hd ha]
  rcases hd with rfl|rfl <;> omega

private theorem truth (r : Nat) (hi : 21 ≤ i) :
    x.Zero r i ↔ ¬ x.Zero r (i-3) ∧ ¬ x.Zero r (i-2) ∧
      ¬ x.Hit r i 2 ∧ ¬ x.Hit r i 3 := by
  have := x.height r
  have hm : 3 ≤ x.heap r i := by unfold heap; omega
  unfold Zero
  rw [real_zero_iff (by decide) (by decide) hm,
    show x.heap r i-3 = x.heap r (i-3) by unfold heap; omega,
    show x.heap r i-2 = x.heap r (i-2) by unfold heap; omega]
  have hg : 0 ∈ divValues 2 3 (x.heap r i) ↔ x.Hit r i 2 ∨ x.Hit r i 3 := by
    refine ⟨gate_cases, ?_⟩
    rintro (⟨hd,hz⟩|⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
  rw [hg,not_or]

private theorem division_ok (hr : r < 9) (hi : 21 ≤ i ∧ i ≤ 99)
    (hd : d = 2 ∨ d = 3) (j : Nat) : Holds x.env (division r i d j) := by
  have gp := x.val_gate hr (by omega : i < 128) hd
  have gc := x.val_clk hr (Or.imp_right Or.inl hd) (Nat.mod_lt i (by omega : 0 < d))
  unfold division
  split
  · rw [holds_union, holds_neg, holds_neg, x.val_p hr (by omega), gp, decide_eq_false_iff_not,
      decide_eq_false_iff_not]
    have hh := x.truth r hi.1
    rcases hd with rfl | rfl <;> grind
  split
  · rw [holds_union, holds_neg, holds_pos, gp, gc, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : x.Hit r i d
    · exact Or.inr ((x.divides hd r i).mp h.1)
    exact Or.inl h
  split
  · rename_i ha
    have hp : parent r d < 9 := by unfold parent; split <;> omega
    have hc : column i d < 128 := by unfold column; rcases hd with rfl|rfl <;> omega
    have eq : x.Hit r i d ↔ x.center r % d = i % d ∧ x.Zero (parent r d) (column i d) := by
      constructor
      · rintro ⟨dv,hz⟩
        exact ⟨(x.divides hd _ _).mp dv, by unfold Zero; rwa [x.at_parent hr hd ha dv] at hz⟩
      · rintro ⟨he,hz⟩
        have dv := (x.divides hd _ _).mpr he
        exact ⟨dv, by rwa [x.at_parent hr hd ha dv]⟩
    split <;> simp only [holds_union, holds_neg, holds_pos, gp, gc,
      x.val_p hp hc, decide_eq_true_eq, decide_eq_false_iff_not, eq] <;> grind
  exact holds_top

private theorem row_ok (hr : r < 9) (i j : Nat) : Holds x.env (row r i j) := by
  unfold row
  split
  · rename_i hi
    have hy := x.truth r hi.1
    have hp := x.val_p hr (by omega : i < 128)
    have h₂ := x.val_p hr (by omega : i-2 < 128)
    have h₃ := x.val_p hr (by omega : i-3 < 128)
    have g₂ := x.val_gate hr (by omega : i < 128) (.inl rfl)
    have g₃ := x.val_gate hr (by omega : i < 128) (.inr rfl)
    split
    · simp only [holds_union, holds_pos, hp, h₂, h₃, g₂, g₃, decide_eq_true_eq]
      grind
    split
    · simp only [holds_union, holds_neg, hp, h₂, decide_eq_false_iff_not]
      grind
    split
    · simp only [holds_union, holds_neg, hp, h₃, decide_eq_false_iff_not]
      grind
    split
    · exact x.division_ok hr hi (.inl rfl) _
    · exact x.division_ok hr hi (.inr rfl) _
  exact holds_top

private theorem clock_ok (hr : r < 9) (hd : d = 2 ∨ d = 3 ∨ d = 27) (i j : Nat) :
    Holds x.env (clock r d i j) := by
  unfold clock
  split
  · split
    · simp only [holds_union, holds_pos, x.val_clk hr (.inl rfl) (by decide : 0 < 2),
        x.val_clk hr (.inl rfl) (by decide : 1 < 2), decide_eq_true_eq]
      omega
    split
    · have h₃ : 3 = 2 ∨ 3 = 3 ∨ 3 = 27 := by decide
      simp only [holds_union, holds_pos, x.val_clk hr h₃ (by decide : 0 < 3),
        x.val_clk hr h₃ (by decide : 1 < 3), x.val_clk hr h₃ (by decide : 2 < 3),
        decide_eq_true_eq]
      omega
    exact holds_top
  split
  · rw [holds_union, holds_neg, holds_neg, x.val_clk hr hd (by omega),
      x.val_clk hr hd (by omega), decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  exact holds_top

private theorem inherit_ok (hr : r < 9) (hd : d = 2 ∨ d = 3)
    (hi : i < 27) (e : Nat) : Holds x.env (inherit r d i e) := by
  unfold inherit
  split
  · rename_i ha
    have hp : parent r d < 9 := by unfold parent; split <;> omega
    have hc : 27 = 2 ∨ 27 = 3 ∨ 27 = 27 := by decide
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      x.val_clk hp hc hi, x.val_clk hr (Or.imp_right Or.inl hd) ha.2, x.val_clk hr hc (by omega),
      decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not, x.to_parent hr hd ha.1]
    rcases hd with rfl | rfl <;> omega
  exact holds_top

private theorem link_ok (hr : r < 9) (i j : Nat) : Holds x.env (link r i j) := by
  unfold link
  split
  · rename_i hi
    split
    · rw [holds_union, holds_neg, holds_pos, x.val_clk hr (.inr (.inr rfl)) hi,
        x.val_clk hr (.inr (.inl rfl)) (by omega), decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    split
    · exact x.inherit_ok hr (.inl rfl) hi _
    · exact x.inherit_ok hr (.inr rfl) hi _
  exact holds_top

private theorem except_ok (hr : r < 9) (hi : i ≤ 95) (ht : t < 5) (hne : t ≠ j)
    (he : x.Zero r (i+t)) {k : Nat} (hk : t < k) : Holds x.env (except r i j k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [except]
    split
    · exact ih (by omega)
    rw [holds_union]
    by_cases eq : t = k
    · subst t
      left
      rwa [holds_pos, x.val_p hr (by omega), decide_eq_true_eq]
    exact Or.inr (ih (by omega))

private theorem at_least_one {a j : Nat} (hj : j < 5)
    (h : value 2 3 (a+j) = 0) : 1 ≤ window 2 3 a := by
  have t := mark_iff.mpr h
  unfold window count
  rw [show 5 = j+(5-j) by omega,total_add,show 5-j = 4-j+1 by omega,total]
  omega

private theorem remaining {a : Nat} (hw : window 2 3 a = 2) (j : Nat) :
    ∃ t, t < 5 ∧ t ≠ j ∧ value 2 3 (a+t) = 0 := by
  apply Classical.byContradiction
  intro no
  have le (i : Nat) (hi : i < 5) : mark 2 3 (a+i) ≤ if i = j then 1 else 0 := by
    unfold mark
    split
    · rename_i he
      rw [ite_eq_left (show i = j from Classical.byContradiction fun e => no ⟨i,hi,e,he⟩)]
      exact Nat.le_refl 1
    exact Nat.zero_le _
  have h₀ := le 0 (by decide)
  have h₁ := le 1 (by decide)
  have h₂ := le 2 (by decide)
  have h₃ := le 3 (by decide)
  have h₄ := le 4 (by decide)
  simp only [window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at hw h₀
  split at h₀ <;> split at h₁ <;> split at h₂ <;> split at h₃ <;> split at h₄ <;> omega

private theorem allowed_ok (hr : r < 9) (hi : i ≤ 95) (ht : t < 27) :
    x.env (allowed r i t) = true ↔ (x.center r+(i+1)/5-12)%27 = t := by
  have := x.height r
  rw [allowed, x.val_clk hr (.inr (.inr rfl)) (by omega), decide_eq_true_eq]
  omega

private theorem support_ok (hr : r < 9) (i j : Nat) : Holds x.env (support r i j) := by
  unfold support
  split
  · rename_i hi
    have hh := x.height r
    simp only [holds_union, holds_pos, x.allowed_ok hr hi.2.1 (by decide : 26 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 0 < 27), x.allowed_ok hr hi.2.1 (by decide : 1 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 2 < 27), x.allowed_ok hr hi.2.1 (by decide : 4 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 6 < 27)]
    let n := x.center r+(i+1)/5-12
    by_cases hs : Special n
    · left; left
      unfold Special n at hs
      omega
    by_cases hz : x.Zero r (i+j)
    · right
      have hh₁ := x.law n (by unfold n; omega) (by have := x.ceiling hr; unfold n; omega) hs
      have pos : 1 ≤ window 2 3 (5*n-1) := by
        apply at_least_one hi.2.2.2
        unfold Zero heap at hz
        rwa [show 5*x.center r+(i+j)-60 = 5*n-1+j by unfold n; omega] at hz
      have cap := (window_info (.inr ⟨rfl,rfl⟩ : Row 2 3) (5*n-1)).1
      obtain ⟨t,ht,hne,he⟩ := remaining (a := 5*n-1) (by omega) j
      apply x.except_ok hr hi.2.1 ht hne _ ht
      unfold Zero heap
      rwa [show 5*x.center r+(i+t)-60 = 5*n-1+t by unfold n; omega]
    left; right
    rwa [holds_neg, x.val_p hr (by omega), decide_eq_false_iff_not]
  exact holds_top

private theorem main : x.center 8 = x.m := by
  change x.m * 36 / 36 = x.m
  exact Nat.mul_div_cancel _ (by decide)

private theorem root_ok (i : Nat) : Holds x.env (root i) := by
  unfold root
  split
  · rename_i hi
    rw [holds_neg,x.val_p (by decide) (by omega),decide_eq_false_iff_not,Zero,heap,x.main]
    intro hz
    have hm := x.large
    rw [show 5*x.m+(59+i)-60 = 5*x.m-1+i by omega] at hz
    have := at_least_one hi hz
    rw [x.empty] at this
    omega
  split
  · rw [holds_neg,x.val_clk (by decide) (.inr (.inr rfl)) (by omega),
      decide_eq_false_iff_not, x.main]
    have := x.off
    unfold Special at this
    omega
  exact holds_top

theorem models (a : Nat) : Holds x.env (input a) := by
  unfold input clause
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok (by omega) (by split <;> first | omega | split <;> omega) _ _
  split
  · exact x.link_ok (by omega) _ _
  split
  · exact x.support_ok (by omega) _ _
  exact x.root_ok _

end Witness
end IMark.Long.OddBlock23.Local
