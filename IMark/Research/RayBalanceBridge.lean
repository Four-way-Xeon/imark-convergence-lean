import IMark.Research.RayBalanceClause
import IMark.Research.RayBalanceChildren

/-!
# Connecting the local growth formula to the actual game

The environment assigns true game outcomes to the twenty rows,
including the quotient indicators on the boundary. The shortage bit
records a five-heap count strictly below two.
-/

namespace IMark.Long.RayBalance

open Density Tracks

/-- The block coordinates used to formulate the local test. -/
def place (m r : Nat) := m * (2^(r/5) * 3^(r%5)) / 216

/-- The at most 112 tested positions, around the sixteen quotients by
`2^i * 3^j` with `0 ≤ i,j ≤ 3`. -/
def Around (m : Nat) : Prop :=
  ∀ r, r < 20 → r%5 ≠ 4 → ∀ n, place m r ≤ n+3 → n ≤ place m r+3 → Rule n

theorem place_bounds {m r : Nat} (hr : r < 20) (hs : r%5 ≠ 4) :
    m/216 ≤ place m r ∧ place m r ≤ m := by
  have h : ∀ i : Fin 20, i.val%5 ≠ 4 →
      1 ≤ 2^(i.val/5)*3^(i.val%5) ∧ 2^(i.val/5)*3^(i.val%5) ≤ 216 := by decide +kernel
  have e : 1 ≤ 2^(r/5)*3^(r%5) ∧ 2^(r/5)*3^(r%5) ≤ 216 := h ⟨r,hr⟩ hs
  have := Nat.mul_le_mul_left m e.2
  have := Nat.le_mul_of_pos_right m e.1
  unfold place
  omega

namespace Local

open Rank.Transfer.Check

/-- A hypothetical start of a new run at `5*m` far enough into a
tail obeying the restriction on deficient blocks. -/
structure Witness where
  m : Nat
  law : Around m
  large : 4320 ≤ m
  now : value 2 3 (5*m) = 0
  before : value 2 3 (5*m-5) ≠ 0

namespace Witness

variable (x : Witness) {r i j d e t : Nat}

private def coeff (r : Nat) := 2^(r/5) * 3^(r%5)
def center (r : Nat) := x.m*coeff r / 216
def heap (r i : Nat) := 5*x.center r+i-66
private abbrev Zero (r i : Nat) := value 2 3 (x.heap r i) = 0
private abbrev Hit (r i d : Nat) := d ∣ x.heap r i ∧ value 2 3 (x.heap r i/d) = 0

private def cell (k r i : Nat) :=
  if k = 0 then decide (x.Zero r i)
  else if k = 1 then decide (x.Hit r i 2)
  else if k = 2 then decide (x.Hit r i 3)
  else if k = 4 then decide (window 2 3 (x.heap r i) ≠ 2)
  else if i < 2 then decide (x.center r % 2 = i)
  else if i < 5 then decide (x.center r % 3 = i-2)
  else decide (x.center r % 9 = i-5)

def env (a : Nat) : Bool := x.cell ((a-1)/2560) (((a-1)/128)%20) ((a-1)%128)

private theorem cell_p (hr : r < 20) (hi : i < 128) (k : Nat) :
    x.env (p (r+20*k) i) = x.cell k r i := by
  unfold env p
  congr 1 <;> omega

private theorem val_p (hr : r < 20) (hi : i < 128) :
    x.env (p r i) = decide (x.Zero r i) := x.cell_p hr hi 0

private theorem val_gate (hr : r < 20) (hi : i < 128) (hd : d = 2 ∨ d = 3) :
    x.env (gate r d i) = decide (x.Hit r i d) := by
  rw [gate, x.cell_p hr hi]
  rcases hd with rfl|rfl <;> rfl

private theorem val_clk (hr : r < 20) (hd : d = 2 ∨ d = 3 ∨ d = 9) (he : e < d) :
    x.env (clk r d e) = decide (x.center r % d = e) := by
  unfold clk
  rw [show 60+r = r+20*3 by omega, x.cell_p hr (by split <;> first | omega | split <;> omega)]
  rcases hd with rfl|rfl|rfl
  · simp [cell, he]
  · simp [cell, show ¬ 2+e < 2 by omega, show 2+e < 5 by omega]
  · simp [cell, show ¬ 5+e < 2 by omega, show ¬ 5+e < 5 by omega]

private theorem height (r : Nat) : 20 ≤ x.center r := by
  have hl : 0 < coeff r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_right x.m hl
  have := x.large
  unfold center
  omega

private theorem to_parent (hr : r < 20) (hd : d = 2 ∨ d = 3) (ha : available r d) :
    x.center (parent r d) = x.center r / d := by
  have hmul : coeff r = coeff (parent r d)*d := by
    have test : ∀ r : Fin 20, ∀ d : Fin 4, (d.val = 2 ∨ d.val = 3) →
        available r.val d.val → coeff r.val = coeff (parent r.val d.val)*d.val := by
      decide +kernel
    exact test ⟨r,hr⟩ ⟨d,by omega⟩ hd ha
  unfold center
  rw [hmul, ← Nat.mul_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm 216,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by omega : 0 < d)]

private theorem divides (hd : d = 2 ∨ d = 3) (r i : Nat) :
    d ∣ x.heap r i ↔ x.center r % d = i % d := by
  have := x.height r
  unfold heap
  rcases hd with rfl|rfl <;> omega

private theorem at_parent (hr : r < 20) (hd : d = 2 ∨ d = 3) (ha : available r d)
    (hi : d ∣ x.heap r i) :
    x.heap r i / d = x.heap (parent r d) (column i d) := by
  have := x.height r
  unfold heap column at *
  rw [x.to_parent hr hd ha]
  rcases hd with rfl|rfl <;> omega

private theorem truth (r : Nat) (hi : 6 ≤ i) :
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

private theorem division_ok (hr : r < 20) (hi : 6 ≤ i ∧ i ≤ 126)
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
    have hp : parent r d < 20 := by unfold parent; split <;> omega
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

private theorem row_ok (hr : r < 20) (i j : Nat) : Holds x.env (row r i j) := by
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

private theorem clock_ok (hr : r < 20) (hd : d = 2 ∨ d = 3 ∨ d = 9) (i j : Nat) :
    Holds x.env (clock r d i j) := by
  unfold clock
  split
  · split
    · simp only [holds_union, holds_pos, x.val_clk hr (.inl rfl) (by decide : 0 < 2),
        x.val_clk hr (.inl rfl) (by decide : 1 < 2), decide_eq_true_eq]
      omega
    split
    · have h₃ : 3 = 2 ∨ 3 = 3 ∨ 3 = 9 := by decide
      simp only [holds_union, holds_pos, x.val_clk hr h₃ (by decide : 0 < 3),
        x.val_clk hr h₃ (by decide : 1 < 3), x.val_clk hr h₃ (by decide : 2 < 3),
        decide_eq_true_eq]
      omega
    have h₉ : 9 = 2 ∨ 9 = 3 ∨ 9 = 9 := by decide
    simp only [holds_union, holds_pos,
      x.val_clk hr h₉ (by decide : 0 < 9),
      x.val_clk hr h₉ (by decide : 1 < 9),
      x.val_clk hr h₉ (by decide : 2 < 9),
      x.val_clk hr h₉ (by decide : 3 < 9),
      x.val_clk hr h₉ (by decide : 4 < 9),
      x.val_clk hr h₉ (by decide : 5 < 9),
      x.val_clk hr h₉ (by decide : 6 < 9),
      x.val_clk hr h₉ (by decide : 7 < 9),
      x.val_clk hr h₉ (by decide : 8 < 9),
      decide_eq_true_eq]
    omega
  split
  · rw [holds_union, holds_neg, holds_neg, x.val_clk hr hd (by omega),
      x.val_clk hr hd (by omega), decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  exact holds_top

private theorem inherit_ok (hr : r < 20) (hd : d = 2 ∨ d = 3)
    (hi : i < 9) (e : Nat) : Holds x.env (inherit r d i e) := by
  unfold inherit
  split
  · rename_i ha
    have hp : parent r d < 20 := by unfold parent; split <;> omega
    have hc : 9 = 2 ∨ 9 = 3 ∨ 9 = 9 := by decide
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      x.val_clk hp hc hi, x.val_clk hr (Or.imp_right Or.inl hd) ha.2, x.val_clk hr hc (by omega),
      decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not, x.to_parent hr hd ha.1]
    rcases hd with rfl | rfl <;> omega
  exact holds_top

private theorem cross_ok (hr : r < 20) (hd : d = 2 ∨ d = 3) (i : Nat) :
    Holds x.env (cross r d i) := by
  unfold cross
  split
  · rename_i ha
    have hp : parent r d < 20 := by unfold parent; split <;> omega
    have hf : 5-d = 2 ∨ 5-d = 3 ∨ 5-d = 9 := by omega
    have hi : i/d < 5-d := by rcases hd with rfl|rfl <;> omega
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      x.val_clk hp hf hi, x.val_clk hr (Or.imp_right Or.inl hd) (Nat.mod_lt _ (by omega)),
      x.val_clk hr hf (Nat.mod_lt _ (by omega)), decide_eq_true_eq, decide_eq_false_iff_not,
      decide_eq_false_iff_not, x.to_parent hr hd ha.1]
    rcases hd with rfl|rfl <;> omega
  exact holds_top

private theorem link_ok (hr : r < 20) (i j : Nat) : Holds x.env (link r i j) := by
  unfold link
  split
  · rename_i hi
    split
    · rw [holds_union, holds_neg, holds_pos, x.val_clk hr (.inr (.inr rfl)) hi,
        x.val_clk hr (.inr (.inl rfl)) (by omega), decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    split
    · exact x.inherit_ok hr (.inl rfl) hi _
    split
    · exact x.inherit_ok hr (.inr rfl) hi _
    split
    · exact x.cross_ok hr (.inl rfl) _
    split
    · exact x.cross_ok hr (.inr rfl) _
    split
    · rw [holds_pos,x.val_clk (by decide) (.inr (.inl rfl)) (by decide), decide_eq_true_eq]
      change (x.m*648/216)%3 = 0
      omega
    exact holds_top
  exact holds_top

private theorem val_lost (hr : r < 20) (hi : i < 128) :
    x.env (lost r i) = decide (window 2 3 (x.heap r i) ≠ 2) := by
  rw [lost, show 80+r = r+20*4 by omega]
  exact x.cell_p hr hi 4

private theorem except_ok (hr : r < 20) (hi : i ≤ 122) (ht : t < 5) (hne : t ≠ j)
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

private theorem not_ne_iff {a b : Nat} : (¬ a ≠ b) ↔ a = b :=
  ⟨Classical.byContradiction, fun h no => no h⟩

private theorem shortage_ok (hr : r < 20) (i j : Nat) : Holds x.env (shortage r i j) := by
  unfold shortage
  split
  · rename_i hi
    have := x.height r
    have hl := x.val_lost hr (by omega : i < 128)
    split
    · rw [holds_union, holds_pos, hl, decide_eq_true_eq]
      by_cases he : window 2 3 (x.heap r i) = 2
      · right
        obtain ⟨t,ht,hne,hz⟩ := remaining he j
        apply x.except_ok hr hi.2.1 ht hne _ ht
        unfold Zero
        rwa [show x.heap r (i+t) = x.heap r i+t by unfold heap; omega]
      exact Or.inl he
    split
    · rename_i hj
      rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg, hl, x.val_p hr (by omega),
        x.val_p hr (by omega), decide_eq_false_iff_not, decide_eq_false_iff_not,
        decide_eq_false_iff_not, not_ne_iff]
      by_cases hx : x.Zero r (i+(j-10)/5)
      · by_cases hy : x.Zero r (i+(j-10)%5)
        · left
          left
          unfold Zero at hx hy
          rw [show x.heap r (i+(j-10)/5) = x.heap r i + (j-10)/5 by unfold heap; omega] at hx
          rw [show x.heap r (i+(j-10)%5) = x.heap r i + (j-10)%5 by unfold heap; omega] at hy
          exact full_of_two (by omega) hj.2.2 hx hy
        exact Or.inr hy
      exact Or.inl (Or.inr hx)
    exact holds_top
  exact holds_top

private theorem option_ok (hr : r < 20) (hi : i ≤ 122) (ht : t < 9) :
    x.env (option r i t) = true ↔ (x.center r+i/5-13)%9 = t := by
  have := x.height r
  rw [option, x.val_clk hr (.inr (.inr rfl)) (by omega), decide_eq_true_eq]
  omega

private theorem passes_ok (hr : r < 20) (he : e < 3) (i j : Nat) :
    Holds x.env (passes r e i j) := by
  simp only [passes]
  split
  · rename_i hi
    have hs : r+1 < 20 := by omega
    have h₁ := x.height r
    have h₃ : x.center r = x.center (r+1)/3 := by
      have hq := x.to_parent hs (.inr rfl) (by simp [available]; omega)
      simpa [parent] using hq
    let c := neg (clk (r+1) 3 e) ||| pos (option r i 0) ||| pos (option r i 1) |||
      pos (option r i 2)
    by_cases hc : Holds x.env c
    · split
      · exact holds_union.mpr (Or.inl (holds_union.mpr (Or.inl hc)))
      · exact holds_union.mpr
          (Or.inl (holds_union.mpr (Or.inl (holds_union.mpr (Or.inl hc)))))
    unfold c at hc
    rw [holds_union,holds_union,holds_union,holds_neg,holds_pos,holds_pos,holds_pos,
      x.val_clk hs (.inr (.inl rfl)) he, x.option_ok hr (by omega) (by decide : 0 < 9),
      x.option_ok hr (by omega) (by decide : 1 < 9),
      x.option_ok hr (by omega) (by decide : 2 < 9),decide_eq_false_iff_not] at hc
    let n := x.center r+i/5-13
    have hp : x.center (r+1)%3 = e := by omega
    have hq : 3 ≤ n%9 := by unfold n; omega
    have hh : x.center r ≤ n+3 ∧ n ≤ x.center r+3 := by
      unfold shift at hi
      unfold n
      omega
    have ha : x.heap r i = 5*n-1 := by unfold heap n; omega
    have child (j : Nat) (hj : j < 3) (hf : hits (3*n+j) = 2) :
        Holds x.env (neg (lost (r+1) (shift i e + 5*j))) := by
      have hb : x.heap (r+1) (shift i e+5*j) = 5*(3*n+j)-1 := by
        unfold heap n shift at *
        omega
      rw [holds_neg, x.val_lost hs (by omega), decide_eq_false_iff_not, not_ne_iff, hb]
      exact hf
    have rule := x.law r hr hi.1 n hh.1 hh.2 hq
    split
    · rename_i hj
      by_cases hm : hits n = 2
      · exact holds_union.mpr (Or.inr (child j hj (rule hm j hj)))
      apply holds_union.mpr
      left
      apply holds_union.mpr
      right
      rw [holds_pos,x.val_lost hr (by omega),decide_eq_true_eq,ha]
      exact hm
    have someFull : ∃ k, k < 3 ∧ hits (3*n+k) = 2 := by
      rcases full_relative (n := n) (by omega) with full|found
      · exact ⟨0,by decide,rule full 0 (by decide)⟩
      exact found
    obtain ⟨k,hk,heq⟩ := someFull
    have hgood := child k hk heq
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
    · exact holds_union.mpr
        (Or.inl (holds_union.mpr (Or.inl (holds_union.mpr (Or.inr hgood)))))
    · exact holds_union.mpr (Or.inl (holds_union.mpr (Or.inr hgood)))
    · exact holds_union.mpr (Or.inr hgood)
  exact holds_top

private theorem main : x.center 18 = x.m := by
  change x.m*216/216 = x.m
  exact Nat.mul_div_cancel _ (by decide)

theorem models (a : Nat) : Holds x.env (input a) := by
  unfold input clause
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok (by omega) (by split <;> first | omega | split <;> omega) _ _
  split
  · exact x.link_ok (by omega) _ _
  split
  · exact x.shortage_ok (by omega) _ _
  split
  · exact x.passes_ok (by omega) (by omega) _ _
  split
  · rw [holds_pos,x.val_p (by decide) (by decide), decide_eq_true_eq, Zero, heap, x.main,
      Nat.add_sub_cancel]
    exact x.now
  rw [holds_neg,x.val_p (by decide) (by decide), decide_eq_false_iff_not, Zero, heap, x.main,
    show 5*x.m+61-66 = 5*x.m-5 by omega]
  exact x.before

end Witness
end Local
end IMark.Long.RayBalance
