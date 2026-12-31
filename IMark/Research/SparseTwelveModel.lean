import IMark.Research.SparseTwelveClause
import IMark.Research.Tracks

/-!
# Soundness of the table at 6*n

An active row uses the integer centre ⌊6*n / scale12 r⌋. Its clock
gives the remainder modulo two and modulo three. The first clock in
the next binary row supplies the second binary digit of that centre.
-/

namespace IMark.Long.Train

/-- The reported centre m is a multiple of twelve, so the corresponding
heap 5*m is a multiple of sixty. The numerator 6 permits divisions and
multiplications by powers of two and three around n. -/
def TwelveNear (u v n : Nat) : Prop :=
  ∃ r m, r < 49 ∧ scale12 r ≤ 2592 ∧ 6*n/scale12 r ≤ m+20 ∧
    m ≤ 6*n/scale12 r+21 ∧ 12 ∣ m ∧ value u v (5*m) = 0

namespace TwelveTest

open Rank.Transfer.Check

structure Witness where
  u : Nat
  v : Nat
  n : Nat
  hu : 0 < u
  hv : u < v
  sum : u+v = 5
  high : 57024 ≤ n
  six : 6 ∣ n
  odd : ¬12 ∣ n
  hit : value u v (5*n) = 0
  missing : ¬ TwelveNear u v n

namespace Witness

variable (x : Witness) {r i j k t d : Nat}

def center (r : Nat) := 6*x.n/scale12 r
def heap (r t : Nat) := 5*x.center r+t-108

def env (a : Nat) : Bool :=
  if a < 12545 then decide (value x.u x.v (x.heap ((a-1)/224) ((a-1)%224)) = 0)
  else
    let r := (a-12545)/5
    let t := (a-12545)%5
    if t < 2 then decide (x.center r%2 = t) else decide (x.center r%3 = t-2)

theorem val_p (hr : r < 56) (ht : t < 224) :
    x.env (p r t) = decide (value x.u x.v (x.heap r t) = 0) := by
  unfold env p
  rw [ite_eq_left (by omega),show (1+r*224+t-1)/224 = r by omega,
    show (1+r*224+t-1)%224 = t by omega]

theorem val_clk (hr : r < 56) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    x.env (clk r d t) = decide (x.center r%d = t) := by
  unfold clk env
  rcases hd with rfl|rfl
  · simp only [↓reduceIte,ite_eq_right (show ¬12545+5*r+t < 12545 by omega)]
    rw [show (12545+5*r+t-12545)/5 = r by omega,
      show (12545+5*r+t-12545)%5 = t by omega,ite_eq_left ht]
  · simp only [ite_eq_right (show ¬3 = 2 by decide),
      ite_eq_right (show ¬12545+5*r+(2+t) < 12545 by omega)]
    rw [show (12545+5*r+(2+t)-12545)/5 = r by omega,
      show (12545+5*r+(2+t)-12545)%5 = 2+t by omega,ite_eq_right (by omega),
      Nat.add_sub_cancel_left]

theorem height (hr : r < 49) (hc : r%7 < 6) : 22 ≤ x.center r := by
  have tab : ∀ i : Fin 49, i.val%7 < 6 → scale12 i.val ≤ 15552 := by decide +kernel
  have hs : scale12 r ≤ 15552 := tab ⟨r,hr⟩ hc
  have hp : 0 < scale12 r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := x.high
  exact (Nat.le_div_iff_mul_le hp).mpr (by omega)

theorem center_two (r : Nat) : x.center (r+7) = x.center r / 2 := by
  have he : scale12 (r+7) = scale12 r * 2 := by
    unfold scale12
    rw [show (r+7)/7 = r/7+1 by omega,show (r+7)%7 = r%7 by omega,Nat.pow_succ]
    ac_rfl
  rw [center,center,he,Nat.div_div_eq_div_mul]

theorem center_three (hr : r%7 < 6) : x.center (r+1) = x.center r / 3 := by
  have he : scale12 (r+1) = scale12 r * 3 := by
    unfold scale12
    rw [show (r+1)/7 = r/7 by omega,show (r+1)%7 = r%7+1 by omega,Nat.pow_succ]
    ac_rfl
  rw [center,center,he,Nat.div_div_eq_div_mul]

private theorem gate (hr : r < 49) (hc : r%7 < 6) (hi : i ≤ 216) (hd : d = 2 ∨ d = 3) :
    (d ∣ x.heap r i ∧ value x.u x.v (x.heap r i/d) = 0) ↔
    (x.env (clk r d (i%d)) = true ∧
      x.env (if d = 2 then half r i else third r i) = true) := by
  have hh := x.height hr hc
  have ht := Nat.mod_lt i (show 0 < d by omega)
  have eq : d ∣ x.heap r i ↔ x.center r % d = i%d := by
    unfold heap
    rcases hd with rfl | rfl <;> omega
  rw [x.val_clk (by omega) hd ht,decide_eq_true_eq,← eq]
  by_cases h : d ∣ x.heap r i
  · have he := eq.mp h
    rw [and_iff_right h,and_iff_right h]
    rcases hd with rfl|rfl
    · rw [ite_eq_left rfl,half,x.val_p (by omega) (by omega),decide_eq_true_eq]
      rw [show x.heap (r+7) (54+(i+5*(i%2))/2) = x.heap r i/2 by
        unfold heap
        rw [x.center_two]
        omega]
    · rw [ite_eq_right (by decide : ¬3 = 2),third,x.val_p (by omega) (by omega),
        decide_eq_true_eq]
      rw [show x.heap (r+1) (72+(i+5*(i%3))/3) = x.heap r i/3 by
        unfold heap
        rw [x.center_three hc]
        omega]
  simp [h]

private theorem gates (hr : r < 49) (hc : r%7 < 6) (hi : i ≤ 216) :
    0 ∈ divValues x.u x.v (x.heap r i) ↔
    (x.env (clk r 2 (i%2)) = true ∧ x.env (half r i) = true) ∨
    (x.env (clk r 3 (i%3)) = true ∧ x.env (third r i) = true) := by
  have h₂ := x.gate hr hc hi (Or.inl (rfl : 2 = 2))
  have h₃ := x.gate hr hc hi (Or.inr (rfl : 3 = 3))
  simp only [↓reduceIte,ite_eq_right (by decide : ¬3 = 2)] at h₂ h₃
  rw [← h₂,← h₃]
  have hh := x.height hr hc
  have hp : 0 < x.heap r i := by unfold heap; omega
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,hp,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,hp,hd,rfl⟩,hz⟩

private theorem run (hr : r < 49) (hc : r%7 < 6) (lo : 4 ≤ i) (hi : i ≤ 216) :
    x.env (p r i) = true ↔ x.env (p r (i-x.u)) ≠ true ∧ x.env (p r (i-x.v)) ≠ true ∧
      ¬ ((x.env (clk r 2 (i%2)) = true ∧ x.env (half r i) = true) ∨
         (x.env (clk r 3 (i%3)) = true ∧ x.env (third r i) = true)) := by
  have hh := x.height hr hc
  have hu := x.hu
  have hs := x.sum
  have hv := x.hv
  have ht : x.v ≤ x.heap r i := by unfold heap; omega
  rw [x.val_p (by omega) (by omega),x.val_p (by omega) (by omega),
    x.val_p (by omega) (by omega),← x.gates hr hc hi]
  simp only [ne_eq,decide_eq_true_eq,Tracks.real_zero_iff hu hv ht,
    show x.heap r i-x.u = x.heap r (i-x.u) by unfold heap; omega,
    show x.heap r i-x.v = x.heap r (i-x.v) by unfold heap; omega]
  exact and_left_comm

private theorem update_ok {z a b e h f t : Nat} (j : Nat)
    (he : x.env z = true ↔ x.env a ≠ true ∧ x.env b ≠ true ∧
      ¬ ((x.env e = true ∧ x.env h = true) ∨ (x.env f = true ∧ x.env t = true))) :
    Holds x.env (update z a b e h f t j) := by
  unfold update
  repeat' first | split
  all_goals simp only [holds_union,holds_neg,holds_pos] <;> grind

private theorem pass_ok {z a b e h f t q : Nat} (j : Nat)
    (he : x.env z = true ↔ x.env a ≠ true ∧ x.env b ≠ true ∧
      ¬ ((x.env e = true ∧ x.env h = true) ∨ (x.env f = true ∧ x.env t = true)))
    (hq : x.env q = true → x.env a ≠ true ∧ x.env b ≠ true) :
    Holds x.env (pass z q e h f t j) := by
  unfold pass
  repeat' first | split
  all_goals simp only [holds_union,holds_neg,holds_pos] <;> grind

theorem row_ok (r i j : Nat) : Holds x.env (row x.u x.v r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i h
  have hr : r < 49 := by omega
  have hc : r%7 < 6 := by omega
  have hh := x.height hr hc
  have calc' := x.run hr hc (show 4 ≤ i by omega) (by omega)
  split
  · exact x.update_ok _ calc'
  split
  · rename_i hq
    apply x.pass_ok _ calc'
    intro prior
    rw [x.val_p (by omega) (by omega),decide_eq_true_eq] at prior
    have hu := x.hu
    have hv := x.hv
    have hs := x.sum
    have ha := Tracks.add_u_ne hu prior
    have hb := Tracks.add_v_ne (show 0 < x.v by omega) prior
    simp only [ne_eq,x.val_p (by omega : r < 56) (by omega : i-x.u < 224),
      x.val_p (by omega : r < 56) (by omega : i-x.v < 224),decide_eq_true_eq]
    rw [show x.heap r (i-x.u) = x.heap r (i-5)+x.v by unfold heap; omega,
      show x.heap r (i-x.v) = x.heap r (i-5)+x.u by unfold heap; omega]
    exact ⟨hb,ha⟩
  split
  · rename_i cond
    let q := (228-i)/5
    have hq : 3 ≤ q ∧ q ≤ 44 := by unfold q; omega
    dsimp only
    simp only [holds_union,holds_neg,x.val_p (by omega : r < 56) (by omega : i < 224),
      x.val_clk (by omega : r < 56) (Or.inl rfl) (show (228-i)/5%2 < 2 by omega),
      x.val_clk (by omega : r+7 < 56) (Or.inl rfl) (show ((228-i)/5/2)%2 < 2 by omega),
      x.val_clk (by omega : r < 56) (Or.inr rfl) (show (228-i)/5%3 < 3 by omega),
      x.center_two,decide_eq_false_iff_not]
    apply Classical.byContradiction
    intro no
    rw [not_or,not_or,not_or] at no
    have h₂ := Classical.not_not.mp no.1.1.2
    have h₄ := Classical.not_not.mp no.1.2
    have h₃ := Classical.not_not.mp no.2
    apply x.missing
    let m := x.center r+24-q
    refine ⟨r,m,hr,cond.2,?_,?_,?_,?_⟩
    · change x.center r ≤ m+20
      unfold m
      omega
    · change m ≤ x.center r+21
      unfold m
      omega
    · unfold m q
      omega
    · rw [show 5*m = x.heap r i by unfold m q heap; omega]
      exact Classical.not_not.mp no.1.1.1
  · exact holds_top

theorem clock_ok (r j : Nat) : Holds x.env (clock r j) := by
  unfold clock
  by_cases hr : 56 ≤ r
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


private theorem root_ok (j : Nat) : Holds x.env (root j) := by
  have hn := x.six
  have ho := x.odd
  have h₈ : x.center 8 = x.n := by
    rw [center,show scale12 8 = 6 by decide]
    omega
  have h₁₅ : x.center 15 = x.n/2 := by
    rw [center,show scale12 15 = 12 by decide]
    omega
  have h₀ : x.center 0 = 6*x.n := by rw [center,show scale12 0 = 1 by decide,Nat.div_one]
  have h₁ : x.center 1 = 2*x.n := by
    rw [center,show scale12 1 = 3 by decide]
    omega
  have h₇ : x.center 7 = 3*x.n := by
    rw [center,show scale12 7 = 2 by decide]
    omega
  unfold root
  split
  · rw [holds_pos,x.val_p (by decide) (by decide),decide_eq_true_eq,heap,h₈,Nat.add_sub_cancel]
    exact x.hit
  repeat' first | split
  all_goals
    rw [holds_pos,x.val_clk (by decide) (by decide) (by decide),decide_eq_true_eq]
    omega

theorem models (m : Nat) : Holds x.env (input x.u x.v m) := by
  unfold input part
  split
  · exact x.row_ok _ _ _
  split
  · exact x.clock_ok _ _
  exact x.root_ok _

end Witness
end TwelveTest
end IMark.Long.Train
