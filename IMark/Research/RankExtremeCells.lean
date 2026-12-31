import IMark.Research.RankExtremeClauses
import IMark.Research.Tracks

/-!
# Interpreting the local obstruction

A putative counterexample supplies an actual environment, with clocks
set by integer division. Every leaf of a resolution proof will refer
to a clause satisfied by this environment.
-/

namespace IMark.Long.Rank.Phase.Extreme

open Transfer.Check
open scoped Classical

def Mark (u m : Nat) : Prop :=
  value u (5-u) m = 0 ∧ value u (5-u) (m-(3-u)) = 0

structure Age (u n : Nat) (b : Bool) (d g : Nat) : Prop where
  bound : g < choices d
  hit : Mark u (n/d-g)
  recent : ∀ j, j < g → ¬ Mark u (n/d-j)
  phase : (n/d-g)%5 = residue u b d

structure Witness where
  u : Nat
  game : u = 1 ∨ u = 2
  n : Nat
  big : 2700 ≤ n
  b : Bool
  ages : ∀ d, relevant d → ∃ g, Age u n b d g

namespace Witness

variable (x : Witness) {d k i j r e g : Nat}

def heap (d i : Nat) := x.n/d+i-30

def time (d j : Nat) : Bool :=
  if j < 2 then decide (x.n/d%2 = j)
  else if j < 5 then decide (x.n/d%3 = j-2)
  else decide (x.n/d%5 = j-5)

noncomputable def env (a : Nat) : Bool :=
  if a < 6001 then decide (value x.u (5-x.u) (x.heap ((a-1)/64) ((a-1)%64)) = 0)
  else if a < 8001 then x.time ((a-6001)/16) ((a-6001)%16)
  else if a < 8401 then decide (Age x.u x.n x.b ((a-8001)/32) ((a-8001)%32))
  else x.b

theorem val_p (hd : d ≤ 81) (hi : i < 64) :
    x.env (p d i) = decide (value x.u (5-x.u) (x.heap d i) = 0) := by
  rw [env, ite_eq_left (by unfold p; omega),
    show (p d i - 1)/64 = d by unfold p; omega,
    show (p d i - 1)%64 = i by unfold p; omega]

theorem val_clk (hd : d ≤ 81) (hk : k = 2 ∨ k = 3 ∨ k = 5) (hr : r < k) :
    x.env (clk d k r) = decide (x.n/d%k = r) := by
  let t := (if k = 2 then 0 else if k = 3 then 2 else 5) + r
  have he : clk d k r = 6001+16*d+t := by unfold clk t; omega
  have ht : t < 16 := by
    unfold t
    split
    · omega
    split <;> omega
  rw [env, he, ite_eq_right (by omega), ite_eq_left (by omega),
    show (6001+16*d+t-6001)/16 = d by omega, show (6001+16*d+t-6001)%16 = t by omega]
  rcases hk with rfl|rfl|rfl
  · rw [show t = r by simp [t], time, ite_eq_left hr]
  · change x.time d (2+r) = _
    rw [time, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · change x.time d (5+r) = _
    rw [time, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem val_sel (hd : d ≤ 9) (hg : g < 20) :
    x.env (sel d g) = decide (Age x.u x.n x.b d g) := by
  rw [env, ite_eq_right (by unfold sel; omega), ite_eq_right (by unfold sel; omega),
    ite_eq_left (by unfold sel; omega), show (sel d g - 8001)/32 = d by unfold sel; omega,
    show (sel d g - 8001)%32 = g by unfold sel; omega]

theorem val_flip : x.env flip = x.b := rfl

theorem height (hd : 1 ≤ d) (hu : d ≤ 27) : 100 ≤ x.n/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have := x.big
  omega

private theorem val_child (hd : 1 ≤ d) (hu : d ≤ 27) (hi : i ≤ 54)
    (hk : k = 2 ∨ k = 3) (he : x.n/d%k = e) :
    x.env (child d i k e) = decide (value x.u (5-x.u) (x.heap d i/k) = 0) := by
  have hh := x.height hd hu
  rw [child, x.val_p (by rcases hk with rfl|rfl <;> omega)
    (by rcases hk with rfl|rfl <;> omega)]
  have eq : x.heap (d*k) (30-30/k+(i+e)/k) = x.heap d i/k := by
    unfold heap
    rw [← Nat.div_div_eq_div_mul]
    rcases hk with rfl|rfl <;> omega
  rw [eq]

private theorem child_block (hd : 1 ≤ d) (hu : d ≤ 27) (hi : i ≤ 54)
    (hk : k = 2 ∨ k = 3) :
    x.env (p d i) = false ∨ x.env (clk d k ((k-i%k)%k)) = false ∨
      x.env (child d i k ((k-i%k)%k)) = false := by
  have hh := x.height hd hu
  let t := (k-i%k)%k
  rw [x.val_p (by omega) (by omega), x.val_clk (by omega) (by omega) (Nat.mod_lt _ (by omega))]
  by_cases he : x.n/d%k = t
  · rw [x.val_child hd hu hi hk he]
    by_cases hz : value x.u (5-x.u) (x.heap d i) = 0
    · right; right
      apply decide_eq_false
      intro z
      apply Tracks.quotient_ne hk (by unfold heap; rcases hk with rfl|rfl <;> omega) _ z
      rwa [Nat.mul_div_cancel' (by unfold heap; unfold t at he; rcases hk with rfl|rfl <;> omega :
        k ∣ x.heap d i)]
    exact Or.inl (decide_eq_false hz)
  exact Or.inr (Or.inl (decide_eq_false he))

private theorem child_offer (hd : 1 ≤ d) (hu : d ≤ 27) (hi : i ≤ 54)
    (hk : k = 2 ∨ k = 3) (he : x.n/d%k = e)
    (hz : k ∣ x.heap d i ∧ value x.u (5-x.u) (x.heap d i/k) = 0) :
    Holds x.env (offer d i k e) := by
  have hh := x.height hd hu
  have hdiv := hz.1
  have hg : k ∣ i+e := by unfold heap at hdiv; rcases hk with rfl|rfl <;> omega
  rw [offer, ite_eq_left hg, holds_pos, x.val_child hd hu hi hk he, decide_eq_true_eq]
  exact hz.2

private theorem cover (hd : 1 ≤ d) (hu : d ≤ 27) (hl : 6 ≤ i) (hi : i ≤ 54)
    (t : Nat) :
    x.env (clk d 2 (t%2)) = false ∨ x.env (clk d 3 (t%3)) = false ∨
    x.env (p d i) = true ∨ x.env (p d (i-x.u)) = true ∨
    x.env (p d (i-(5-x.u))) = true ∨
    Holds x.env (offer d i 2 (t%2)) ∨ Holds x.env (offer d i 3 (t%3)) := by
  have hh := x.height hd hu
  have hg := x.game
  rw [x.val_clk (by omega) (by decide) (by omega), x.val_clk (by omega) (by decide) (by omega),
    x.val_p (by omega) (by omega), x.val_p (by omega) (by omega), x.val_p (by omega) (by omega),
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  by_cases e₂ : x.n/d%2 = t%2
  · right
    by_cases e₃ : x.n/d%3 = t%3
    · right
      by_cases hz : value x.u (5-x.u) (x.heap d i) = 0
      · exact Or.inl hz
      right
      rw [show x.heap d (i-x.u) = x.heap d i - x.u by unfold heap; omega,
        show x.heap d (i-(5-x.u)) = x.heap d i - (5-x.u) by unfold heap; omega]
      by_cases h₁ : value x.u (5-x.u) (x.heap d i-x.u) = 0
      · exact Or.inl h₁
      right
      by_cases h₂ : value x.u (5-x.u) (x.heap d i-(5-x.u)) = 0
      · exact Or.inl h₂
      right
      have ht := Tracks.gate_of_ne (by omega) (by omega) (by unfold heap; omega) hz h₂ h₁
      rcases Tracks.gate_cases ht with h | h
      · exact Or.inl (x.child_offer hd hu hi (Or.inl rfl) e₂ h)
      · exact Or.inr (x.child_offer hd hu hi (Or.inr rfl) e₃ h)
    exact Or.inl (decide_eq_false e₃)
  exact Or.inl (decide_eq_false e₂)

theorem row_ok (d i j : Nat) : Holds x.env (row x.u d i j) := by
  unfold row
  split
  · rename_i h
    have hh := x.height h.1 h.2.1
    have hg := x.game
    split
    · rw [holds_union, holds_neg, holds_neg, x.val_p (by omega) (by omega),
        x.val_p (by omega) (by omega), show x.heap d (i-x.u) = x.heap d i-x.u by unfold heap; omega]
      by_cases hz : value x.u (5-x.u) (x.heap d i) = 0
      · exact Or.inr (decide_eq_false (Tracks.sub_u_ne (by omega) (by unfold heap; omega) hz))
      exact Or.inl (decide_eq_false hz)
    split
    · rw [holds_union, holds_neg, holds_neg, x.val_p (by omega) (by omega),
        x.val_p (by omega) (by omega),
        show x.heap d (i-(5-x.u)) = x.heap d i-(5-x.u) by unfold heap; omega]
      by_cases hz : value x.u (5-x.u) (x.heap d i) = 0
      · exact Or.inr (decide_eq_false (Tracks.sub_v_ne (by omega) (by unfold heap; omega) hz))
      exact Or.inl (decide_eq_false hz)
    split
    · rename_i hk
      simp only [holds_union, holds_neg, or_assoc]
      exact x.child_block h.1 h.2.1 h.2.2.2 hk
    simp only [holds_union, holds_pos, holds_neg, or_assoc]
    exact x.cover h.1 h.2.1 h.2.2.1 h.2.2.2 _
  exact holds_top

end Witness
end IMark.Long.Rank.Phase.Extreme
