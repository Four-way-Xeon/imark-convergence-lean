import IMark.Research.RankExtremeCells
import IMark.Research.RankExtremeBook14
import IMark.Research.RankExtremeBook23

/-!
# No extreme pattern on the six quotient rows

The result concerns the true game alone. A marked pair ending at the
root heap and the last marked pairs at its five smaller quotients cannot
all have the prescribed extreme phases.
-/

namespace IMark.Long.Rank.Phase.Extreme

open Transfer.Check
open scoped Classical

namespace Witness

variable (x : Witness) {d k i j r e g : Nat}

private theorem one {f : Nat → Nat} (hi : i < k) (he : x.env (f i) = true) :
    Holds x.env (disj f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [disj, holds_union, holds_pos]
    by_cases h : k = i
    · exact Or.inl (h ▸ he)
    exact Or.inr (ih (by omega))

private theorem clock_ok (k d j : Nat) : Holds x.env (clock k d j) := by
  unfold clock
  split
  · rename_i h
    split
    · apply x.one (i := x.n/d%k) (Nat.mod_lt _ (by omega))
      rw [x.val_clk (by omega) h.2 (Nat.mod_lt _ (by omega))]
      simp
    dsimp only
    split
    · rw [holds_union, holds_neg, holds_neg,
        x.val_clk (by omega) h.2 (by omega), x.val_clk (by omega) h.2 (by omega)]
      simp only [decide_eq_false_iff_not]
      omega
    exact holds_top
  exact holds_top

private theorem link_ok (d i j : Nat) : Holds x.env (link d i j) := by
  unfold link
  dsimp only
  split
  · rename_i h
    obtain ⟨hd,hk,hr,ha,hb⟩ := h
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      x.val_clk (by omega) (Or.imp_right Or.inl hk) ha,
      x.val_clk (by rcases hk with h|h <;> rw [h] <;> omega) hr hb,
      x.val_clk (by omega) hr (Nat.mod_lt _ (by omega)), ← Nat.div_div_eq_div_mul]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    rcases hk with h|h <;> rcases hr with h'|h'|h' <;> rw [h,h'] <;> omega
  exact holds_top

private theorem selected (hd : relevant d) (hg : g < choices d) (j : Nat) :
    Age x.u x.n x.b d g →
    Holds x.env (choose x.u d g j) := by
  intro h
  have bound : g < 20 := by unfold choices at hg; split at hg <;> omega
  have up : d ≤ 9 := by unfold relevant at hd; omega
  have hh := x.height (by unfold relevant at hd; omega : 1 ≤ d) (by omega)
  unfold choose
  rw [ite_eq_left ⟨hd,hg⟩]
  split
  · rw [holds_union, holds_pos, x.val_p (by omega) (by omega), decide_eq_true_eq,
      show x.heap d (30-g) = x.n/d-g by unfold heap; omega]
    exact Or.inr h.hit.1
  split
  · rw [holds_union, holds_pos, x.val_p (by omega) (by omega), decide_eq_true_eq,
      show x.heap d (30-g-(3-x.u)) = x.n/d-g-(3-x.u) by unfold heap; omega]
    exact Or.inr h.hit.2
  split
  · rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg,
      x.val_p (by omega) (by omega), x.val_p (by omega) (by omega),
      show x.heap d (30-(j-2)) = x.n/d-(j-2) by unfold heap; omega,
      show x.heap d (30-(j-2)-(3-x.u)) = x.n/d-(j-2)-(3-x.u) by unfold heap; omega]
    have hn := h.recent (j-2) (by omega)
    unfold Mark at hn
    simp only [decide_eq_false_iff_not]
    grind
  split
  · dsimp only
    rw [holds_union, holds_union, holds_pos,
      x.val_clk (by omega) (by decide) (by omega)]
    have eq : x.n/d%5 = (g + residue x.u x.b d)%5 := by
      rw [← h.phase]
      omega
    by_cases e : x.b = decide (j = 31)
    · right
      rw [← e]
      exact decide_eq_true eq
    left
    right
    split
    · rw [holds_neg, x.val_flip]
      grind
    · rw [holds_pos, x.val_flip]
      grind
  exact holds_top

private theorem choose_ok (d g j : Nat) : Holds x.env (choose x.u d g j) := by
  by_cases good : relevant d ∧ g < choices d
  · by_cases ha : Age x.u x.n x.b d g
    · exact x.selected good.1 good.2 j ha
    have up : d ≤ 9 := by unfold relevant at good; omega
    have hg : g < 20 := by unfold choices at good; split at good <;> omega
    have hn : x.env (sel d g) = false := by rw [x.val_sel up hg]; exact decide_eq_false ha
    rw [choose, ite_eq_left good]
    repeat' split
    all_goals simp only [holds_union, holds_neg, hn, true_or, holds_top]
  rw [choose, ite_eq_right good]
  exact holds_top

private theorem part_ok (k i j : Nat) : Holds x.env (part x.u k i j) := by
  unfold part
  split
  · exact x.row_ok _ _ _
  split
  · exact x.clock_ok _ _ _
  split
  · exact x.link_ok _ _ _
  split
  · rename_i h
    obtain ⟨g,hg⟩ := x.ages i h.2
    have up : i ≤ 9 := by unfold relevant at h; omega
    have hl := hg.bound
    apply x.one hl
    rw [x.val_sel up (by unfold choices at hl; split at hl <;> omega)]
    exact decide_eq_true hg
  split
  · exact x.choose_ok _ _ _
  exact holds_top

theorem models (i : Nat) : Holds x.env (input x.u i) := x.part_ok _ _ _

end Witness

/-- A finite obstruction involving no guessed sequence. -/
theorem impossible {u n : Nat} {b : Bool} (hu : u = 1 ∨ u = 2) (hn : 2700 ≤ n)
    (h : ∀ d, relevant d → ∃ g, Age u n b d g) : False := by
  let x : Witness := ⟨u,hu,n,hn,b,h⟩
  rcases hu with rfl | rfl
  · exact Game14.impossible x.models
  · exact Game23.impossible x.models

end IMark.Long.Rank.Phase.Extreme
