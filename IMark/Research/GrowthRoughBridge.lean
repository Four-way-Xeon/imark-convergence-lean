import IMark.Research.GrowthRoughModel

/-!
# The true values satisfy the input clauses

Every edge represents one legal option. The two quotient edges are
conditional on the appropriate residue selector. Coverage for a high
value needs no exact identification of that value.
-/

namespace IMark.Long.GrowthRough

open Rank.Transfer.Check Density

namespace Model

variable {u v d i j a b e z y : Nat}
variable (M : Model u v)

private theorem edge_ok (h : Active d i) (hz : z < 3) :
    Holds M.env (edge u d i z e) := by
  have hi : i ≤ 103 := h.2.2
  have hd : d < 36 := by unfold Active Axis at h; omega
  have bad := M.exclude h
  unfold OptionAt at bad
  unfold edge
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 108 by omega) hz,
      M.at_atom (show i-u < 108 by omega) hz,decide_eq_false_iff_not]
    grind
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 108 by omega) hz,
      M.at_atom (show i-(5-u) < 108 by omega) hz,decide_eq_false_iff_not]
    grind
  split
  · rw [holds_union,holds_union,holds_neg,holds_neg,holds_neg,M.at_two hd (by omega),
      M.at_atom (by omega) hz,M.at_atom (by omega) hz,
      decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases s : base M.x d%2 = e-2
    · rw [s] at bad
      grind
    exact .inl (.inl s)
  split
  · rw [show e-2 = 2+(e-4) by omega,holds_union,holds_union,holds_neg,holds_neg,holds_neg,
      M.at_three hd (by omega),M.at_atom (by omega) hz,M.at_atom (by omega) hz,
      decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases s : base M.x d%3 = e-4
    · rw [s] at bad
      grind
    exact .inl (.inl s)
  exact holds_top

private theorem need_ok (h : Active d i) (ha : a < 2) (hb : b < 3) {pre : Clause}
    (hy : y < 3) (small : ¬ Holds M.env pre → y < value u v (heap M.x d i)) :
    Holds M.env (need u d i a b pre y) := by
  have hi := h.2.2
  have hd : d < 36 := by unfold Active Axis at h; omega
  unfold need
  rw [holds_union,holds_union,holds_union,holds_union]
  by_cases ht : Holds M.env pre
  · exact .inl (.inl (.inl (.inl ht)))
  rcases M.cover h (small ht) with v₀|u₀|⟨div,half⟩|⟨div,third⟩
  · left; left; right
    rw [holds_pos,M.at_atom (by omega) hy,decide_eq_true_eq]
    exact v₀
  · left; left; left; right
    rw [holds_pos,M.at_atom (by omega) hy,decide_eq_true_eq]
    exact u₀
  · left; right
    rw [ite_eq_left div,holds_union,holds_neg,holds_pos,M.at_two hd ha,
      M.at_atom (by omega) hy,decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases sel : base M.x d%2 = a
    · exact .inr (by rwa [sel] at half)
    exact .inl sel
  · right
    rw [ite_eq_left div,holds_union,holds_neg,holds_pos,M.at_three hd hb,
      M.at_atom (by omega) hy,decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases sel : base M.x d%3 = b
    · exact .inr (by rwa [sel] at third)
    exact .inl sel

private theorem low_ok (hi : i < 108) :
    Holds M.env (low d i) ↔ value u v (heap M.x d i) < 3 := by
  rw [low,holds_union,holds_union,holds_pos,holds_pos,holds_pos,
    M.at_atom hi (by decide),M.at_atom hi (by decide),M.at_atom hi (by decide),
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  omega

private theorem options_ok (h : Active d i) (ha : a < 2) (hb : b < 3) (k : Nat) :
    Holds M.env (options u d i k a b) := by
  have hi : i < 108 := Nat.lt_of_le_of_lt h.2.2 (by decide)
  unfold options
  split
  · apply M.need_ok h ha hb (by decide)
    rw [holds_neg,M.at_atom hi (by decide),decide_eq_false_iff_not]
    omega
  split
  · apply M.need_ok h ha hb (by decide)
    rw [holds_neg,M.at_atom hi (by decide),decide_eq_false_iff_not]
    omega
  split
  · apply M.need_ok h ha hb (by decide)
    rw [holds_neg,M.at_atom hi (by decide),decide_eq_false_iff_not]
    omega
  split
  · apply M.need_ok h ha hb (by omega)
    rw [M.low_ok hi]
    omega
  exact holds_top

private theorem clauses_ok (d i j : Nat) : Holds M.env (clauses u d i j) := by
  unfold clauses
  split
  · rename_i h
    exact M.axis_ok h.2 _
  split
  · rename_i h
    rw [holds_union,holds_neg,holds_neg,M.at_atom h.1 h.2,M.at_atom h.1 (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    omega
  split
  · rename_i h
    have hi : i < 108 := Nat.lt_of_le_of_lt h.2.2 (by decide)
    split
    · rename_i sel
      exact (M.low_ok hi).mpr (Nat.lt_of_not_ge fun big => sel.2 (M.ordinary h big).1)
    split
    · rw [holds_union,M.low_ok hi,holds_pos,M.at_atom (by omega) (by decide),decide_eq_true_eq]
      exact (Nat.lt_or_ge (value u v (heap M.x d i)) 3).imp_right fun big =>
        (M.ordinary h big).2.1
    split
    · rw [holds_union,M.low_ok hi,holds_pos,M.at_atom (by omega) (by decide),decide_eq_true_eq]
      exact (Nat.lt_or_ge (value u v (heap M.x d i)) 3).imp_right fun big =>
        (M.ordinary h big).2.2
    split
    · exact M.edge_ok h (by omega)
    split
    · exact M.edge_ok h (by omega)
    split
    · exact M.options_ok h (by omega) (by omega) _
    exact holds_top
  exact holds_top

private theorem sparse (hi : i < 5) (hj : j < i) :
    value u v ((36*M.x+M.q-18)+i) ≠ 0 ∨ value u v ((36*M.x+M.q-18)+j) ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  have a := mark_iff.mpr (show value u v ((36*M.x+M.q-18)+i) = 0 by grind)
  have b := mark_iff.mpr (show value u v ((36*M.x+M.q-18)+j) = 0 by grind)
  have short := M.short
  unfold window count at short
  let n := (36*M.x+M.q-18)
  change total (mark u v) n 5 < 2 at short
  rw [show 5 = j+(((i-j-1)+((5-i-1)+1))+1) by omega,
    total_add,total,total_add _ (n+j+1),show n+j+1+(i-j-1) = n+i by omega,total] at short
  change mark u v (n+i) = 1 at a
  change mark u v (n+j) = 1 at b
  omega


private theorem choose_ok (n : Nat) (h : M.q < n) : Holds M.env (choose n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [choose,holds_union]
    by_cases eq : M.q = n
    · right
      rw [holds_pos,M.at_pick (by have := M.bit; omega),decide_eq_true_eq]
      exact eq
    exact .inl (ih (by omega))

private theorem shortage_ok (q i j : Nat) : Holds M.env (shortage q i j) := by
  unfold shortage
  split
  · rename_i ok
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_neg,M.at_pick ok.1,
      M.at_atom (by omega) (by decide),M.at_atom (by omega) (by decide),
      decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases eq : M.q = q
    · have s := M.sparse ok.2.2 ok.2.1
      have := M.large
      unfold heap
      rw [← eq,centre,show 6*(6*M.x)+(36+M.q+i)-54 = (36*M.x+M.q-18)+i by omega,
        show 6*(6*M.x)+(36+M.q+j)-54 = (36*M.x+M.q-18)+j by omega]
      exact s.elim (fun a => .inl (.inr a)) .inr
    exact .inl (.inl eq)
  split
  · exact M.choose_ok _ M.bit
  exact holds_top

theorem models (n : Nat) : Holds M.env (input u n) := by
  unfold input
  dsimp only
  split
  · exact M.clauses_ok _ _ _
  split
  · exact M.shortage_ok _ _ _
  exact holds_top

end Model

end IMark.Long.GrowthRough
