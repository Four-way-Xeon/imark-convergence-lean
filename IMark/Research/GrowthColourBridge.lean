import IMark.Research.GrowthColourClauses
import IMark.Research.GrowthSquare

/-!
# Interpreting the three-value clauses in true play

The reference point is at least 72. The row centres with both
exponents positive are multiples of six. The exact half of column i
thus lands at column 18+i/2 and its exact third at 24+i/3.
-/

namespace IMark.Long.GrowthColour

open Rank.Transfer.Check GrowthSquare Density
open Rank (Star)

def site (x d : Nat) := place x (d/6) (d%6)

def heap (x d i : Nat) := site x d+i-36

def Small (u v x : Nat) := ∀ d i, Active d i → value u v (heap x d i) ≤ 2

structure Model (u v : Nat) where
  x : Nat
  large : 72 ≤ x
  game : Star u v
  small : Small u v x
  q : Nat
  bit : q < 2
  short : window u v (site x 21+5*q) < 2

variable {u v x d i j e z y : Nat}

theorem site_le (x d : Nat) : x ≤ site x d :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem halves (x : Nat) (h : Active d i) : 2*site x (d-6) = site x d := by
  unfold site Active at *
  rw [show d/6 = (d-6)/6+1 by omega,show d%6 = (d-6)%6 by omega,up_two]

theorem thirds (x : Nat) (h : Active d i) : 3*site x (d-1) = site x d := by
  unfold site Active at *
  rw [show d%6 = (d-1)%6+1 by omega,show d/6 = (d-1)/6 by omega,up_three]

namespace Model

variable (M : Model u v)

def env (r : Nat) : Bool :=
  if r = 1 then decide (M.q = 1)
  else decide (value u v (heap M.x ((r-2)/216) (((r-2)/3)%72)) = (r-2)%3)

theorem at_atom (hi : i < 72) (hz : z < 3) :
    M.env (atom d i z) = decide (value u v (heap M.x d i) = z) := by
  unfold env atom
  rw [ite_eq_right (by omega)]
  rw [show (2+3*(72*d+i)+z-2)/216 = d by omega,
      show ((2+3*(72*d+i)+z-2)/3)%72 = i by omega,
      show (2+3*(72*d+i)+z-2)%3 = z by omega]

theorem big (d i : Nat) : 36 ≤ heap M.x d i := by
  have := M.large
  have := site_le M.x d
  unfold heap
  omega

theorem half (h : Active d i) : (2 ∣ heap M.x d i ↔ 2 ∣ i) ∧
    heap M.x d i / 2 = heap M.x (d-6) (18+i/2) := by
  have := halves M.x h
  have := M.large
  have := site_le M.x (d-6)
  unfold heap
  omega

theorem third (h : Active d i) : (3 ∣ heap M.x d i ↔ 3 ∣ i) ∧
    heap M.x d i / 3 = heap M.x (d-1) (24+i/3) := by
  have := thirds M.x h
  have := M.large
  have := site_le M.x (d-1)
  unfold heap
  omega

theorem minus (h : Active d i) {s : Nat} (hs : s ≤ 4) :
    heap M.x d i - s = heap M.x d (i-s) := by
  have := M.large
  have := site_le M.x d
  unfold Active at h
  unfold heap
  omega

private theorem div_eq (h : Active d i) :
    divValues u v (heap M.x d i) =
      (if 2 ∣ i then [value u v (heap M.x (d-6) (18+i/2))] else []) ++
      (if 3 ∣ i then [value u v (heap M.x (d-1) (24+i/3))] else []) := by
  have hp : 0 < heap M.x d i := Nat.lt_of_lt_of_le (by decide) (M.big _ _)
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [divValues,divisions,hp,(M.half h).1,(M.half h).2,(M.third h).1,(M.third h).2,h₂,h₃]

private theorem play (h : Active d i) :
    value u v (heap M.x d i) =
      mex (value u v (heap M.x d (i-(5-u))) :: value u v (heap M.x d (i-u)) ::
        ((if 2 ∣ i then [value u v (heap M.x (d-6) (18+i/2))] else []) ++
         (if 3 ∣ i then [value u v (heap M.x (d-1) (24+i/3))] else []))) := by
  have g := M.game
  have m := M.big d i
  have eq : v = 5-u := by unfold Star at g; omega
  rw [real_follows g.pos.1 g.pos.2 0 _ (by unfold Star at g; omega),
    M.minus h (show v ≤ 4 by unfold Star at g; omega),
    M.minus h (show u ≤ 4 by unfold Star at g; omega),M.div_eq h]
  rw [show i-v = i-(5-u) by omega]

/-- The option test is independent of the value currently being
observed. The two consequences below use exclusion and coverage. -/
private def OptionAt (d i y : Nat) : Prop :=
  value u v (heap M.x d (i-(5-u))) = y ∨ value u v (heap M.x d (i-u)) = y ∨
    (2 ∣ i ∧ value u v (heap M.x (d-6) (18+i/2)) = y) ∨
    (3 ∣ i ∧ value u v (heap M.x (d-1) (24+i/3)) = y)

private theorem exclude (h : Active d i) :
    ¬ M.OptionAt d i (value u v (heap M.x d i)) := by
  unfold OptionAt
  rw [M.play h]
  intro p
  have bad := mex_not_mem (value u v (heap M.x d (i-(5-u))) :: value u v (heap M.x d (i-u)) ::
        ((if 2 ∣ i then [value u v (heap M.x (d-6) (18+i/2))] else []) ++
         (if 3 ∣ i then [value u v (heap M.x (d-1) (24+i/3))] else [])))
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [h₂,h₃] at p bad <;> grind

private theorem cover (h : Active d i) (lt : y < value u v (heap M.x d i)) : M.OptionAt d i y := by
  rw [M.play h] at lt
  have p := mem_of_lt_mex lt
  unfold OptionAt
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [h₂,h₃] at p ⊢ <;> grind

private theorem edge_ok (h : Active d i) (hz : z < 3) :
    Holds M.env (edge u d i z e) := by
  have hi : i ≤ 64 := h.2.2.2.2
  have bad := M.exclude h
  unfold OptionAt at bad
  unfold edge
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 72 by omega) hz,
      M.at_atom (show i-u < 72 by omega) hz,decide_eq_false_iff_not]
    grind
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 72 by omega) hz,
      M.at_atom (show i-(5-u) < 72 by omega) hz,decide_eq_false_iff_not]
    grind
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 72 by omega) hz,
      M.at_atom (show 18+i/2 < 72 by omega) hz,decide_eq_false_iff_not]
    grind
  split
  · simp only [holds_union,holds_neg,M.at_atom (show i < 72 by omega) hz,
      M.at_atom (show 24+i/3 < 72 by omega) hz,decide_eq_false_iff_not]
    grind
  exact holds_top

private theorem need_ok (h : Active d i) (hz : z < 3) (hy : y < z) :
    Holds M.env (need u d i z y) := by
  have hi : i ≤ 64 := h.2.2.2.2
  have hy' : y < 3 := by omega
  unfold need
  by_cases ht : value u v (heap M.x d i) = z
  · have options := M.cover h (show y < value u v (heap M.x d i) by omega)
    unfold OptionAt at options
    by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
      simp [h₂,h₃,M.at_atom (show i < 72 by omega) hz,
        M.at_atom (show i-u < 72 by omega) hy',M.at_atom (show i-(5-u) < 72 by omega) hy',
        M.at_atom (show 18+i/2 < 72 by omega) hy',M.at_atom (show 24+i/3 < 72 by omega) hy'] <;>
      grind
  rw [holds_union,holds_union,holds_union,holds_union]
  exact .inl (.inl (.inl (.inl (holds_neg.mpr (by rw [M.at_atom (by omega) hz]; simp [ht])))))

private theorem clauses_ok (d i j : Nat) : Holds M.env (clauses u d i j) := by
  unfold clauses
  split
  · rename_i h
    rw [holds_union,holds_neg,holds_neg,M.at_atom h.1 h.2,M.at_atom h.1 (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    omega
  split
  · rename_i h
    have hi : i < 72 := Nat.lt_of_le_of_lt h.2.2.2.2 (by decide)
    split
    · have bound := M.small d i h
      rw [holds_union,holds_union,holds_pos,holds_pos,holds_pos,
        M.at_atom hi (by decide),M.at_atom hi (by decide),M.at_atom hi (by decide),
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
      omega
    split
    · exact M.edge_ok h (by omega)
    split
    · exact M.need_ok h (by decide) (by decide)
    split
    · exact M.need_ok h (by decide) (by decide)
    split
    · exact M.need_ok h (by decide) (by decide)
    exact holds_top
  exact holds_top

private theorem sparse (hi : i < 5) (hj : j < i) :
    value u v (site M.x 21+5*M.q+i) ≠ 0 ∨ value u v (site M.x 21+5*M.q+j) ≠ 0 := by
  apply Classical.byContradiction
  intro bad
  have a := mark_iff.mpr (show value u v (site M.x 21+5*M.q+i) = 0 by grind)
  have b := mark_iff.mpr (show value u v (site M.x 21+5*M.q+j) = 0 by grind)
  have short := M.short
  unfold window count at short
  let n := site M.x 21+5*M.q
  change total (mark u v) n 5 < 2 at short
  rw [show 5 = j+(((i-j-1)+((5-i-1)+1))+1) by omega,
    total_add,total,total_add _ (n+j+1),show n+j+1+(i-j-1) = n+i by omega,total] at short
  change mark u v (n+i) = 1 at a
  change mark u v (n+j) = 1 at b
  omega

private theorem shortage_ok (e i j : Nat) (he : e < 2) :
    Holds M.env (shortage e i j) := by
  unfold shortage
  split
  · rename_i ok
    rw [holds_union,holds_union,holds_neg,holds_neg,M.at_atom (by omega) (by decide),
      M.at_atom (by omega) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases eq : e = M.q
    · have s := M.sparse ok.2 ok.1
      unfold heap
      rw [eq,show site M.x 21+(36+5*M.q+i)-36 = site M.x 21+5*M.q+i by omega,
        show site M.x 21+(36+5*M.q+j)-36 = site M.x 21+5*M.q+j by omega]
      exact s.elim (fun a => .inl (.inr a)) .inr
    · left; left
      have qb := M.bit
      by_cases zero : e = 0
      · simp [zero,env,show M.q = 1 by omega]
      · simp [zero,env,show M.q ≠ 1 by omega]
  exact holds_top

theorem models (n : Nat) : Holds M.env (input u n) := by
  unfold input
  dsimp only
  split
  · exact M.clauses_ok _ _ _
  split
  · exact M.shortage_ok _ _ _ (by omega)
  exact holds_top

end Model

end IMark.Long.GrowthColour
