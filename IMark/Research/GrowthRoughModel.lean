import IMark.Research.GrowthRoughClauses
import IMark.Research.GrowthSquare

/-!
# Coordinates and residue selectors for the arbitrary-origin test

Row d is centred at six times the floor of
2^(d/6) · 3^(d%6) · x / 216. The reference row 28 is centred at
36x. Thus every sufficiently late heap can be represented in the
36 consecutive columns from offsets -18 through +17.
-/

namespace IMark.Long.GrowthRough

open Rank.Transfer.Check GrowthSquare Density
open Rank (Star)

/-- Some subtraction option is nonzero at a heap of value at least three. -/
def rough (u v n : Nat) : Nat :=
  if 3 ≤ value u v n ∧ (value u v (n-u) ≠ 0 ∨ value u v (n-v) ≠ 0) then 1 else 0

def base (x d : Nat) := place x (d/6) (d%6) / 216

def heap (x d i : Nat) := 6 * base x d + i - 54

def Clean (u v x : Nat) := ∀ d i, Active d i → rough u v (heap x d i) = 0

structure Model (u v : Nat) where
  x : Nat
  large : 2160 ≤ x
  game : Star u v
  clean : Clean u v x
  q : Nat
  bit : q < 36
  short : window u v (36*x+q-18) < 2

variable {u v x d i j a b e z y : Nat}

theorem half_base (x : Nat) (h : Axis d) : base x (d-6) = base x d / 2 := by
  unfold base
  unfold Axis at h
  rw [show d/6 = (d-6)/6+1 by omega,show d%6 = (d-6)%6 by omega,up_two]
  omega

theorem third_base (x : Nat) (h : Axis d) : base x (d-1) = base x d / 3 := by
  unfold base
  unfold Axis at h
  rw [show d%6 = (d-1)%6+1 by omega,show d/6 = (d-1)/6 by omega,up_three]
  omega

theorem aligned (x : Nat) (hi : 3 ≤ d/6) (hj : 3 ≤ d%6) :
    base x d = place x (d/6-3) (d%6-3) := by
  unfold base
  rw [show place x (d/6) (d%6) = 216 * place x (d/6-3) (d%6-3) by
    unfold place
    conv => lhs; rw [show d/6 = d/6-3+3 by omega,show d%6 = d%6-3+3 by omega,
      Nat.pow_add,Nat.pow_add]
    rw [show 216 = 2^3*3^3 by decide]
    ac_rfl]
  exact Nat.mul_div_cancel_left _ (by decide)

theorem centre (x : Nat) : base x 28 = 6*x := by
  rw [aligned x (by decide) (by decide)]
  rfl

namespace Model

variable (M : Model u v)

def env (r : Nat) : Bool :=
  if r ≤ 180 then
    let d := (r-1)/5
    let a := (r-1)%5
    if a < 2 then decide (base M.x d%2 = a) else decide (2+base M.x d%3 = a)
  else if r ≤ 216 then decide (M.q = r-181)
  else decide (value u v (heap M.x ((r-217)/324) (((r-217)/3)%108)) = (r-217)%3)

theorem at_two (hd : d < 36) (ha : a < 2) :
    M.env (flag d a) = decide (base M.x d%2 = a) := by
  unfold env flag
  rw [ite_eq_left (by omega)]
  dsimp only
  rw [show (1+5*d+a-1)/5 = d by omega,show (1+5*d+a-1)%5 = a by omega,ite_eq_left ha]

theorem at_three (hd : d < 36) (hb : b < 3) :
    M.env (flag d (2+b)) = decide (base M.x d%3 = b) := by
  unfold env flag
  rw [ite_eq_left (by omega)]
  dsimp only
  rw [show (1+5*d+(2+b)-1)/5 = d by omega,show (1+5*d+(2+b)-1)%5 = 2+b by omega,
    ite_eq_right (by omega)]
  simp

theorem at_pick (ha : a < 36) : M.env (pick a) = decide (M.q = a) := by
  unfold env pick
  rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem at_atom (hi : i < 108) (hz : z < 3) :
    M.env (atom d i z) = decide (value u v (heap M.x d i) = z) := by
  unfold env atom
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [show (217+3*(108*d+i)+z-217)/324 = d by omega,
      show ((217+3*(108*d+i)+z-217)/3)%108 = i by omega,
      show (217+3*(108*d+i)+z-217)%3 = z by omega]

theorem base_le (d : Nat) : 10 ≤ base M.x d := by
  have le : M.x ≤ place M.x (d/6) (d%6) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have := M.large
  unfold base
  omega

theorem big (d i : Nat) : 6 ≤ heap M.x d i := by
  have := M.base_le d
  unfold heap
  omega

theorem half (h : Active d i) : (2 ∣ heap M.x d i ↔ 2 ∣ i) ∧
    heap M.x d i / 2 = heap M.x (d-6) (27+i/2+3*(base M.x d%2)) := by
  have := half_base M.x h.1
  have := M.base_le (d-6)
  unfold heap
  omega

theorem third (h : Active d i) : (3 ∣ heap M.x d i ↔ 3 ∣ i) ∧
    heap M.x d i / 3 = heap M.x (d-1) (36+i/3+2*(base M.x d%3)) := by
  have := third_base M.x h.1
  have := M.base_le (d-1)
  unfold heap
  omega

theorem minus (h : Active d i) {s : Nat} (hs : s ≤ 4) :
    heap M.x d i - s = heap M.x d (i-s) := by
  have := M.base_le d
  unfold Active at h
  unfold heap
  omega

private theorem link_ok (h : Axis d) (ha : a < 2) (hb : b < 3) (side : Bool) :
    Holds M.env (link d a b side) := by
  have hd : d < 36 := by unfold Axis at h; omega
  unfold link
  rw [holds_union,holds_union,holds_neg,holds_neg,M.at_two hd ha,M.at_three hd hb,
    decide_eq_false_iff_not,decide_eq_false_iff_not]
  split
  · rw [holds_pos,M.at_three (by omega) (by omega),decide_eq_true_eq,half_base _ h]
    omega
  · rw [holds_pos,M.at_two (by omega) (by omega),decide_eq_true_eq,third_base _ h]
    omega

theorem axis_ok (h : Axis d) (j : Nat) : Holds M.env (axisClauses d j) := by
  have hd : d < 36 := by unfold Axis at h; omega
  unfold axisClauses
  split
  · rw [holds_union,holds_pos,holds_pos,M.at_two hd (by decide),M.at_two hd (by decide),
      decide_eq_true_eq,decide_eq_true_eq]
    omega
  split
  · rw [holds_union,holds_union,holds_pos,holds_pos,holds_pos,M.at_three (b := 0) hd (by decide),
      M.at_three (b := 1) hd (by decide),M.at_three (b := 2) hd (by decide),
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    omega
  split
  · rw [holds_union,holds_neg,holds_neg,M.at_two hd (by decide),M.at_two hd (by decide),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    omega
  split
  · rw [holds_union,holds_neg,holds_neg,M.at_three hd (by omega),M.at_three hd (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    omega
  split
  · exact M.link_ok h (by omega) (by omega) _
  split
  · exact M.link_ok h (by omega) (by omega) _
  split
  · rw [holds_pos,M.at_two hd (by decide),decide_eq_true_eq,aligned _ (by omega) (by omega)]
    rw [show d/6-3 = (d/6-4)+1 by omega,up_two]
    omega
  split
  · rw [holds_pos,M.at_three (b := 0) hd (by decide),decide_eq_true_eq,
      aligned _ (by omega) (by omega)]
    rw [show d%6-3 = (d%6-4)+1 by omega,up_three]
    omega
  exact holds_top

private theorem div_eq (h : Active d i) :
    divValues u v (heap M.x d i) =
      (if 2 ∣ i then [value u v (heap M.x (d-6) (27+i/2+3*(base M.x d%2)))] else []) ++
      (if 3 ∣ i then [value u v (heap M.x (d-1) (36+i/3+2*(base M.x d%3)))] else []) := by
  have hp : 0 < heap M.x d i := Nat.lt_of_lt_of_le (by decide) (M.big _ _)
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [divValues,divisions,hp,(M.half h).1,(M.half h).2,(M.third h).1,(M.third h).2,h₂,h₃]

private theorem play (h : Active d i) :
    value u v (heap M.x d i) =
      mex (value u v (heap M.x d (i-(5-u))) :: value u v (heap M.x d (i-u)) ::
        ((if 2 ∣ i then [value u v (heap M.x (d-6) (27+i/2+3*(base M.x d%2)))] else []) ++
         (if 3 ∣ i then [value u v (heap M.x (d-1) (36+i/3+2*(base M.x d%3)))] else []))) := by
  have g := M.game
  have m := M.big d i
  have eq : v = 5-u := by unfold Star at g; omega
  rw [real_follows g.pos.1 g.pos.2 0 _ (by unfold Star at g; omega),
    M.minus h (show v ≤ 4 by unfold Star at g; omega),
    M.minus h (show u ≤ 4 by unfold Star at g; omega),M.div_eq h]
  rw [show i-v = i-(5-u) by omega]

/-- The option test is independent of the value currently being
observed. The two consequences below use exclusion and coverage. -/
def OptionAt (d i y : Nat) : Prop :=
  value u v (heap M.x d (i-(5-u))) = y ∨ value u v (heap M.x d (i-u)) = y ∨
    (2 ∣ i ∧ value u v (heap M.x (d-6) (27+i/2+3*(base M.x d%2))) = y) ∨
    (3 ∣ i ∧ value u v (heap M.x (d-1) (36+i/3+2*(base M.x d%3))) = y)

theorem exclude (h : Active d i) :
    ¬ M.OptionAt d i (value u v (heap M.x d i)) := by
  unfold OptionAt
  rw [M.play h]
  intro p
  have bad := mex_not_mem (value u v (heap M.x d (i-(5-u))) :: value u v (heap M.x d (i-u)) ::
        ((if 2 ∣ i then [value u v (heap M.x (d-6) (27+i/2+3*(base M.x d%2)))] else []) ++
         (if 3 ∣ i then [value u v (heap M.x (d-1) (36+i/3+2*(base M.x d%3)))] else [])))
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [h₂,h₃] at p bad <;> grind

theorem cover (h : Active d i) (lt : y < value u v (heap M.x d i)) : M.OptionAt d i y := by
  rw [M.play h] at lt
  have p := mem_of_lt_mex lt
  unfold OptionAt
  by_cases h₂ : 2 ∣ i <;> by_cases h₃ : 3 ∣ i <;>
    simp [h₂,h₃] at p ⊢ <;> grind


theorem ordinary (h : Active d i) (hi : 3 ≤ value u v (heap M.x d i)) :
    6 ∣ i ∧ value u v (heap M.x d (i-u)) = 0 ∧ value u v (heap M.x d (i-(5-u))) = 0 := by
  have p := M.clean d i h
  have g := M.game
  have eq : v = 5-u := by unfold Star at g; omega
  unfold rough at p
  rw [M.minus h (show u ≤ 4 by unfold Star at g; omega),
    M.minus h (show v ≤ 4 by unfold Star at g; omega),show i-v = i-(5-u) by omega] at p
  have hu : value u v (heap M.x d (i-u)) = 0 := by split at p <;> omega
  have hv : value u v (heap M.x d (i-(5-u))) = 0 := by split at p <;> omega
  have p₁ := M.cover h (show 1 < value u v (heap M.x d i) by omega)
  have p₂ := M.cover h (show 2 < value u v (heap M.x d i) by omega)
  unfold OptionAt at p₁ p₂
  exact ⟨by omega,hu,hv⟩

end Model

end IMark.Long.GrowthRough
