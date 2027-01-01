import IMark.Research.Neighbours23Rigidity

/-!
# Two possible limits on one left-free orbit

Fix the base x and inspect the positions 144·2^i·3^j·x+t.
When all smooth multiples of x avoid a left hit, either every
positive prefix follows the opening, or beyond one fixed corner
the zero pattern follows the ordinary pair of residues 2 and 3.
The width of agreement is explicit in both directions.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place up_two up_three)
open GrowthLadder23 (Quiet)

variable {x t i j : Nat}

abbrev Pair (t : Nat) : Prop := t%5 = 2 ∨ t%5 = 3

private theorem pair_rule (ht : 4 ≤ t) :
    Pair t ↔ ¬ Pair (t-3) ∧ ¬ Pair (t-2) ∧
      (2 ∣ t → ¬ Pair (t/2)) ∧ (3 ∣ t → ¬ Pair (t/3)) := by
  unfold Pair
  rcases (by omega : t%5 = 0 ∨ t%5 = 1 ∨ t%5 = 2 ∨ t%5 = 3 ∨ t%5 = 4) with h|h|h|h|h <;> omega

private theorem initial {y : Nat} (big : 6 ≤ y) (hd : 6 ∣ y)
    (center : Quiet y) (half : Quiet (y/2)) (third : Quiet (y/3)) :
    Z (y+2) ∧ Z (y+3) := by
  have off : ¬ Z y := fun z => Tracks.sub_u_ne (by decide) (by omega) z
    (GrowthLadder23.Quiet.left big hd center).2
  constructor
  · rw [zero_rule (by omega),show y+2-3 = y-1 by omega,
      show y+2-2 = y by omega,show (y+2)/2 = y/2+1 by omega]
    exact ⟨center.1,off,fun _ => half.2,fun _ => by omega⟩
  rw [zero_rule (by omega),show y+3-3 = y by omega,
    show y+3-2 = y+1 by omega,show (y+3)/3 = y/3+1 by omega]
  exact ⟨off,center.2,fun _ => by omega,fun _ => third.2⟩

/-- The same original x works at every depth. -/
theorem Bare.ordinary (h : Bare x) (hx : 0 < x) (miss : ¬ Z (144*x+1))
    (hi : t < 2^i) (hj : t < 3^j) :
    Z (144*place x i j+t) ↔ Pair t := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    have hp := GrowthSquare.pos hx i j
    have q := h.quadrant hx miss i j
    by_cases small : t ≤ 1
    · rcases (by omega : t = 0 ∨ t = 1) with rfl|rfl
      · have pair := GrowthLadder23.Quiet.left (by omega) (by omega) q
        rw [Nat.add_zero]
        exact iff_of_false (fun z => Tracks.sub_u_ne (by decide) (by omega) z pair.2)
          (by decide)
      exact iff_of_false q.2 (by decide)
    cases i with
    | zero => simp at hi; omega
    | succ i =>
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        let y := 144*place x (i+1) (j+1)
        have e₂ : y/2 = 144*place x i (j+1) := by unfold y; rw [up_two]; omega
        have e₃ : y/3 = 144*place x (i+1) j := by unfold y; rw [up_three]; omega
        change Z (y+t) ↔ Pair t
        by_cases low : t < 4
        · have both := initial (by unfold y; omega : 6 ≤ y) (by unfold y; omega) q
            (by rw [e₂]; exact h.quadrant hx miss _ _)
            (by rw [e₃]; exact h.quadrant hx miss _ _)
          rcases (by omega : t = 2 ∨ t = 3) with rfl|rfl
          · exact iff_of_true both.1 (by decide)
          exact iff_of_true both.2 (by decide)
        have half := ih (t/2) (by omega) (i := i) (j := j+1)
          (by rw [Nat.pow_succ] at hi; omega) (by omega)
        have third := ih (t/3) (by omega) (i := i+1) (j := j)
          (by omega) (by rw [Nat.pow_succ] at hj; omega)
        rw [zero_rule (by omega : 3 ≤ y+t),pair_rule (by omega : 4 ≤ t),
          show y+t-3 = y+(t-3) by omega,show y+t-2 = y+(t-2) by omega,
          ih (t-3) (by omega) (i := i+1) (j := j+1) (by omega) (by omega),
          ih (t-2) (by omega) (i := i+1) (j := j+1) (by omega) (by omega),
          show (y+t)/2 = 144*place x i (j+1)+t/2 by unfold y at *; omega,
          show (y+t)/3 = 144*place x (i+1) j+t/3 by unfold y at *; omega,
          half,third,show (2 ∣ y+t) = (2 ∣ t) by apply propext; unfold y; omega,
          show (3 ∣ y+t) = (3 ∣ t) by apply propext; unfold y; omega]

def Opening (x : Nat) := ∀ i j t, 0 < t → t < 2^i → t < 3^j →
  (Z (144*place x i j+t) ↔ Z t)

def Ordinary (x : Nat) := ∀ i j t, t < 2^i → t < 3^j →
  (Z (144*place x i j+t) ↔ Pair t)

theorem Bare.limits (h : Bare x) (hx : 0 < x) :
    Opening x ∨ ∃ a b, Ordinary (place x a b) ∧ OffsetGrid.Unbounded 2 3 := by
  by_cases all : ∀ i j, Z (144*place x i j+1)
  · left
    intro i j t ht hi hj
    exact (h.cut (2^i*3^j*144)).read hx (Nat.le_refl _) (all i j) ht hi hj
  apply Or.inr
  apply Classical.byContradiction
  intro none
  apply all
  intro a b
  apply Classical.byContradiction
  intro miss
  have base := h.shift a b
  have pos := GrowthSquare.pos hx a b
  exact none ⟨a,b,fun _ _ _ => base.ordinary pos miss,base.escape pos miss⟩

theorem Opening.excludes (h : Opening x) (a b : Nat) : ¬ Ordinary (place x a b) := by
  intro ordinary
  have yes := (h (a+1) (b+1) 1 (by decide)
      (Nat.lt_of_le_of_lt (by omega : 1 ≤ a+1) (Nat.lt_pow_self (by decide)))
      (Nat.lt_of_le_of_lt (by omega : 1 ≤ b+1) (Nat.lt_pow_self (by decide)))).mpr
        (by decide +kernel)
  have no := ordinary 1 1 1 (by decide) (by decide)
  rw [show place (place x a b) 1 1 = place x (a+1) (b+1) by
    unfold place; rw [Nat.pow_add,Nat.pow_add]; ac_rfl] at no
  exact (by decide : ¬ Pair 1) (no.mp yes)

end IMark.Long.Neighbours23.Reverse
