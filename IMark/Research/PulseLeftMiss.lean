import IMark.Research.Neighbours23Left
import IMark.Research.Multiples
import IMark.Research.GrowthWeight

/-!
# A winning sample one below a multiple of any positive step

A rectangle of left losses forces a high weight just before its
upper corner. Two further left losses force a small weight thirty
steps of size D earlier, which is incompatible with the rise bound.
The rectangle has separate horizontal and vertical sizes, keeping
the largest multiplier quadratic in D.
-/

namespace IMark.Long.Pulse.LeftMiss

open Neighbours23
open GrowthSquare (place up_two up_three)
open OffsetGrid
open Tracks

variable {D x y a b i j k : Nat}

def Miss (x : Nat) := value 2 3 (x-1) ≠ 0

instance : DecidablePred Miss := fun x => by unfold Miss; infer_instance

def Filled (x a b : Nat) := ∀ i j, i ≤ a → j ≤ b → Z (place x i j-1)

private theorem blocked (hy : 0 < y) (a : Z (2*y-1)) (b : Z (3*y-1)) :
    Blocked (6*y) := by
  constructor
  · intro z
    apply quotient_ne (.inl rfl) (by omega : 0 < 3*y-1) _ b
    rwa [show 2*(3*y-1) = 6*y-2 by omega]
  intro z
  apply quotient_ne (.inr rfl) (by omega : 0 < 2*y-1) _ a
  rwa [show 3*(2*y-1) = 6*y-3 by omega]

/-- The two extra samples eliminate the subtraction options. -/
theorem small (hy : 0 < y) (a : Z (2*y-1)) (b : Z (3*y-1)) :
    weight 2 3 (6*y) ≤ 1 := by
  by_cases z : Z (6*y)
  · have : ¬ 0 < weight 2 3 (6*y) := fun p => weight_pos.mp p z
    omega
  have pair := blocked hy a b
  have g := gate_of_ne (by decide) (by decide) (by omega) z pair.2 pair.1
  rw [weight_eq z,half_exact (by omega),third_exact (by omega)]
  rcases gate_cases g with ⟨_,e⟩|⟨_,e⟩
  · have : ¬ 0 < weight 2 3 (6*y/2) := fun p => weight_pos.mp p e
    omega
  have : ¬ 0 < weight 2 3 (6*y/3) := fun p => weight_pos.mp p e
  omega

private theorem previous (hx : 41 ≤ x) (h : Filled x 8 7) :
    ¬ Z (36*x-5) := by
  have e (i j : Nat) : place (6*x) i j = 6*place x i j := by unfold place; ac_rfl
  rw [show 36*x = 6*(6*x) by omega]
  apply preceding_five (by omega)
  · intro i j hi hj
    have two := h (i+1) j (by omega) (by omega)
    have three := h i (j+1) (by omega) (by omega)
    rw [up_two] at two
    rw [up_three] at three
    rw [e]
    exact blocked (GrowthSquare.pos (by omega) i j) two three
  intro i j hi hj
  have hit := h (i+1) (j+1) (by omega) (by omega)
  rw [up_two,up_three,← Nat.mul_assoc] at hit
  rw [e]
  exact hit

private theorem previous_at (hx : 41 ≤ x) (h : Filled x (a+8) (b+7))
    (hi : i ≤ a) (hj : j ≤ b) : ¬ Z (36*place x i j-5) := by
  have le : x ≤ place x i j :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  apply previous (by omega)
  intro s t hs ht
  rw [show place (place x i j) s t = place x (s+i) (t+j) by
    unfold place; rw [Nat.pow_add,Nat.pow_add]; ac_rfl]
  exact h _ _ (by omega) (by omega)

private theorem level (hx : 41 ≤ x) (h : Filled x (a+8) (b+7))
    (hi : i ≤ a) (hj : j ≤ b) (lim : i+j ≤ k) :
    min (2^i) (3^j) ≤ weight 2 3 (36*place x i j-5) := by
  induction k generalizing i j with
  | zero =>
    have pos := weight_pos.mpr (previous_at hx h hi hj)
    rw [show i = 0 by omega, Nat.pow_zero]
    exact Nat.le_trans (Nat.min_le_left _ _) (by rw [show i = 0 by omega] at pos; exact pos)
  | succ k ih =>
    have pos := weight_pos.mpr (previous_at hx h hi hj)
    cases i with
    | zero => exact Nat.le_trans (Nat.min_le_left _ _) pos
    | succ i =>
      cases j with
      | zero => exact Nat.le_trans (Nat.min_le_right _ _) pos
      | succ j =>
        have l := ih (i := i) (j := j+1) (by omega) hj (by omega)
        have r := ih (i := i+1) (j := j) hi (by omega) (by omega)
        rw [weight_eq (previous_at hx h hi hj),
          show half (36*place x (i+1) (j+1)-5) = 36*place x i (j+1)-5 by
            unfold half; rw [up_two]; omega,
          show third (36*place x (i+1) (j+1)-5) = 36*place x (i+1) j-5 by
            unfold third; rw [up_three]; omega,
          Nat.pow_succ 2,Nat.pow_succ 3]
        rw [Nat.pow_succ 3] at l
        rw [Nat.pow_succ 2] at r
        omega

theorem high (hx : 41 ≤ x) (h : Filled x (a+8) (b+7)) :
    min (2^a) (3^b) ≤ weight 2 3 (36*place x a b-5) :=
  level hx h (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

private theorem rise (x k : Nat) : weight 2 3 (x+5*k) ≤ weight 2 3 x+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have r := Multiples.rise (by decide : 0 < 2) (by decide : 2 < 3) (by decide)
      (n := x+5*(k+1)) (by omega)
    rw [show x+5*(k+1)-5 = x+5*k by omega] at r
    omega

def shifted (a b x : Nat) := 6*(2^a*3^b)*x-5

/-- The two shifted samples cannot both be losing after a filled rectangle. -/
theorem force (hd : 0 < D) (hx : 41 ≤ x) (ha : 6*D < 2^a) (hb : 6*D < 3^b)
    (h : Filled (D*x) (a+8) (b+7)) :
    Miss (D*(2*shifted a b x)) ∨ Miss (D*(3*shifted a b x)) := by
  have le := Nat.le_mul_of_pos_left x hd
  have lo := high (by omega : 41 ≤ D*x) h
  let y := D*shifted a b x
  have step := Nat.le_mul_of_pos_left x (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by decide : 0 < 3)) : 0 < 2^a*3^b)
  have hy : 0 < y := Nat.mul_pos hd (by unfold shifted; rw [Nat.mul_assoc]; omega)
  have eq : y+5*D = 6*place (D*x) a b := by
    unfold y shifted
    rw [Nat.mul_assoc 6, Nat.mul_comm 5 D,← Nat.mul_add,
      Nat.sub_add_cancel (by omega)]
    unfold place
    ac_rfl
  apply Classical.byContradiction
  intro no
  have two : Z (2*y-1) := by
    apply Classical.byContradiction
    intro z
    apply no
    left
    rw [Nat.mul_left_comm]
    exact z
  have three : Z (3*y-1) := by
    apply Classical.byContradiction
    intro z
    apply no
    right
    rw [Nat.mul_left_comm]
    exact z
  have low := small hy two three
  have up := rise (6*y) (6*D-1)
  rw [show 6*y+5*(6*D-1) = 36*place (D*x) a b-5 by omega] at up
  omega

end IMark.Long.Pulse.LeftMiss
