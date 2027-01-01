import IMark.Research.Transfer14LeftStep
import IMark.Research.Neighbours23Finite

/-!
# Descending to the exact powers needed by a copied word

Halving a right hit only needs divisibility by 12. A step down the
thirds needs divisibility by 72. The offset being copied already
provides both requirements whenever the corresponding step is used.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place up_two up_three)
open Pressure (Reach)

variable {x y i j m a b l t : Nat}

theorem Avoid.restrict_place (h : Avoid x m) (lim : 2^i*3^j*l ≤ m) :
    Avoid (place x i j) l := by
  have step : Reach x (place x i j) (2^i*3^j) := ⟨i,j,rfl,Nat.le_refl _⟩
  exact fun _ reach => h _ ((step.trans reach).weaken lim)

private theorem Avoid.strip72 (h : Avoid x 72) (hx : 0 < x) (right : Z (72*x+1)) :
    Z (36*x+1) ∧ Z (24*x+1) := by
  have free (i j : Nat) (room : 2^i*3^j ≤ 72) : ¬ Z (2^i*3^j*x-1) :=
    h _ ⟨i,j,rfl,room⟩
  have f := pull (y := 72*x) (by omega) (by omega)
  rw [show 72*x/2 = 36*x by omega,show 72*x/4 = 18*x by omega,
    show 72*x/8 = 9*x by omega,show 72*x/3 = 24*x by omega] at f
  exact f (free 3 2 (by decide)) (free 2 2 (by decide)) (free 1 2 (by decide))
    (free 0 2 (by decide)) (free 3 1 (by decide)) right

private theorem Avoid.strip12 (h : Avoid x 12) (hx : 0 < x) (right : Z (12*x+1)) :
    Z (6*x+1) := by
  have f := half_right (by omega : 12 ∣ 12*x) (by omega)
  rw [show 12*x/2 = 6*x by omega] at f
  exact f (h _ ⟨1,1,rfl,by decide⟩) right

private theorem product (i j a b : Nat) :
    2^(i+a)*3^(j+b) = 2^i*3^j*(2^a*3^b) := by
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem placed (x i j a b : Nat) :
    place x (i+a) (j+b) = 2^a*3^b*place x i j := by
  unfold place
  rw [product]
  ac_rfl

private theorem Avoid.half_at (h : Avoid x m) (hx : 0 < x)
    (room : 2^(i+1)*3^j ≤ m) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (right : Z (place x (i+1) j+1)) : Z (place x i j+1) := by
  obtain ⟨i,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  rw [show i+1+1 = i+2 by omega,product] at room
  rw [show i+1+1 = i+2 by omega,placed] at right
  rw [placed]
  exact (h.restrict_place room).strip12 (GrowthSquare.pos hx i j) right

private theorem Avoid.both_at (h : Avoid x m) (hx : 0 < x)
    (room : 2^(i+1)*3^(j+1) ≤ m) (hi : 2 ≤ i) (hj : 1 ≤ j)
    (right : Z (place x (i+1) (j+1)+1)) :
    Z (place x i (j+1)+1) ∧ Z (place x (i+1) j+1) := by
  obtain ⟨i,rfl⟩ : ∃ k, i = k+2 := ⟨i-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  rw [show i+2+1 = i+3 by omega,show j+1+1 = j+2 by omega,product] at room
  rw [show i+2+1 = i+3 by omega,show j+1+1 = j+2 by omega,placed] at right ⊢
  rw [placed x i j 3 1]
  exact (h.restrict_place room).strip72 (GrowthSquare.pos hx i j) right

/-- Read positive offsets directly at the selected point in the
grid. The containing rectangle does not need any extra margin. -/
theorem Avoid.read_exact (h : Avoid x m) (hx : 0 < x)
    (inside : 2^i*3^j ≤ m) (right : Z (place x i j+1))
    (pos : 0 < t) (hi : t < 2^i) (hj : t < 3^j) :
    Z (place x i j+t) ↔ Z t := by
  have one : Z 1 := by decide +kernel
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases first : t = 1
    · subst t
      exact iff_of_true right one
    by_cases third : t = 3
    · subst t
      rw [show place x i j+3 = place x i j+1+2 by omega]
      exact iff_of_false (Tracks.add_u_ne (by decide) right) (Tracks.add_u_ne (by decide) one)
    cases i with
    | zero => simp at hi; omega
    | succ i =>
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        by_cases second : t = 2
        · subst t
          have lower := h.half_at hx inside
            (by by_cases z : i = 0; · subst i; simp at hi
                omega) (by omega) right
          rw [up_two,show 2*place x i (j+1)+2 = 2*(place x i (j+1)+1) by omega]
          exact iff_of_false (fun z => Tracks.quotient_ne (.inl rfl) (by omega) z lower)
            (fun z => Tracks.quotient_ne (.inl rfl) (by decide : 0 < 1) z one)
        have i2 : 2 ≤ i := by
          by_cases small : i < 2
          · rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> simp at hi <;> omega
          omega
        have j1 : 1 ≤ j := by
          by_cases small : j = 0
          · subst j
            simp at hj
            omega
          omega
        have below := h.both_at hx inside i2 j1 right
        have half := ih (t/2) (by omega) (i := i) (j := j+1)
          (by rw [Nat.pow_succ 2,Nat.mul_right_comm] at inside; omega) below.1 (by omega)
          (by rw [Nat.pow_succ] at hi; omega) (by omega)
        have thirdHit := ih (t/3) (by omega) (i := i+1) (j := j)
          (by rw [Nat.pow_succ 3,← Nat.mul_assoc] at inside; omega) below.2 (by omega)
          (by omega) (by rw [Nat.pow_succ] at hj; omega)
        let y := place x (i+1) (j+1)
        have two : y = 2*place x i (j+1) := up_two _ _ _
        have three : y = 3*place x (i+1) j := up_three _ _ _
        have smaller3 : Z (y+(t-3)) ↔ Z (t-3) :=
          ih (t-3) (by omega) inside right (by omega) (by omega) (by omega)
        have smaller2 : Z (y+(t-2)) ↔ Z (t-2) :=
          ih (t-2) (by omega) inside right (by omega) (by omega) (by omega)
        change Z (y+t) ↔ Z t
        rw [zero_rule (by omega : 3 ≤ y+t),zero_rule (by omega : 3 ≤ t),
          show y+t-3 = y+(t-3) by omega,show y+t-2 = y+(t-2) by omega,
          smaller3,smaller2,
          show (y+t)/2 = place x i (j+1)+t/2 by omega,
          show (y+t)/3 = place x (i+1) j+t/3 by omega,
          show (2 ∣ y+t) = (2 ∣ t) by apply propext; omega,
          show (3 ∣ y+t) = (3 ∣ t) by apply propext; omega]
        simp only [half,thirdHit]

/-- With a base factor of 24, every downward third step starts at a
multiple of 72. The last horizontal step only needs a multiple of 12. -/
theorem Avoid.down24 (h : Avoid x (m*24)) (hx : 0 < x)
    (room : 2^i*3^j ≤ m) (right : Z (24*place x i j+1)) : Z (24*x+1) := by
  induction i with
  | succ i ih =>
    have less : 2^i*3^j ≤ m := by
      rw [Nat.pow_succ 2,Nat.mul_right_comm] at room
      omega
    have base : Avoid (place x i j) 24 := h.restrict_place (Nat.mul_le_mul_right _ less)
    have left : ¬ Z (24*place x i j-1) := base _ ⟨3,1,rfl,by decide⟩
    have pos := GrowthSquare.pos hx i j
    rw [up_two] at right
    have f := half_right (by omega : 12 ∣ 24*(2*place x i j)) (by omega)
    rw [show 24*(2*place x i j)/2 = 24*place x i j by omega] at f
    exact ih less (f left right)
  | zero =>
    induction j with
    | zero => simpa [place] using right
    | succ j ih =>
      rw [Nat.pow_succ 3,← Nat.mul_assoc] at room
      have base : Avoid (place x 0 j) 72 :=
        h.restrict_place (by have := Nat.mul_le_mul_right 24 room; omega)
      rw [up_three,show 24*(3*place x 0 j) = 72*place x 0 j by omega] at right
      exact ih (by omega) (base.strip72 (GrowthSquare.pos hx 0 j) right).2

/-- Only one right hit is needed to generate all three offset-four
hits in the earlier gate. -/
theorem Avoid.gate24 (h : Avoid x 24) (hx : 4 ≤ x)
    (res : x%3 ≠ 2) (right : Z (24*x+1)) : gateBit (4*x-10) = true := by
  have off (i j : Nat) (room : 2^i*3^j ≤ 24) : ¬ Z (2^i*3^j*x-1) :=
    h _ ⟨i,j,rfl,room⟩
  have two : ¬ Z (24*x-2) := by
    rw [show 24*x-2 = 24*x+1-3 by omega]
    exact Tracks.sub_v_ne (by decide) (by omega) right
  have a := at_four (by omega : 6 ∣ 24*x) (by omega) (off 3 1 (by decide)) two
    (by rw [show 24*x/2 = 12*x by omega]; exact off 2 1 (by decide))
  rw [show 24*x/2 = 12*x by omega] at a
  have b := at_four (by omega : 6 ∣ 12*x) (by omega) (off 2 1 (by decide)) a.2
    (by rw [show 12*x/2 = 6*x by omega]; exact off 1 1 (by decide))
  rw [show 12*x/2 = 6*x by omega] at b
  have c := at_four (by omega : 6 ∣ 6*x) (by omega) (off 1 1 (by decide)) b.2
    (by rw [show 6*x/2 = 3*x by omega]; exact off 0 1 (by decide))
  rw [gateBit_iff,show 3*(4*x-10)+16 = 12*x-14 by omega,
    show 2*(4*x-10)+11 = 8*x-9 by omega,show 3*(4*x-10)+17 = 12*x-13 by omega]
  exact Early.sparks hx res (off 0 0 (by decide)) (off 1 0 (by decide))
    (off 2 0 (by decide)) (off 3 0 (by decide)) c.1 b.1 a.1

end IMark.Long.Neighbours23.Reverse
