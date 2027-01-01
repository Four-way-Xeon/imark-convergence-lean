import IMark.Research.Neighbours23LeftAffine

/-!
# Rigidity when all left hits are absent

On a smooth orbit with no losing left neighbour, the set of losing
right neighbours above a fixed initial margin is closed downwards.
One missing right hit therefore gives a whole quadrant of quiet
centres and unbounded weights.

If the entire progression Dn-1 has no losing heap, the alternative
to unbounded weights is especially rigid. Every positive prefix
recurs at *every* multiple of an explicit period of quadratic size.
When five does not divide D, this conclusion is unconditional.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place up_two up_three)
open GrowthLadder23 (Quiet)
open OffsetGrid (Unbounded)
open Pressure (Reach)

variable {x D n i j t L c : Nat}

def Bare (x : Nat) := ∀ i j, ¬ Z (place x i j-1)

theorem Bare.cut (h : Bare x) (m : Nat) : Avoid x m := by
  rintro _ ⟨i,j,rfl,_⟩
  exact h i j

theorem Bare.shift (h : Bare x) (a b : Nat) : Bare (place x a b) := by
  intro i j
  rw [show place (place x a b) i j = place x (a+i) (b+j) by
    unfold place; rw [Nat.pow_add,Nat.pow_add]; ac_rfl]
  exact h _ _

/-- Reach the origin by any number of horizontal and vertical steps. -/
theorem Bare.down (h : Bare x) (hx : 0 < x) (right : Z (144*place x i j+1)) :
    Z (144*x+1) := by
  have both (a b : Nat) (hit : Z (144*place x a b+1)) :=
    (h.cut (2^a*3^b*144)).local
      (show Reach x (place x a b) (2^a*3^b) from ⟨a,b,rfl,Nat.le_refl _⟩)
      (GrowthSquare.pos hx a b) hit
  induction i with
  | succ i ih =>
    have on := (both _ _ right).1
    rw [up_two,show 72*(2*place x i j) = 144*place x i j by omega] at on
    exact ih on
  | zero =>
    induction j with
    | zero => simpa [place] using right
    | succ j ih =>
      have on := (both _ _ right).2
      rw [up_three,show 48*(3*place x 0 j) = 144*place x 0 j by omega] at on
      exact ih on

theorem Bare.quadrant (h : Bare x) (hx : 0 < x) (miss : ¬ Z (144*x+1)) (i j : Nat) :
    Quiet (144*place x i j) := by
  have left : ¬ Z (144*place x i j-1) := (h.shift i j) 4 2
  exact ⟨left,fun hit => miss (h.down hx hit)⟩

theorem Bare.escape (h : Bare x) (hx : 0 < x) (miss : ¬ Z (144*x+1)) :
    Unbounded 2 3 := by
  apply GrowthLadder23.quiet_iff.mp
  intro N
  refine ⟨144*x,by omega,?_⟩
  intro j _
  have q := h.quadrant hx miss j j
  unfold place at q
  rw [← Nat.mul_pow,show 2*3 = 6 by decide,Nat.mul_left_comm 144] at q
  exact q

/-- The alternative to escape on a left-free smooth orbit. -/
theorem Bare.read (h : Bare x) (hx : 0 < x) (bounded : ¬ Unbounded 2 3)
    (ht : 0 < t) (hi : t < 2^i) (hj : t < 3^j) :
    Z (144*place x i j+t) ↔ Z t := by
  have right : Z (144*place x i j+1) :=
    Classical.byContradiction (fun off => bounded ((h.shift i j).escape
      (GrowthSquare.pos hx i j) off))
  exact (h.cut (2^i*3^j*144)).read hx (Nat.le_refl _) right ht hi hj

/-- For steps coprime to five, a long ordinary word supplies a left hit.
The location inside the word is chosen by one congruence modulo five. -/
theorem seed_of_unbounded (hd : ¬ 5 ∣ D) (u : Unbounded 2 3) :
    ∃ r, 1 < D*r ∧ Z (D*r-1) := by
  have pos : 0 < D := by omega
  obtain ⟨x,hx,sq⟩ := GrowthSquare.ordinary_square (.inr ⟨rfl,rfl⟩) u 0 (104*D) 0
  have ordinary : GrowthSquare.Ordinary 2 3 (104*D) x := by
    simpa [place] using sq 0 0 (by decide) (by decide)
  obtain ⟨s,lo,hi,eq⟩ := GrowthWeight.align (x+3) hd
  let r := 5*(x/(5*D))+s
  have f : D*r = 5*(D*(x/(5*D)))+D*s := by
    unfold r
    rw [Nat.mul_add,Nat.mul_left_comm D 5]
  have b := Nat.div_add_mod x (5*D)
  rw [Nat.mul_assoc] at b
  have rem := Nat.mod_lt x (by omega : 0 < 5*D)
  have small := Nat.mul_le_mul_left D hi
  have large := Nat.mul_le_mul_left D lo
  refine ⟨r,by omega,?_⟩
  have z := (ordinary (D*r-1-x) (by omega)).mpr (.inl (by omega))
  rwa [Nat.add_sub_of_le (by omega : x ≤ D*r-1)] at z

/-- All positive indices are tested. -/
def NoLeft (D : Nat) := ∀ n, 0 < n → ¬ Z (D*n-1)

/-- A period for a positive prefix need not work for a longer one. -/
def PrefixPeriods (D : Nat) := ∀ L, 0 < L →
  ∃ p, 0 < p ∧ p ≤ 864*D*L^2 ∧ D ∣ p ∧ ∀ n, Same (p*n) 0 (L+1)

theorem NoLeft.bare (h : NoLeft D) (hn : 0 < n) : Bare (D*n) := by
  intro i j
  rw [place,Nat.mul_left_comm (2^i*3^j)]
  exact h _ (GrowthSquare.pos hn i j)

theorem NoLeft.periods (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    PrefixPeriods D := by
  intro L hl
  obtain ⟨i,lo,up⟩ := GrowthWeight.next_power (by decide : 1 < 2) hl
  obtain ⟨j,lo',up'⟩ := GrowthWeight.next_power (by decide : 1 < 3) hl
  let p := 144*(2^i*3^j)*D
  have high := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 144 (Nat.mul_le_mul up up'))
  refine ⟨p,Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) hd,?_,
    Nat.dvd_mul_left _ _,?_⟩
  · apply Nat.le_trans high
    rw [Nat.pow_two,show 864 = 144*2*3 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  intro n t ht le
  by_cases empty : n = 0
  · simp [empty]
  rw [Nat.zero_add,show p*n = 144*place (D*n) i j by unfold p place; ac_rfl]
  exact (h.bare (by omega : 0 < n)).read (Nat.mul_pos hd (by omega)) bounded
    ht (by omega) (by omega)

/-- The exceptional branch is possible only for a step divisible by five
and would disprove a common settling bound. -/
theorem NoLeft.alternative (h : NoLeft D) (hd : 0 < D) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ PrefixPeriods D := by
  by_cases u : Unbounded 2 3
  · refine .inl ⟨?_,u⟩
    apply Classical.byContradiction
    intro notFive
    obtain ⟨r,pos,hit⟩ := seed_of_unbounded notFive u
    exact h r (Nat.pos_of_mul_pos_left (by omega : 0 < D*r)) hit
  exact .inr (h.periods hd u)

theorem NoLeft.coprime (h : NoLeft D) (hd : ¬ 5 ∣ D) : PrefixPeriods D :=
  (h.alternative (by omega)).resolve_left fun e => hd e.1

theorem NoLeft.uniform (h : NoLeft D) (hd : 0 < D) (hc : PaperBound 2 3 c) :
    PrefixPeriods D := h.periods hd
      (fun u => OffsetGrid.no_bound (by decide) (by decide) (by decide) u ⟨c,hc⟩)

/-- Every factor starting at a positive heap recurs at every multiple
of a single period. The bound depends on its right endpoint. -/
theorem PrefixPeriods.factor (h : PrefixPeriods D) (hx : 0 < x) (L : Nat) :
    ∃ p, 0 < p ∧ p ≤ 864*D*(x+L)^2 ∧ D ∣ p ∧
      ∀ n t, t ≤ L → (Z (x+p*n+t) ↔ Z (x+t)) := by
  obtain ⟨p,pos,le,dvd,copy⟩ := h (x+L) (by omega)
  refine ⟨p,pos,le,dvd,?_⟩
  intro n t ht
  have same := copy n (x+t) (by omega) (by omega)
  rwa [Nat.zero_add,show p*n+(x+t) = x+p*n+t by omega] at same

end IMark.Long.Neighbours23.Reverse
