import IMark.Research.Neighbours23LeftModel
import IMark.Research.GrowthLadder23
import IMark.Research.SparseAlignedBox
import IMark.Research.ShiftCoverCount

/-!
# Forcing a zero at offset one in the second game

If the right neighbour never loses on a smooth rectangle, a losing
centre forces left hits at all higher vertices. This is a one-sided
condition. Nothing is assumed about either subtraction at a centre.

On the interior, the left-rectangle test then clears offset minus
five. This particular offset is preserved by both rounded projections.
Two applications of a rectangular estimate produce either a right hit
or a large projection weight at the centre or at offset minus five.
-/

namespace IMark.Long.Neighbours23.Pressure

open GrowthSquare (place up_two up_three)
open OffsetGrid

variable {x y z m n a b i j c r k D : Nat}

def Reach (x y m : Nat) : Prop :=
  ∃ i j, y = place x i j ∧ 2^i*3^j ≤ m

def Miss (x m : Nat) : Prop := ∀ i j, 2^i*3^j ≤ m → ¬ Z (place x i j+1)

private theorem shift (x i j a b : Nat) :
    place (place x i j) a b = place x (i+a) (j+b) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem base_le (x i j : Nat) : x ≤ place x i j :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem Reach.trans (h : Reach x y m) (g : Reach y z n) : Reach x z (m*n) := by
  obtain ⟨i,j,rfl,hi⟩ := h
  obtain ⟨a,b,rfl,hb⟩ := g
  refine ⟨i+a,j+b,shift _ _ _ _ _,?_⟩
  rw [Nat.pow_add,Nat.pow_add,show 2^i*2^a*(3^j*3^b) = 2^i*3^j*(2^a*3^b) by ac_rfl]
  exact Nat.mul_le_mul hi hb

theorem Reach.weaken (h : Reach x y m) (le : m ≤ n) : Reach x y n := by
  obtain ⟨i,j,e,hi⟩ := h
  exact ⟨i,j,e,Nat.le_trans hi le⟩

theorem Miss.next (h : Miss x (m*n)) (g : Reach x y m) : Miss y n := by
  intro i j le
  obtain ⟨p,q,e,l⟩ := g.trans (show Reach y (place y i j) n from ⟨i,j,rfl,le⟩)
  rw [e]
  exact h _ _ l

private theorem quiet (hd : 6 ∣ x) (hx : 6 ≤ x)
    (right : ¬ Z (x+1)) (left : ¬ Z (x-1)) : GrowthLadder23.Left x :=
  GrowthLadder23.Quiet.left hx hd ⟨left,right⟩

theorem Miss.start (h : Miss x m) (hd : 6 ∣ x) (hx : 6 ≤ x)
    (hit : Z x) (hm : 1 ≤ m) : Z (x-1) := by
  have no : ¬ Z (x+1) := by simpa [place] using h 0 0 (by simpa using hm)
  apply Classical.byContradiction
  intro off
  exact Tracks.sub_u_ne (by decide) (by omega) hit (quiet hd hx no off).2

/-- A single left hit fills the entire upper rectangle of left hits.
The half and third parents are treated separately. -/
theorem Miss.spread (h : Miss x m) (hd : 6 ∣ x) (hx : 6 ≤ x)
    (hit : Z (x-1)) (le : 2^i*3^j ≤ m) : Z (place x i j-1) := by
  have dv (p q : Nat) : 6 ∣ place x p q := Nat.dvd_mul_left_of_dvd hd _
  have size (p q : Nat) : 6 ≤ place x p q := Nat.le_trans hx (base_le _ _ _)
  induction i with
  | succ i ih =>
    apply Classical.byContradiction
    intro off
    have pair := quiet (dv _ _) (size _ _) (h _ _ le) off
    rw [up_two] at pair
    have := size i j
    have smaller : 2^i*3^j ≤ m := by
      rw [Nat.pow_succ,Nat.mul_right_comm] at le
      omega
    apply Tracks.quotient_ne (.inl rfl) (by omega) _ (ih smaller)
    rw [show 2*(place x i j-1) = 2*place x i j-2 by omega]
    exact pair.2
  | zero =>
    induction j with
    | succ j ih =>
      apply Classical.byContradiction
      intro off
      have pair := quiet (dv _ _) (size _ _) (h _ _ le) off
      rw [up_three] at pair
      have := size 0 j
      have smaller : 2^0*3^j ≤ m := by
        simp only [Nat.pow_zero,Nat.one_mul,Nat.pow_succ] at le ⊢
        omega
      apply Tracks.quotient_ne (.inr rfl) (by omega) _ (ih smaller)
      rw [show 3*(place x 0 j-1) = 3*place x 0 j-3 by omega]
      exact pair.1
    | zero => simpa [place] using hit

/-- A rectangle of left hits eliminates the preceding term on the
centre progression. One extra doubling blocks the other subtraction. -/
theorem Miss.before (h : Miss x 186624) (hd : 6 ∣ x) (hx : 122 ≤ x) (hit : Z (x-1)) :
    ¬ Z (12*x-5) := by
  have left (i j : Nat) (hi : i ≤ 8) (hj : j ≤ 6) : Z (place x i j-1) :=
    h.spread hd (by omega) hit (Nat.le_trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)) (by decide))
  have eq (i j : Nat) : place (2*x) i j = 2*place x i j := by unfold place; ac_rfl
  have above (i j : Nat) (hi : i ≤ 7) (hj : j ≤ 6) : Z (place (2*x) i j-1) := by
    rw [eq,← up_two]
    exact left _ _ (by omega) hj
  rw [show 12*x = 6*(2*x) by omega]
  apply preceding_five (by omega) _ above
  intro i j hi hj
  have big := base_le x i j
  constructor
  · rw [eq,show 2*place x i j-2 = 2*(place x i j-1) by omega]
    exact fun z => Tracks.quotient_ne (.inl rfl) (by omega) z (left _ _ (by omega) hj)
  · have le := base_le (2*x) i j
    rw [show place (2*x) i j-3 = place (2*x) i j-1-2 by omega]
    exact Tracks.sub_u_ne (by decide) (by omega) (above _ _ hi hj)

/-- At a centre divisible by six, subtracting five commutes with both
rounded projections. -/
theorem minus_five (hd : 6 ∣ x) (hx : 15 ≤ x) :
    half (x-5) = x/2-5 ∧ third (x-5) = x/3-5 := by
  unfold half third
  omega

/-- An entire rectangle of nonzero entries at offset minus five
gives a large weight at that same offset. -/
theorem shifted_box (hd : 6 ∣ x) (hx : 15 ≤ x)
    (clear : ∀ i j, i ≤ a → j ≤ b → ¬ Z (place x i j-5))
    (ha : r+1 ≤ 2^(a+1)) (hb : 2*r+1 ≤ 3^(b+1)) :
    r ≤ weight 2 3 (place x a b-5) := by
  induction r using Nat.strongRecOn generalizing a b with
  | ind r ih =>
    have top := clear a b (Nat.le_refl _) (Nat.le_refl _)
    have pos := weight_pos.mpr top
    by_cases small : r ≤ 1
    · omega
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      cases b with
      | zero => simp at hb; omega
      | succ b =>
        have align : 6 ∣ place x (a+1) (b+1) := Nat.dvd_mul_left_of_dvd hd _
        have eq := minus_five align (Nat.le_trans hx (base_le _ _ _))
        have e₂ : place x (a+1) (b+1)/2 = place x a (b+1) := by rw [up_two]; omega
        have e₃ : place x (a+1) (b+1)/3 = place x (a+1) b := by rw [up_three]; omega
        have p := ih (r/2) (by omega) (a := a) (b := b+1)
          (fun i j hi hj => clear _ _ (by omega) hj)
          (by rw [Nat.pow_succ 2 (a+1)] at ha; omega) (by omega)
        have q := ih (r/3) (by omega) (a := a+1) (b := b)
          (fun i j hi hj => clear _ _ hi (by omega)) (by omega)
          (by rw [Nat.pow_succ 3 (b+1)] at hb; omega)
        have residual : 2*(place x (a+1) (b+1)-5)%3 = 2 := by
          have := Nat.le_trans hx (base_le x (a+1) (b+1))
          omega
        rw [weight_eq top,eq.1,eq.2,e₂,e₃,residual]
        omega

private theorem factor_le (hi : i ≤ a) (hj : j ≤ b) : 2^i*3^j ≤ 2^a*3^b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hj)

/-- One losing centre and no right hits above it suffice. -/
theorem Miss.weight (h : Miss x (m*186624)) (hd : 6 ∣ x) (hx : 122 ≤ x)
    (hit : Z x) (room : 2^a*3^b ≤ m)
    (ha : r+1 ≤ 2^(a+1)) (hb : 2*r+1 ≤ 3^(b+1)) :
    r ≤ OffsetGrid.weight 2 3 (place (12*x) a b-5) := by
  have hm : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) room
  have initial := h.start hd (by omega) hit (by omega)
  apply shifted_box (by omega) (by omega) _ ha hb
  intro i j hi hj
  have le := Nat.le_trans (factor_le hi hj) room
  have left := h.spread hd (by omega) initial (Nat.le_trans le (by omega))
  have block := h.next (show Reach x (place x i j) m from ⟨i,j,rfl,le⟩)
  rw [show place (12*x) i j = 12*place x i j by unfold place; ac_rfl]
  exact block.before (Nat.dvd_mul_left_of_dvd hd _) (Nat.le_trans hx (base_le _ _ _)) left

/-- The largest multiplier is quartic in the required weight. -/
def cap (r : Nat) := 144 * (2*(r*r)) * (2*(r*r)*186624)

theorem cap_eq (r : Nat) : cap r = 107495424 * r^4 := by
  unfold cap
  rw [show r^4 = r*r*r*r by simp [Nat.pow_succ],
    show 107495424 = 144*2*(2*186624) by decide]
  ac_rfl

private theorem size (hx : 144 ≤ x) (ha : r+1 ≤ 2^(a+1)) :
    5*r+10 ≤ place x a b := by
  have le := Nat.le_mul_of_pos_right (2^a) (Nat.pow_pos (n := b) (by decide : 0 < 3))
  have q := Nat.mul_le_mul le hx
  unfold place
  rw [Nat.pow_succ] at ha
  omega

/-- No right hit forces a peak at a smooth multiple, in one of two
neighbouring positions on the progression of step five. The centre is
divisible by any prescribed power of three up to the target weight. -/
theorem Miss.peak (h : Miss x (cap r)) (hx : 0 < x) (pow : 3^k ≤ r) :
    ∃ y, Reach x y (cap r) ∧ 3^k ∣ y ∧ 5*r+10 ≤ y ∧
      (r ≤ OffsetGrid.weight 2 3 y ∨ r ≤ OffsetGrid.weight 2 3 (y-5)) := by
  have hr : 0 < r := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) pow
  obtain ⟨a,b,ha,hb,_,room⟩ := Aligned.balanced hr
  let m := 2*(r*r)
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.mul_pos hr hr)
  have divisor (z : Nat) : 3^k ∣ place z a b := by
    have le : k ≤ b := by
      by_cases yes : k ≤ b
      · exact yes
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
      omega
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ le) _) _
  have source : Reach x (144*x) 144 := by
    exact ⟨4,2,rfl,by decide⟩
  have high : 144 ≤ 144*x := by omega
  have vertex (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      Reach x (place (144*x) i j) (144*m) :=
    source.trans ⟨i,j,rfl,Nat.le_trans (factor_le hi hj) room⟩
  by_cases big : r ≤ OffsetGrid.weight 2 3 (place (144*x) a b)
  · refine ⟨_,(vertex a b (by omega) (by omega)).weaken ?_,divisor _,size high ha,.inl big⟩
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hm (by decide))
  obtain ⟨i,j,hi,hj,hit⟩ := Aligned.box_multiple (x := 144*x) (r := r-1) (a := a) (b := b)
    (u := 2) (v := 3) (by omega) (by omega) (by unfold place at big; omega)
  rw [Nat.mul_comm] at hit
  let z := place (144*x) i j
  have step : Reach x z (144*m) := vertex i j hi hj
  have more : Miss z (m*186624) := h.next step
  have hd : 6 ∣ z := Nat.dvd_mul_left_of_dvd (by omega : 6 ∣ 144*x) _
  have bound : 144 ≤ z := Nat.le_trans high (base_le _ _ _)
  have next : Reach z (place (12*z) a b) (m*186624) := by
    have p : Reach z (12*z) 12 := ⟨2,1,rfl,by decide⟩
    have q : Reach (12*z) (place (12*z) a b) m := ⟨a,b,rfl,room⟩
    exact (p.trans q).weaken (by omega)
  exact ⟨_,step.trans next,divisor _,size (by omega : 144 ≤ 12*z) ha,
    .inr (more.weight hd (by omega) hit room ha hb)⟩

/-- Under uniform convergence, the same finite list of multipliers
works for every positive input. -/
theorem right_cover (hc : PaperBound 2 3 c) (far : c < (r-1)*5+3) :
    ShiftCover.Cover (fun y => Z (y+1)) (cap r) := by
  intro x hx
  apply Classical.byContradiction
  intro none
  have h : Miss x (cap r) := fun i j le hit => none ⟨i,j,le,hit⟩
  have hc₀ := hc.1
  obtain ⟨y,_,_,lo,w⟩ := h.peak hx (k := 0) (by simp; omega)
  apply Nat.not_le.mpr far
  rcases w with w|w
  · exact OffsetGrid.bound (by decide) (by decide) (by decide) hc (by omega :
      r-1 < OffsetGrid.weight 2 3 y) (by omega)
  exact OffsetGrid.bound (by decide) (by decide) (by decide) hc (by omega :
    r-1 < OffsetGrid.weight 2 3 (y-5)) (by omega)

/-- The positive step of the arithmetic progression is unrestricted. -/
theorem right_density (hc : PaperBound 2 3 c) (hd : 0 < D) (N : Nat) :
    N / (322486272 * ((c-3)/5+2)^4) ≤
      ShiftCover.count (fun y => Z (y+1)) D N := by
  have hit := (right_cover (r := (c-3)/5+2) hc (by omega)).count hd N
  rw [cap_eq,show ∀ a : Nat, 107495424*a*3 = 322486272*a by intro a; omega] at hit
  exact hit

end IMark.Long.Neighbours23.Pressure
