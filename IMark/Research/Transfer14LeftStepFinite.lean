import IMark.Research.Transfer14LeftStepDensity

/-!
# A finite list for a missed reset at 24x

One aligned table based at 24x suffices. A low-weight corner recovers
a zero, which forces a right hit and descends to the base of the table.
A large corner uses the same fixed backward displacement for the whole
progression. For bounded weights no displacement is needed.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place)
open Pressure (Reach)
open OffsetGrid (weight)

variable {x D n k R δ : Nat}

def earlyCap (R : Nat) := 2*(R*R)*24

theorem earlyCap_eq (R : Nat) : earlyCap R = 48*R^2 := by
  unfold earlyCap
  rw [Nat.pow_two,show 48 = 2*24 by decide]
  ac_rfl

/-- The missed triple has one of two explicit witnesses on the
smooth orbit: a losing left neighbour, or a large weight. -/
theorem early_test (hx : 4 ≤ x) (res : x%3 ≠ 2) (hr : 3^k ≤ R)
    (miss : gateBit (4*x-10) ≠ true) :
    ∃ i j, 2^i*3^j ≤ earlyCap R ∧
      (Z (place x i j-1) ∨ (3^k ∣ place x i j ∧ R ≤ weight 2 3 (place x i j))) := by
  apply Classical.byContradiction
  intro none
  have avoid : Avoid x (2*(R*R)*24) := by
    rintro _ ⟨i,j,rfl,le⟩ z
    exact none ⟨i,j,le,.inl z⟩
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 3)) hr
  obtain ⟨a,b,ha,hb,_,cap⟩ := Aligned.balanced pos
  have room (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) : 2^i*3^j ≤ 2*(R*R) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)) cap
  have reach (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      Reach x (24*place x i j) (2*(R*R)*24) :=
    (show Reach x (place x i j) (2*(R*R)) from ⟨i,j,rfl,room i j hi hj⟩).trans
      ⟨3,1,rfl,by decide⟩
  have low : weight 2 3 (2^a*3^b*(24*x)) ≤ R-1 := by
    rw [show 2^a*3^b*(24*x) = 24*place x a b by unfold place; ac_rfl]
    by_cases large : R ≤ weight 2 3 (24*place x a b)
    · have kb : k ≤ b := by
        by_cases le : k ≤ b
        · exact le
        have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
        omega
      have dvd : 3^k ∣ 24*place x a b := Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ kb) _) _) _
      obtain ⟨i,j,e,bound⟩ := reach a b (by omega) (by omega)
      rw [e] at large dvd
      exact (none ⟨i,j,bound,.inr ⟨dvd,large⟩⟩).elim
    omega
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (a := a) (b := b)
    (by omega) (by omega) low
  rw [show 24*x*(2^i*3^j) = 24*place x i j by unfold place; ac_rfl] at z
  have base : Avoid x 24 := fun _ reach => avoid _ (reach.weaken
    (by have := Nat.mul_pos pos pos; omega))
  apply miss
  apply base.gate24 hx res
  apply avoid.down24 (by omega) (room i j hi hj)
  apply Classical.byContradiction
  intro no
  have big := GrowthSquare.pos (by omega : 0 < x) i j
  have left := avoid _ (reach i j hi hj)
  have quiet := GrowthLadder23.Quiet.left (by omega) (by omega) ⟨left,no⟩
  exact Tracks.sub_u_ne (by decide) (by omega) z quiet.2

/-- With a global bound on weights, an unshifted witness works. -/
theorem early_unshifted (low : ∀ y, weight 2 3 y < R) (hx : 4 ≤ x) (res : x%3 ≠ 2)
    (miss : gateBit (4*x-10) ≠ true) :
    ∃ i j, 2^i*3^j ≤ earlyCap R ∧ Z (place x i j-1) := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (low 0)
  obtain ⟨i,j,le,out⟩ := early_test hx res (k := 0) pos miss
  exact ⟨i,j,le,out.resolve_right fun p => Nat.not_le_of_lt (low _) p.2⟩

def earlyRange (D : Nat) := earlyCap (CoprimeSteps.radius D)

theorem range_comparison (D : Nat) : rangeLimit D = 36 * earlyRange D := by
  unfold rangeLimit CoprimeSteps.cap earlyRange earlyCap
  rw [Nat.pow_two]
  omega

def EarlySeen (D δ n : Nat) := ∃ i j, 2^i*3^j ≤ earlyRange D ∧ Signal D δ (2^i*3^j*n)

/-- The same displacement works throughout the progression. -/
theorem early_alternative (hd : ¬ 5 ∣ D) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ ∀ n, 4 ≤ D*n → (D*n)%3 ≠ 2 →
      gateBit (4*(D*n)-10) ≠ true → EarlySeen D δ n := by
  obtain ⟨k,big,small⟩ := GrowthWeight.next_power (by decide : 1 < 3)
    (by omega : 0 < 10*D+238)
  obtain ⟨δ,t,ht,hl,eq⟩ := displacement hd big
  have limit : δ ≤ 48363720 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < D)
    omega
  have unit : ¬ 5 ∣ δ := by
    intro five
    have := Nat.dvd_mul_left_of_dvd five D
    omega
  let R := 39003*3^k
  have le : R ≤ CoprimeSteps.radius D := by unfold R CoprimeSteps.radius; omega
  have inc : earlyCap R ≤ earlyRange D := by
    rw [earlyRange,earlyCap_eq,earlyCap_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
  refine ⟨δ,limit,unit,?_⟩
  intro n large res miss
  obtain ⟨i,j,bound,out⟩ := early_test large res (show 3^k ≤ R by unfold R; omega) miss
  refine ⟨i,j,Nat.le_trans bound inc,?_⟩
  rcases out with hit|⟨dvd,high⟩
  · rw [place,Nat.mul_left_comm (2^i*3^j)] at hit
    exact .inl hit
  obtain ⟨lt,hit⟩ := earlier big ht hl eq dvd high
  rw [place,Nat.mul_left_comm (2^i*3^j)] at lt hit
  rw [← Nat.mul_sub] at hit
  exact .inr ⟨Nat.lt_of_mul_lt_mul_left lt,hit⟩

/-- Express either branch of the search as an interval for one
strictly positive losing heap on the progression. -/
theorem EarlySeen.locate (h : EarlySeen D δ n) (small : δ ≤ 48363720)
    (big : 48363722 ≤ D*n) :
    ∃ r, n-48363720 ≤ r ∧ r ≤ earlyRange D*n ∧ 1 < D*r ∧ Z (D*r-1) := by
  obtain ⟨i,j,bound,hit⟩ := h
  have base := Nat.le_mul_of_pos_left n (Nat.mul_pos
    (Nat.pow_pos (n := i) (by decide : 0 < 2)) (Nat.pow_pos (n := j) (by decide : 0 < 3)))
  have top := Nat.mul_le_mul_right n bound
  have before : 1 < D*(2^i*3^j*n) :=
    Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ base)
  rcases hit with z|⟨pos,z⟩
  · exact ⟨_,by omega,top,before,z⟩
  refine ⟨2^i*3^j*n-δ,by omega,by omega,?_,z⟩
  by_cases unit : D = 1
  · simp only [unit,Nat.one_mul] at big ⊢
    omega
  have hd := Nat.pos_of_mul_pos_right (show 0 < D*n by omega)
  exact Nat.lt_of_lt_of_le (by omega : 1 < D) (Nat.le_mul_of_pos_right _ (by omega))

end IMark.Long.Neighbours23.Reverse
