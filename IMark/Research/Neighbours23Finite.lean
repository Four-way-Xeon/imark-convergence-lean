import IMark.Research.Neighbours23Short

/-!
# A finite alternative at every missing reset

For a step D prime to five, a failure of the three-gate test near
72Dn forces a losing left neighbour at dn or dn-δ in the index
variable. Here d ranges over a bounded list of smooth multipliers
and δ depends on D alone. Both bounds are independent of n.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place up_two up_three)
open Pressure (Reach)

variable {x y D δ i j m n k : Nat}

/-- Finite version of the downwards propagation. -/
theorem Avoid.down (h : Avoid x (m*144)) (hx : 0 < x)
    (room : 2^i*3^j ≤ m) (right : Z (144*place x i j+1)) : Z (144*x+1) := by
  have both (a b : Nat) (le : 2^a*3^b ≤ m) (hit : Z (144*place x a b+1)) :=
    h.local (show Reach x (place x a b) m from ⟨a,b,rfl,le⟩)
      (GrowthSquare.pos hx a b) hit
  induction i with
  | succ i ih =>
    have on := (both _ _ room right).1
    rw [up_two,show 72*(2*place x i j) = 144*place x i j by omega] at on
    exact ih (by rw [Nat.pow_succ 2,Nat.mul_right_comm] at room; omega) on
  | zero =>
    induction j with
    | zero => simpa [place] using right
    | succ j ih =>
      have on := (both _ _ room right).2
      rw [up_three,show 48*(3*place x 0 j) = 144*place x 0 j by omega] at on
      exact ih (by rw [Nat.pow_succ 3,← Nat.mul_assoc] at room; omega) on

/-- Only eight smaller neighbours are needed below 144x. -/
theorem Avoid.four (h : Avoid x 144) (hx : 2 ≤ x) (right : Z (144*x+1)) :
    Z (6*x-4) := by
  have free (i j : Nat) (small : 2^i*3^j ≤ 144) : ¬ Z (2^i*3^j*x-1) :=
    h _ ⟨i,j,rfl,small⟩
  have b : Z (72*x+1) := by
    have p := half_right (by omega : 12 ∣ 144*x) (by omega)
    rw [show 144*x/2 = 72*x by omega] at p
    exact p (free 3 2 (by decide)) right
  have c : Z (24*x+1) := by
    have p := pull (y := 72*x) (by omega) (by omega)
    rw [show 72*x/2 = 36*x by omega,show 72*x/4 = 18*x by omega,
      show 72*x/8 = 9*x by omega,show 72*x/3 = 24*x by omega] at p
    exact (p (free 3 2 (by decide)) (free 2 2 (by decide))
      (free 1 2 (by decide)) (free 0 2 (by decide)) (free 3 1 (by decide)) b).2
  have d : Z (12*x+1) := by
    have p := half_right (by omega : 12 ∣ 24*x) (by omega)
    rw [show 24*x/2 = 12*x by omega] at p
    exact p (free 2 1 (by decide)) c
  have e : Z (6*x+1) := by
    have p := half_right (by omega : 12 ∣ 12*x) (by omega)
    rw [show 12*x/2 = 6*x by omega] at p
    exact p (free 1 1 (by decide)) d
  have two : ¬ Z (6*x-2) := by
    rw [show 6*x-2 = 6*x+1-3 by omega]
    exact Tracks.sub_v_ne (by decide) (by omega) e
  exact (at_four (by omega : 6 ∣ 6*x) (by omega) (free 1 1 (by decide)) two
    (by rw [show 6*x/2 = 3*x by omega]; exact free 0 1 (by decide))).1

/-- The unshifted and translated tests at a single centre. -/
def Absent (D δ x m : Nat) := ∀ y, Reach x y m →
  ¬ Z (y-1) ∧ (D*δ < y → ¬ Z (y-D*δ-1))

theorem Absent.avoid (h : Absent D δ x m) : Avoid x m := fun _ r => (h _ r).1

theorem Absent.next (h : Absent D δ x (m*n)) (r : Reach x y m) :
    Absent D δ y n := fun _ s => h _ (r.trans s)

def rangeLimit (D : Nat) := 6*(CoprimeSteps.cap D*144)

theorem Absent.gates (h : Absent D δ x (rangeLimit D)) (hx : 2 ≤ x)
    (right : ∀ y, 0 < y → Absent D δ y (CoprimeSteps.cap D*144) → Z (144*y+1)) :
    gateBit (12*x-10) = true := by
  have cap : 0 < CoprimeSteps.cap D :=
    Nat.mul_pos (by decide) (Nat.pow_pos (by unfold CoprimeSteps.radius; omega))
  have left : ¬ Z (2*x-1) := h.avoid _ ⟨1,0,rfl,by unfold rangeLimit; omega⟩
  have four (m : Nat) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) :
      Z (6*m*x-4) := by
    have reach : Reach x (m*x) 6 := by
      rcases hm with rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,0,rfl,by decide⟩
      · exact ⟨1,0,rfl,by decide⟩
      · exact ⟨0,1,rfl,by decide⟩
      · exact ⟨2,0,rfl,by decide⟩
      · exact ⟨1,1,rfl,by decide⟩
    have inside := Absent.next (m := 6) (n := CoprimeSteps.cap D*144) h reach
    have small : Avoid (m*x) 144 := fun y r => inside.avoid y (r.weaken (by omega))
    have le := Nat.le_mul_of_pos_left x (by omega : 0 < m)
    rw [Nat.mul_assoc]
    exact small.four (by omega) (right _ (by omega) inside)
  rw [gateBit_iff,show 3*(12*x-10)+16 = 36*x-14 by omega,
    show 2*(12*x-10)+11 = 24*x-9 by omega,
    show 3*(12*x-10)+17 = 36*x-13 by omega]
  exact sparks hx left four

theorem Absent.force (h : Absent D δ x (CoprimeSteps.cap D*144)) (hx : 0 < x)
    (big : 10*D+238 < 3^k) (small : 3^k ≤ 3*(10*D+238))
    {t : Nat} (ht : 0 < t) (hl : t ≤ D)
    (eq : D*δ+5*t = 5*(13001*3^k-20)+2) : Z (144*x+1) := by
  let R := 39003*3^k
  have pos : 0 < R := by unfold R; omega
  have le : R ≤ CoprimeSteps.radius D := by unfold R CoprimeSteps.radius; omega
  obtain ⟨a,b,ha,hb,_,lim⟩ := Aligned.balanced pos
  have cap : 2^a*3^b ≤ CoprimeSteps.cap D := by
    rw [CoprimeSteps.cap,Nat.pow_two]
    exact Nat.le_trans lim (Nat.mul_le_mul_left _ (Nat.mul_le_mul le le))
  have reach (i j : Nat) (hi : i ≤ a) (hj : j ≤ b) :
      Reach x (144*place x i j) (CoprimeSteps.cap D*144) := by
    have step : Reach x (place x i j) (CoprimeSteps.cap D) :=
      ⟨i,j,rfl,Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)) cap⟩
    exact step.trans ⟨4,2,rfl,by decide⟩
  have low : OffsetGrid.weight 2 3 (2^a*3^b*(144*x)) ≤ R-1 := by
    by_cases yes : OffsetGrid.weight 2 3 (2^a*3^b*(144*x)) ≤ R-1
    · exact yes
    have high : 39003*3^k ≤ OffsetGrid.weight 2 3 (144*place x a b) := by
      rw [show 144*place x a b = 2^a*3^b*(144*x) by unfold place; ac_rfl]
      unfold R at yes
      omega
    have kb : k ≤ b := by
      by_cases ok : k ≤ b
      · exact ok
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
      unfold R at hb
      omega
    have dvd : 3^k ∣ 144*place x a b := Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ kb) _) _) _
    obtain ⟨lt,hit⟩ := earlier big ht hl eq dvd high
    exact False.elim ((h _ (reach a b (by omega) (by omega))).2 lt hit)
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (a := a) (b := b)
    (by omega) (by omega) low
  rw [show 144*x*(2^i*3^j) = 144*place x i j by unfold place; ac_rfl] at z
  have inside : 2^i*3^j ≤ CoprimeSteps.cap D := Nat.le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)) cap
  apply h.avoid.down hx inside
  apply Classical.byContradiction
  intro no
  have pos := GrowthSquare.pos hx i j
  have quiet := GrowthLadder23.Quiet.left (by omega) (by omega) ⟨h.avoid _ (reach i j hi hj),no⟩
  exact Tracks.sub_u_ne (by decide) (by omega) z quiet.2

def Signal (D δ n : Nat) := Z (D*n-1) ∨ (δ < n ∧ Z (D*(n-δ)-1))

instance : DecidablePred (Signal D δ) := fun _ => by unfold Signal; infer_instance

/-- One common displacement works for every missing gate. The translated
alternative can only use a positive index. -/
theorem finite_alternative (hd : ¬ 5 ∣ D) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ ∀ n, 2 ≤ D*n →
      gateBit (12*(D*n)-10) = true ∨
      ∃ i j, 2^i*3^j ≤ rangeLimit D ∧ Signal D δ (2^i*3^j*n) := by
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
  refine ⟨δ,limit,unit,?_⟩
  intro n large
  by_cases found : ∃ i j, 2^i*3^j ≤ rangeLimit D ∧ Signal D δ (2^i*3^j*n)
  · exact .inr found
  have h : Absent D δ (D*n) (rangeLimit D) := by
    rintro _ ⟨i,j,rfl,le⟩
    rw [place,Nat.mul_left_comm (2^i*3^j)]
    refine ⟨fun z => found ⟨i,j,le,.inl z⟩,?_⟩
    intro lt z
    rw [← Nat.mul_sub] at z
    exact found ⟨i,j,le,.inr ⟨Nat.lt_of_mul_lt_mul_left lt,z⟩⟩
  exact .inl (h.gates large (fun _ hx a => a.force hx big small ht hl eq))

/-- A successful search at one index needs no information from the
other indices of a run. -/
def Seen (D δ n : Nat) := ∃ i j, 2^i*3^j ≤ rangeLimit D ∧ Signal D δ (2^i*3^j*n)

/-- If every sufficiently late interval contains an index missed by
the list, a common settling bound follows. -/
theorem uniform_of_misses {A L : Nat} (hd : 0 < D)
    (rule : ∀ n, 2 ≤ D*n → gateBit (12*(D*n)-10) = true ∨ Seen D δ n)
    (miss : ∀ a, A ≤ a → ∃ j, j ≤ L ∧ ¬ Seen D δ (a+j)) :
    PaperBound 2 3 (12*(12*D*(A+L+2))+749) := by
  apply bound_of_gates
  intro b
  have quotient : 0 ≤ b/(12*D) := Nat.zero_le _
  let a := b/(12*D)+A+2
  obtain ⟨j,le,no⟩ := miss a (by unfold a; omega)
  have lo : 2 ≤ D*(a+j) := Nat.le_trans (by unfold a; omega : 2 ≤ a+j)
    (Nat.le_mul_of_pos_left _ hd)
  have pos : 0 < 12*D := by omega
  have rem := Nat.mod_lt b pos
  have div := Nat.div_add_mod b (12*D)
  have eq : 12*(D*(a+j)) = (12*D)*(b/(12*D))+(12*D)*(A+j+2) := by
    unfold a
    rw [← Nat.mul_assoc 12,← Nat.mul_add]
    congr 1
    omega
  have min := Nat.mul_le_mul_left (12*D) (by omega : 2 ≤ A+j+2)
  have max := Nat.mul_le_mul_left (12*D) (by omega : A+j+2 ≤ A+L+2)
  exact ⟨_,by omega,by omega,(rule _ lo).resolve_right no⟩

/-- Uniform failure would entail arbitrarily long runs of successful
searches arbitrarily far out. The same displacement works throughout. -/
theorem arbitrary_runs (hd : ¬ 5 ∣ D) (fail : ¬ ∃ c, PaperBound 2 3 c) :
    ∃ δ, δ ≤ 48363720 ∧ ¬ 5 ∣ δ ∧ ∀ A L, ∃ a, A ≤ a ∧
      ∀ j, j ≤ L → Seen D δ (a+j) := by
  obtain ⟨δ,small,unit,rule⟩ := finite_alternative hd
  refine ⟨δ,small,unit,?_⟩
  intro A L
  apply Classical.byContradiction
  intro no
  apply fail
  refine ⟨_,uniform_of_misses (A := A) (L := L) (by omega : 0 < D) rule ?_⟩
  intro a ha
  apply Classical.byContradiction
  intro none
  exact no ⟨a,ha,fun j hj => Classical.byContradiction fun miss => none ⟨j,hj,miss⟩⟩

end IMark.Long.Neighbours23.Reverse
