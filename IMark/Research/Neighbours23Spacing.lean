import IMark.Research.Neighbours23LeftAffine
import IMark.Research.Neighbours23Affine
import IMark.Research.FiniteSpacing

/-!
# Bounded shifts of finite multiplier covers

A bounded displacement and a bounded choice of integer dilations
give bounded gaps on arbitrarily long stretches. The bound need
not work on the whole half-line. Each desired progression length
then has a fixed difference with the same property for its starts.
-/

namespace IMark.Long.ShiftCover

open PebbleScale

variable {P Q : Nat → Prop} {B W L d : Nat}

/-- A witness within a fixed distance on either side. -/
def Near (P : Nat → Prop) (W n : Nat) : Prop :=
  ∃ y, n ≤ y+W ∧ y ≤ n+W ∧ P y

private theorem stretch_image (hd : 0 < d)
    (h : Stretches (fun n => Near P W (d*n)) L) :
    Stretches P (d*(L+1)+2*W) := by
  intro H N
  obtain ⟨n,large,hits⟩ := h (H+1) (N+W)
  have pos := Nat.le_mul_of_pos_left n hd
  refine ⟨d*n-W,by omega,?_⟩
  intro j hj
  have sm := Nat.div_le_self j d
  obtain ⟨a,lo,hi,y,left,right,hit⟩ := hits (j/d+1) (by omega)
  have low := Nat.mul_le_mul_left d lo
  have up := Nat.mul_le_mul_left d hi
  rw [Nat.mul_add,Nat.mul_succ] at low
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_succ] at up
  have rem := Nat.mod_lt j hd
  have eq := Nat.div_add_mod j d
  rw [Nat.mul_succ]
  exact ⟨y,by omega,by omega,hit⟩

/-- Drop the final multiplier on a subinterval if it cannot supply
the desired stretches on its own. -/
private theorem finite_images
    (h : Stretches (fun n => ∃ d, 0 < d ∧ d ≤ B ∧ Near P W (d*n)) L) :
    ∃ E, Stretches P E := by
  induction B generalizing L with
  | zero =>
    obtain ⟨_,_,s⟩ := h 1 0
    obtain ⟨_,_,_,d,lo,hi,_⟩ := s 0 (by decide)
    omega
  | succ B ih =>
    by_cases yes : Stretches (fun n => Near P W ((B+1)*n)) L
    · exact ⟨_,stretch_image (Nat.succ_pos _) yes⟩
    unfold Stretches at yes
    obtain ⟨H,no⟩ := Classical.not_forall.mp yes
    obtain ⟨N,no⟩ := Classical.not_forall.mp no
    apply ih (L := H+L)
    intro len low
    obtain ⟨n,hn,s⟩ := h (len+H) (low+N)
    refine ⟨n,by omega,?_⟩
    intro j hj
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨n+j,by omega,?_⟩
    intro i hi
    obtain ⟨k,lo,up,d,pos,cap,hit⟩ := s (j+i) (by omega)
    have eq : d = B+1 := by
      apply Classical.byContradiction
      intro diff
      exact miss ⟨k,by omega,by omega,d,pos,by omega,hit⟩
    exact ⟨k,by omega,by omega,eq ▸ hit⟩

/-- The multiplier may vary at every index. -/
theorem Cover.stretches (h : Cover Q B) (near : ∀ n, 0 < n → Q n → Near P W n) :
    ∃ E, Stretches P E := by
  apply finite_images (B := B) (W := W) (L := 0)
  intro H N
  refine ⟨N+1,by omega,?_⟩
  intro j _
  obtain ⟨i,k,le,q⟩ := h (N+1+j) (by omega)
  have hd : 0 < 2^i*3^k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact ⟨_,Nat.le_refl _,Nat.le_refl _,_,hd,le,near _ (Nat.mul_pos hd (by omega)) q⟩

/-- Every requested length admits one fixed positive difference
with a piecewise syndetic set of starts. -/
theorem Cover.progressions (h : Cover Q B) (near : ∀ n, 0 < n → Q n → Near P W n)
    (hl : 0 < L) :
    ∃ d E, 0 < d ∧ Stretches (fun x => ∀ i, i < L → P (x+i*d)) E := by
  obtain ⟨_,s⟩ := h.stretches near
  exact Spacing.fixed_difference s hl

end IMark.Long.ShiftCover

namespace IMark.Long.Neighbours23

open PebbleScale

variable {D c r L : Nat}

/-- For each length, the common difference is fixed throughout the
arbitrarily long stretches of starting positions. -/
def Repeated (P : Nat → Prop) : Prop := ∀ L, 0 < L →
  ∃ d E, 0 < d ∧ Stretches (fun x => ∀ i, i < L → P (x+i*d)) E

theorem Pressure.right_repeated (hd : ¬ 5 ∣ D) :
    Repeated (fun n => Z (D*n+1)) := by
  obtain ⟨δ,h⟩ := affine_cover hd
  intro L hl
  apply h.progressions (P := fun n => Z (D*n+1)) (W := δ) _ hl
  intro n _ hit
  rcases hit with z|⟨_,z⟩
  · exact ⟨n,by omega,by omega,z⟩
  exact ⟨n-δ,by omega,by omega,z⟩

theorem Pressure.right_repeated_uniform (hc : PaperBound 2 3 c) (hd : 0 < D) :
    Repeated (fun n => Z (D*n+1)) := by
  let r := (c-3)/5+2
  have cover : ShiftCover.Cover (fun n => Z (D*n+1)) (Pressure.cap r) := by
    intro x hx
    obtain ⟨i,j,le,z⟩ := right_cover hc (by unfold r; omega : c < (r-1)*5+3)
      (D*x) (Nat.mul_pos hd hx)
    exact ⟨i,j,le,by change Z (D*(2^i*3^j*x)+1); rw [Nat.mul_left_comm D]; exact z⟩
  intro L hl
  exact cover.progressions (W := 0) (fun n _ z => ⟨n,by omega,by omega,z⟩) hl

theorem Reverse.left_repeated (hd : ¬ 5 ∣ D) (pos : 1 < D*r) (seed : Z (D*r-1)) :
    Repeated (fun n => Z (D*n-1)) := by
  obtain ⟨δ,h⟩ := three_cover hd pos seed
  intro L hl
  apply h.progressions (P := fun n => Z (D*n-1)) (W := r+δ) _ hl
  intro n _ hit
  rcases hit with (z|z)|⟨_,z⟩
  · exact ⟨n,by omega,by omega,z⟩
  · exact ⟨n+r,by omega,by omega,z⟩
  exact ⟨n-δ,by omega,by omega,z⟩

theorem Reverse.left_repeated_uniform (hc : PaperBound 2 3 c)
    (pos : 1 < D*r) (seed : Z (D*r-1)) :
    Repeated (fun n => Z (D*n-1)) := by
  intro L hl
  apply (left_pair_cover hc pos seed).progressions (P := fun n => Z (D*n-1)) (W := r) _ hl
  intro n _ hit
  rcases hit with z|z
  · exact ⟨n,by omega,by omega,z⟩
  exact ⟨n+r,by omega,by omega,z⟩

end IMark.Long.Neighbours23
