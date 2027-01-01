import IMark.Research.PulseSparsePhase

/-!
# An unconditional finite hitting theorem on every step prime to five

The probe uses three readings. For every positive x, it suffices to
try bounded powers of two and three times x and one additional
affine index. The latter is always five modulo six. Choosing sources
one modulo six will make the two kinds of witnesses disjoint.
-/

namespace IMark.Long.Pulse.Reach

open Rank GrowthSquare
open SmoothDrop (Seen source cap)
open ScaleChange (offset)

variable {u v D x i j : Nat}

/-- A multiple of six to this power leaves room for the stable tail
of the ordinary pattern after all needed quotient steps. -/
def depth (D : Nat) := (58*D).log2+8
def shift (D : Nat) :=
  if D%5 = 1 then 17 else if D%5 = 2 then 11 else if D%5 = 3 then 29 else 23

def jump (u D : Nat) := (source u/6)*6^depth D
def limit (u D : Nat) := (2*cap u)*6^depth D

theorem shift_info (hd : ¬ 5 ∣ D) :
    11 ≤ shift D ∧ shift D ≤ 29 ∧ shift D%6 = 5 ∧ (D*shift D)%5 = 2 := by
  unfold shift
  split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

private theorem constants (g : Star u v) :
    0 < source u/6 ∧ source u = 6*(source u/6) ∧ source u/6+29 ≤ 2*cap u ∧
    0 < cap u ∧ cap u ≤ 3888 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem powers (g : Star u v) :
    0 < jump u D ∧ jump u D+29 ≤ limit u D ∧ 6 ∣ jump u D := by
  obtain ⟨pos,_,up,_⟩ := constants g
  have pow : 0 < 6^depth D := Nat.pow_pos (by decide)
  have fit := Nat.mul_le_mul_right (6^depth D) up
  rw [Nat.add_mul] at fit
  refine ⟨Nat.mul_pos pos pow,?_,?_⟩
  · unfold jump limit
    omega
  apply Nat.dvd_mul_left_of_dvd
  exact Nat.pow_dvd_pow 6 (show 1 ≤ depth D by unfold depth; omega)

def Several (u D x : Nat) : Prop :=
  ∃ i j, i ≤ depth D+12 ∧ j ≤ depth D+7 ∧ 2^i*3^j ≤ limit u D ∧
    Probe u (D*(2^i*3^j*x))

private theorem found (g : Star u v)
    (w : ∃ k l : Nat, 2^k*3^l ≤ cap u ∧
      SmoothDrop.Pair u (2^k*3^l*(D*place x i j)))
    (hi : i ≤ depth D) (hj : j ≤ depth D) : Several u D x := by
  obtain ⟨k,l,le,pair⟩ := w
  let m := 2^k*3^l*(D*place x i j)
  have hit : Probe u m ∨ Probe u (2*m) := by
    by_cases first : Probe u m
    · exact Or.inl first
    right
    apply Classical.byContradiction
    intro no
    obtain ⟨a,b⟩ := two_misses first no
    exact pair.elim (fun h => a h.1) (fun h => b h.1)
  have capMax := (constants g).2.2.2.2
  have ksmall : k ≤ 11 := by
    have lpos : 0 < 3^l := Nat.pow_pos (by decide)
    have up := Nat.le_mul_of_pos_right (2^k) lpos
    by_cases big : 12 ≤ k
    · have far : 4096 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) big
      omega
    omega
  have lsmall : l ≤ 7 := by
    have kpos : 0 < 2^k := Nat.pow_pos (by decide)
    have up := Nat.le_mul_of_pos_left (3^l) kpos
    by_cases big : 8 ≤ l
    · have far : 6561 ≤ 3^l := Nat.pow_le_pow_right (by decide : 0 < 3) big
      omega
    omega
  have scale : 2^i*3^j ≤ 6^depth D := by
    rw [show 6 = 2*3 by decide,Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hj)
  have prod := Nat.mul_le_mul le scale
  have higher : 2^(k+i)*3^(l+j) = (2^k*3^l)*(2^i*3^j) := by
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  have eq : m = D*(2^(k+i)*3^(l+j)*x) := by
    rw [higher]
    unfold m place
    ac_rfl
  rcases hit with z|z
  · refine ⟨k+i,l+j,by omega,by omega,?_,by rwa [← eq]⟩
    rw [higher,limit,Nat.mul_assoc 2 (cap u)]
    omega
  refine ⟨k+i+1,l+j,by omega,by omega,?_,?_⟩
  · rw [Nat.pow_succ',Nat.mul_assoc,higher,limit,Nat.mul_assoc 2 (cap u)]
    omega
  rw [eq] at z
  rw [Nat.pow_succ',show D*(2*2^(k+i)*3^(l+j)*x) = 2*(D*(2^(k+i)*3^(l+j)*x)) by ac_rfl]
  exact z

private theorem aligned (g : Star u v) (hd : ¬ 5 ∣ D) (hx : 0 < x)
    (none : ¬ Several u D x) :
    Grid.Aligned u v (place (source u*(D*x)) (depth D) (depth D)) (depth D) := by
  refine ⟨?_,?_⟩
  · unfold place
    rw [← Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  intro i j bound z
  rw [GrowthSquare.divide _ (by omega) (by omega)] at z
  have eq (a b : Nat) : place (source u*(D*x)) a b = source u*(D*place x a b) := by
    unfold place
    ac_rfl
  rw [eq] at z
  have hg : u = 1 ∨ u = 2 := by unfold Star at g; omega
  have hv : v = 5-u := by unfold Star at g; omega
  rw [hv] at z
  have base := Nat.mul_pos (by omega : 0 < D) (pos hx (depth D-i) (depth D-j))
  exact none (found g (SmoothDrop.of_anchor hg base z) (by omega) (by omega))

private theorem ordinary (g : Star u v) (hd : ¬ 5 ∣ D) (hx : 0 < x)
    (none : ¬ Several u D x) : Seen u (D*(jump u D*x+shift D)) := by
  have region := aligned g hd hx none
  let k := (58*D).log2+1
  let c := place (source u*(D*x)) (depth D) (depth D)
  let t := 6*(D*shift D)-offset u
  have size : 58*D < 2^k := Nat.lt_log2_self
  obtain ⟨lo,hi,_,res⟩ := shift_info hd
  have l := Nat.mul_le_mul_left D lo
  have r := Nat.mul_le_mul_left D hi
  rw [Nat.mul_comm D 11] at l
  rw [Nat.mul_comm D 29] at r
  have big : 34 ≤ t := by
    have step : 11 ≤ D*shift D := by
      have pos := Nat.le_mul_of_pos_left (shift D) (by omega : 0 < D)
      omega
    unfold t offset
    omega
  have small : t < 3*2^k := by unfold t; omega
  have eqc : 6*(D*(jump u D*x)) = c := by
    unfold c place jump
    rw [← Nat.mul_pow]
    have step := (constants g).2.1
    calc
      _ = 6^depth D*((6*(source u/6))*(D*x)) := by ac_rfl
      _ = _ := by rw [← step]
  have eq : 6*(D*(jump u D*x+shift D))-offset u = c+t := by
    rw [Nat.mul_add D,Nat.mul_add 6,eqc]
    unfold t offset
    omega
  change Grid.Aligned u v c (k+7) at region
  unfold Seen
  rw [eq]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have sub : Grid.Aligned 1 4 c (k+3) := region.restrict (by omega)
    exact (sub.forward14 (m := t) (by omega)).mpr (by unfold t offset; omega)
  change ¬ value 2 3 (c+t) = 0
  intro z
  have := (Grid.forward23 region.dvd region.clear small big).mp z
  unfold t offset at this
  omega

theorem either (g : Star u v) (hd : ¬ 5 ∣ D) (hx : 0 < x) :
    Several u D x ∨ Seen u (D*(jump u D*x+shift D)) := by
  by_cases h : Several u D x
  · exact Or.inl h
  exact Or.inr (ordinary g hd hx h)

theorem hit (g : Star u v) (hd : ¬ 5 ∣ D) (hx : 0 < x) :
    ∃ m, x ≤ m ∧ m ≤ limit u D*x ∧ Probe u (D*m) := by
  rcases either g hd hx with ⟨i,j,_,_,le,seen⟩|tail
  · have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    exact ⟨_,Nat.le_mul_of_pos_left _ pos,Nat.mul_le_mul_right x le,seen⟩
  have b := (powers (D := D) g)
  have le := Nat.mul_le_mul_right x b.2.1
  rw [Nat.add_mul] at le
  have size := (shift_info hd).2.1
  have lower := Nat.le_mul_of_pos_left x b.1
  exact ⟨jump u D*x+shift D,by omega,by omega,Or.inl tail⟩

end IMark.Long.Pulse.Reach
