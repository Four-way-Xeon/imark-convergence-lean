import IMark.Research.PulseAfterCheck
import IMark.Research.SparseGenerate

/-!
# Consequences of a close pair on the first ternary interval

Both hits contribute permanent labels. Their indices (x+1)/10
and (y+1)/10 differ by at most 16, so they cannot both be divisible
by 27. At least one primitive label exceeds L/90.
-/

namespace IMark.Long.Pulse.After

open SparseWaves.RayCode23
open Sparse (Line)

variable {L x y r s : Nat} {S : Nat → Prop}

private def rows : List Line :=
  (sparse% 2 3 from 400020 length 12 seeds 0,0).1

private def point := Sparse.get rows 0

private theorem start : value 2 3 200010 = 0 := by
  have known : Sparse.Known 2 3 point :=
    Sparse.checked_sound (ls := rows) (by decide) (by decide) (by decide +kernel) 0
  have checked : point.start ≤ 200010 ∧ 200010-point.start < point.size ∧
      point.bits.testBit (200010-point.start) = true := by decide +kernel
  have h := (known _ checked.2.1).mp checked.2.2
  rwa [Nat.add_sub_cancel' checked.1] at h

theorem lower (h : Sparse.LastFive 2 3 L) : 200010 ≤ L :=
  Nat.le_of_not_gt fun small => h.2.2 200010 small (by decide) start

theorem Label.large (p : Label x r) (lo : L < x) (off : ¬ 270 ∣ x+1) :
    L < 90*r := by
  obtain ⟨_,j,eq⟩ := p
  have le : j ≤ 2 := by
    apply Classical.byContradiction
    intro high
    obtain ⟨t,et⟩ := Nat.pow_dvd_pow 3 (show 3 ≤ j by omega)
    rw [eq,et,show 3^3 = 27 by decide,Nat.mul_assoc,Nat.mul_left_comm t] at off
    omega
  have bound := Nat.mul_le_mul_right (10*r) (Nat.pow_le_pow_right (by decide : 0 < 3) le)
  rw [show 3^2 = 9 by decide] at bound
  omega

theorem Pair.labels (pair : Pair L) (h : Clear L) (p : Represents S (value 2 3)) :
    ∃ x y r s, L < x ∧ x < y ∧ y < 3*L ∧ y ≤ x+160 ∧
      Hit x ∧ Hit y ∧ Label x r ∧ Label y s ∧ S r ∧ S s ∧ r ≠ s ∧
      (L < 90*r ∨ L < 90*s) := by
  obtain ⟨a,b,lo,lt,hi,gap,ha,hb⟩ := pair
  obtain ⟨r,hr⟩ := ha.label
  obtain ⟨s,hs⟩ := hb.label
  refine ⟨a,b,r,s,lo,lt,hi,gap,ha,hb,hr,hs,hr.member p h lo ha,hs.member p h (by omega) hb,
    hr.separate hs lt (by omega),?_⟩
  by_cases d : 270 ∣ a+1
  · exact .inr (hs.large (by omega) (by omega))
  exact .inl (hr.large lo d)

theorem Pair.spectrum (pair : Pair L) (h : Clear L) (p : Represents S (value 2 3)) :
    ∃ r s i j, S r ∧ S s ∧ r ≠ s ∧ L < 10*(3^i*r) ∧ 10*(3^j*s) ≤ 3*L ∧
      3^i*r < 3^j*s ∧ 3^j*s ≤ 3^i*r+16 ∧ (L < 90*r ∨ L < 90*s) := by
  obtain ⟨_,_,r,s,lo,lt,hi,gap,_,_,⟨_,i,ei⟩,⟨_,j,ej⟩,hr,hs,ne,large⟩ :=
    pair.labels h p
  rw [Nat.mul_left_comm] at ei ej
  exact ⟨r,s,i,j,hr,hs,ne,by omega,by omega,by omega,by omega,large⟩

end IMark.Long.Pulse.After
