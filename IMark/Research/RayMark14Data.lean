import IMark.Research.RayMark14Check
import IMark.Research.RayActual14
import IMark.Research.SparseGenerate

/-!
# Persistent odd marks in the first game

If L is the last losing multiple of five, a losing heap x with
residue 3 modulo 10 persists once 3*x+1 exceeds 2*L. The initial
x may itself precede L. Only the first step needs this inequality.
-/

namespace IMark.Long.FirstEvent14.Mark

open Tracks SparseWaves.RayCode14
open Sparse (Line)

variable {L x : Nat} {S : Nat → Prop}

private def rows : List Line :=
  (sparse% 1 4 from 280000 length 12 seeds 0,0).1

private def point := Sparse.get rows 0

private theorem start : value 1 4 140000 = 0 := by
  have known : Sparse.Known 1 4 point :=
    Sparse.checked_sound (ls := rows) (by decide) (by decide) (by decide +kernel) 0
  have checked : point.start ≤ 140000 ∧ 140000-point.start < point.size ∧
      point.bits.testBit (140000-point.start) = true := by decide +kernel
  have h := (known _ checked.2.1).mp checked.2.2
  rwa [Nat.add_sub_cancel' checked.1] at h

theorem lower (h : Sparse.LastFive 1 4 L) : 140000 ≤ L :=
  Nat.le_of_not_gt fun small => h.2.2 140000 small (by decide) start

theorem Hit.next (p : Hit x) (h : Sparse.LastFive 1 4 L)
    (lo : 2*L < 3*x+1) : Hit (3*x+4) := by
  obtain ⟨d,z⟩ := p
  have tr : value 1 4 (3*x) ≠ 0 := fun e => quotient_ne (.inr rfl) (by omega) e z
  have left : value 1 4 (3*x-3) = 0 := by
    apply Classical.byContradiction
    intro no
    have q := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ 3*x+1) (h.2.2 _ (by omega) (by omega))
      (by rwa [show 3*x+1-4=3*x-3 by omega]) (by rwa [Nat.add_sub_cancel])
    rcases gate_cases q with ⟨a,e⟩ | ⟨a,_⟩
    · exact h.2.2 _ (by omega) (by omega) e
    · omega
  have middle : value 1 4 (3*x+2) = 0 := by
    apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨?_,h.2.2 _ (by omega) (by omega),?_⟩
    · rw [show 3*x+2-4=3*x-3+1 by omega]
      exact add_u_ne (by decide) left
    · intro g
      have := gate_dvd g
      omega
  refine ⟨by omega,(real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩⟩
  · rwa [Nat.add_sub_cancel]
  · rw [show 3*x+4-1=3*x+2+1 by omega]
    exact add_u_ne (by decide) middle
  · intro g
    have := gate_dvd g
    omega

theorem Hit.ray (p : Hit x) (h : Sparse.LastFive 1 4 L) (lo : 2*L < 3*x+1)
    (j : Nat) : Hit (3^j*(x+2)-2) := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    have := Nat.le_mul_of_pos_left (x+2) (Nat.pow_pos (n := j) (by decide : 0 < 3))
    rw [Nat.pow_succ',Nat.mul_assoc,
      show 3*(3^j*(x+2))-2=3*(3^j*(x+2)-2)+4 by omega]
    exact ih.next h (by omega)

theorem Hit.member (p : Hit x) (h : Sparse.LastFive 1 4 L)
    (lo : 2*L < 3*x+1) (low : ¬45 ∣ x+2)
    (q : Represents S (value 1 4)) :
    ∃ r, S r ∧ (x+2=5*r ∨ x+2=15*r) ∧ 2*L < 45*r := by
  obtain ⟨⟨m,c⟩,a,w⟩ := q
  have e := (p.ray h lo (a+2)).2
  have big := Nat.le_mul_of_pos_right (3^(a+2)) (by omega : 0 < x+2)
  have := Nat.lt_pow_self (n := a+2) (by decide : 1 < 3)
  have z := (w _ (by omega : a ≤ 3^(a+2)*(x+2)-2)).mp e
  have res := p.1
  by_cases d : 15 ∣ x+2
  · obtain ⟨r,t⟩ := d
    have hr : ¬ 3 ∣ r := by omega
    rw [t,show 3^(a+2)*(15*r)=3^(a+1)*(45*r) by
      rw [Nat.pow_succ,show 45=3*15 by decide]; ac_rfl] at z
    exact ⟨r,(c.read hr _).mp z,.inr t,by omega⟩
  · obtain ⟨r,t⟩ := (show 5 ∣ x+2 by omega)
    have hr : ¬ 3 ∣ r := by omega
    rw [t,show 3^(a+2)*(5*r)=3^a*(45*r) by
      rw [Nat.pow_add,show 45=3^2*5 by decide]; ac_rfl] at z
    exact ⟨r,(c.read hr _).mp z,.inl t,by omega⟩

end IMark.Long.FirstEvent14.Mark
