import IMark.Research.EvenAlignedLift

/-!
# The two even scales

If 4 divides A, choose two odd classes which differ by u/2
modulo A. Their forced even descendants contain a pair of losses
at distance u or v. If A is twice an odd number, the odd class
A/2 instead forces blocks of wins on multiples of 2A. Intersect
such blocks for the heap, its half and its third to get a conflict.
-/

namespace IMark.Long.EvenAligned

open Tracks

variable {u v A h d c n q : Nat}

private theorem lifts (pos : 0 < A) (e : n%(2*A) = q%(2*A)) :
    n%(4*A) = q%(4*A) ∨ n%(4*A) = (q+2*A)%(4*A) := by
  have split (m : Nat) : m%(4*A) = m%(2*A) ∨ m%(4*A) = m%(2*A)+2*A := by
    have small := Nat.mod_lt m (by omega : 0 < 4*A)
    have lt : m%(4*A)/(2*A) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have eq := Nat.mod_add_div (m%(4*A)) (2*A)
    rw [Nat.mod_mod_of_dvd _ (show 2*A ∣ 4*A from ⟨2,by omega⟩)] at eq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ lt) with z|z
    · left
      simpa [z] using eq.symm
    right
    simpa [z] using eq.symm
  have := split n
  have := split q
  by_cases eq : n%(4*A) = q%(4*A)
  · exact .inl eq
  right
  rw [← Nat.mod_add_mod]
  rcases (show n%(4*A) = q%(4*A)+2*A ∨ q%(4*A) = n%(4*A)+2*A by omega) with a | a
  · rw [← a,Nat.mod_mod]
  rw [a,Nat.add_assoc,show 2*A+2*A=4*A by omega,Nat.add_mod_right,Nat.mod_mod]

private def Frequent (P : Nat → Prop) :=
  ∀ L, Near (fun b => ∀ n, b ≤ n → n ≤ b+L → P n)

private theorem Frequent.both {P Q : Nat → Prop} (p : Frequent P) (q : Frequent Q) :
    Frequent (fun n => P n ∧ Q n) := by
  intro L
  obtain ⟨B,hit⟩ := q L
  obtain ⟨C,first⟩ := p (B+L)
  refine ⟨C+B,fun a => ?_⟩
  obtain ⟨b,lo,hi,f⟩ := first a
  obtain ⟨t,left,right,g⟩ := hit b
  exact ⟨t,by omega,by omega,fun n l r => ⟨f n (by omega) (by omega),g n l r⟩⟩

private theorem Frequent.quotient {P : Nat → Prop} {k : Nat}
    (p : Frequent P) (pos : 0 < k) : Frequent (fun n => P (n/k)) := by
  intro L
  apply (p L).scale (D := 0) pos
  intro b f
  refine ⟨k*b,by omega,by omega,?_⟩
  intro n lo hi
  apply f
  · exact (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul,Nat.add_mul,Nat.mul_comm b k]
  have := Nat.le_mul_of_pos_right L pos
  omega

namespace Setup

variable (s : Setup u v A h d c)
include s

/-- The two subtractions land in the two different lifts modulo 4A. -/
private theorem partner (even : 2 ∣ h) (eq : q%(2*A) = (n+u)%(2*A)) :
    q%(4*A) = (n+u)%(4*A) ∨ q%(4*A) = (n+v)%(4*A) := by
  have odd : ¬2 ∣ d := fun e =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) even e s.unit
  have dif := congrArg (2*A * ·) (show d = 1+2*(d/2) by omega)
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc (2*A) 2,show 2*A*2 = 4*A by omega,
    ← s.diff] at dif
  have := s.lt
  rw [show n+v = n+u+2*A+4*A*(d/2) by omega,Nat.add_mul_mod_self_left]
  exact lifts s.size eq

private theorem large_scale (even : 2 ∣ h) (large : 4 ∣ A) : False := by
  have par := Nat.dvd_trans large s.au
  let L := 8*A+v
  obtain ⟨B,second⟩ := s.zones even (by omega : (1+u/2)%2 = 1) L
  obtain ⟨_,first⟩ := s.zones even (by decide : 1%2 = 1) (B+L)
  obtain ⟨a,_,_,r,er,old⟩ := first 0
  obtain ⟨b,lo,hi,t,et,new⟩ := second a
  obtain ⟨m,ml,mh,row⟩ := near_residue b (6*r) (show 0 < 4*A by have := s.size;omega)
  have z := old m (by omega) (by unfold L;omega) row
  have same : t%A = (r+u/2)%A := et.trans (Nat.add_mod_eq_add_mod_right _ er.symm)
  have phase : (6*t)%(2*A) = (m+u)%(2*A) := by
    have half : (3*t)%A = (3*(r+u/2))%A := by
      rw [← Nat.mul_mod_mod, same, Nat.mul_mod_mod]
    have two := mod_small (show 2*A ∣ 4*A from ⟨2,by omega⟩) row
    rw [show 6*t=2*(3*t) by omega,Nat.mul_mod_mul_left,half,← Nat.mul_mod_mul_left,
      show 2*(3*(r+u/2))=6*r+u+2*u by omega,
      drop_add (Nat.mul_dvd_mul_left 2 s.au),Nat.add_mod_eq_add_mod_right _ two]
  have := s.lt
  rcases s.partner even phase with left|right
  · exact add_u_ne s.pos z (new _ (by omega) (by unfold L;omega) left.symm)
  exact add_v_ne (by omega) z (new _ (by omega) (by unfold L;omega) right.symm)

private theorem win_blocks (even : 2 ∣ h) (small : A%4 = 2) :
    Frequent (fun n => 2*A ∣ n → value u v n ≠ 0) := by
  intro L
  apply (s.zones even (by omega : (A/2)%2 = 1) (L+v)).mono
  rintro b ⟨r,er,zone⟩ n lo hi div z
  have phase : (6*r)%(2*A) = (n+u)%(2*A) := by
    have eq : (6*r)%(2*A) = (6*(A/2))%(2*A) := by
      rw [show 6*r=2*(3*r) by omega,show 6*(A/2)=2*(3*(A/2)) by omega,
        Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,← Nat.mul_mod_mod 3 r,er,Nat.mul_mod_mod]
    rw [eq,show 6*(A/2)=A+2*A by omega,Nat.add_mod_right,Nat.add_comm n u,
      drop_add div,s.step,Nat.mod_eq_of_lt (by omega : A < 2*A)]
  have := s.lt
  rcases s.partner even phase with left|right
  · exact add_u_ne s.pos z (zone _ (by omega) (by omega) left.symm)
  exact add_v_ne (by omega) z (zone _ (by omega) (by omega) right.symm)

private theorem small_scale (even : 2 ∣ h) (small : A%4 = 2) : False := by
  have wins := s.win_blocks even small
  have all := wins.both ((wins.quotient (by decide : 0 < 2)).both
    (wins.quotient (by decide : 0 < 3)))
  obtain ⟨_,hit⟩ := all (delay u v c+8*A)
  obtain ⟨b,_,_,block⟩ := hit 0
  obtain ⟨m,lo,hi,phase⟩ := near_residue (b+delay u v c) 0 (show 0 < 4*A by omega)
  rw [Nat.zero_mod] at phase
  have dv : 2*A ∣ 4*A := ⟨2,by omega⟩
  apply (block m (by omega) (by omega)).1 (Nat.dvd_trans dv (Nat.dvd_of_mod_eq_zero phase))
  apply s.force (s.four even) lo
  intro j l r row gate
  have dj : 4*A ∣ j := Nat.dvd_of_mod_eq_zero (row.trans phase)
  obtain ⟨_,half,third⟩ := block j l (by omega)
  rcases gate_cases gate with ⟨_,z⟩|⟨three,z⟩
  · apply half _ z
    obtain ⟨t,et⟩ := dj
    refine ⟨t,?_⟩
    rw [Nat.mul_assoc 4] at et
    rw [Nat.mul_assoc 2]
    omega
  apply third _ z
  apply (s.three s.divides).dvd_of_dvd_mul_left
  rw [show 3*(j/3)=j by omega]
  exact Nat.dvd_trans dv dj

theorem odd_half : ¬2 ∣ h := by
  intro even
  have := s.even
  by_cases large : 4 ∣ A
  · exact s.large_scale even large
  exact s.small_scale even (by omega)

end Setup
end IMark.Long.EvenAligned
