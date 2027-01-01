import IMark.Research.CascadeDefs

/-!
# The half row in a finite descent

The exact projection cost controls the product of the two
prime powers. This gives a direct bound on the distance to a
dyadically projected centre, even after t further divisions by three.
-/

namespace IMark.Long.Cascade

open Mantissa OffsetGrid

theorem clear {u v n B r t m : Nat} (g : Rank.Star u v)
    (none : ¬Back (center u v) n B) (pos : 0 < r)
    (budget : 3^t*(10*r+10) ≤ B) (big : 4*r+4 ≤ m) (here : Near (3^t*m) n (B/2)) :
    ClearHalf u v r m := by
  refine ⟨by omega,?_⟩
  intro x lo hi
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨i,j,z,s,hz,he,hc⟩ := minimum g (n := 5*x) (.inl (Nat.dvd_mul_right 5 x))
  rw [Nat.mul_add,Nat.mul_one] at hc
  have cp : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  rw [← Nat.mul_assoc] at he
  have dv : 5 ∣ z := cp.dvd_of_dvd_mul_left
    ((Nat.dvd_add_left (Nat.dvd_mul_left 5 s)).mp (by rw [he];exact Nat.dvd_mul_right 5 x))
  obtain ⟨y,rfl⟩ := dv
  rw [show 2^i*3^j*(5*y) = 5*(2^i*3^j*y) by ac_rfl] at he
  let d := 2*(2^i*3^j)
  have dsmall : d ≤ 10*r+10 := by
    have h₁ := Nat.le_add_right (2^i*3^j) (2^i)
    have h₂ := Nat.le_add_right (2^i*3^j+2^i) (2*s)
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans h₁ h₂)) (by rw [hc];omega)
  have hsub : s ≤ r := by
    have e := Nat.le_add_left (2*s) (2^i*3^j+2^i)
    rw [hc] at e
    omega
  have prod : d*y = 2*(2^i*3^j*y) := Nat.mul_assoc _ _ _
  have a : 2*(d*y) ≤ 2*m+(10*r+10) := by rw [prod];omega
  have b : 2*m ≤ 2*(d*y)+(10*r+10) := by rw [prod];omega
  have eq : 2^(i+1)*3^(j+t) = 3^t*d := by
    unfold d
    rw [Nat.pow_succ,Nat.pow_add]
    ac_rfl
  apply none
  refine ⟨i+1,j+t,y,by omega,?_,hz,?_⟩
  · rw [eq]
    exact Nat.le_trans (Nat.mul_le_mul_left _ dsmall) budget
  rw [eq,Nat.mul_assoc]
  have bound (s t' : Nat) (h : 2*s ≤ 2*t'+(10*r+10)) :
      3^t*s ≤ 3^t*t'+B/2 := by
    have := Nat.mul_le_mul_left (3^t) h
    rw [Nat.mul_add,Nat.mul_left_comm (3^t) 2 s,Nat.mul_left_comm (3^t) 2 t'] at this
    omega
  have := bound _ _ a
  have := bound _ _ b
  unfold Near at *
  omega

theorem Crowd.of_intervals {P : Nat → Prop} {n k B a h x : Nat}
    (ha : a = 1 ∨ a = 2) (hb : 3^h ≤ B)
    (here : ∀ y, x ≤ y → y ≤ x+200000000000000*k → Near (3^h*y) (a*n) B)
    (hits : ∀ j, j < k → ∃ y, x+200000000000000*j ≤ y ∧
      y ≤ x+200000000000000*j+100000000000000 ∧ P y) : Crowd P n k B := by
  have all (j : Nat) : ∃ y, j < k → x+200000000000000*j ≤ y ∧
      y ≤ x+200000000000000*j+100000000000000 ∧ P y := by
    by_cases ok : j < k
    · obtain ⟨y,h⟩ := hits j ok
      exact ⟨y,fun _ => h⟩
    exact ⟨0,fun h => (ok h).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp all
  refine ⟨a,h,ha,hb,f,?_,?_⟩
  · intro i hi
    have := hf i hi
    exact ⟨this.2.2,here _ (by omega) (by omega)⟩
  intro i j ij hj
  have a₁ := hf i (by omega)
  have a₂ := hf j hj
  omega

end IMark.Long.Cascade
