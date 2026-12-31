import IMark.Research.SparseTwelve
import IMark.Research.Thirty

/-!
# The pointwise criterion for multiples of sixty

The bounded rational projection transports ternary interior from
multipliers of 30 to multipliers of 60. Dilation supplies the same
criterion for every divisor of 60 that is itself a multiple of five.
-/

namespace IMark.Long.Train

open Rank IMark.Ternary

variable {u v d : Nat}

theorem sixty_interior (g : Star u v) (pw : Pointwise u v) :
    Interior (fun m => value u v (60*m) = 0) := by
  have dense : IMark.GrowthScale.Interior 3 (fun m => value u v (30*m) = 0) :=
    thirty_interior g pw
  apply dense.rational (N := 9504) (D := 2592) (E := 4536) (by decide)
  intro x hx hit
  obtain ⟨e,y,he,le,hy,lo,hi⟩ := sixty_of_thirty g hx hit
  exact ⟨3,e,y,by decide,by decide,he,le,hy,lo,hi⟩

theorem step60_interior (g : Star u v) (pw : Pointwise u v) (hd : d ∣ 60) :
    Interior (fun m => value u v (d*m) = 0) := by
  obtain ⟨t,dt⟩ := hd
  have ht : 0 < t := by
    by_cases e : t = 0
    · rw [e,Nat.mul_zero] at dt; omega
    omega
  have dense : IMark.GrowthScale.Interior 3 (fun m => value u v (60*m) = 0) :=
    sixty_interior g pw
  apply dense.dilate (Q := fun m => value u v (d*m) = 0) (by decide) ht
  intro x hx
  rwa [← Nat.mul_assoc,← dt]

theorem pointwise_iff_step60 (g : Star u v) (h5 : 5 ∣ d) (hd : d ∣ 60) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ value u v (d*n) = 0 := by
  refine ⟨fun pw => visits_late (step60_interior g pw hd),?_⟩
  intro often
  apply (Stars.pointwise_iff_five g).mpr
  intro N
  obtain ⟨n,hn,p⟩ := often N
  have h := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 60)
  exact ⟨d*n,Nat.le_trans hn (Nat.le_mul_of_pos_left _ h),
    Nat.dvd_trans h5 (Nat.dvd_mul_right _ _),p⟩

theorem pointwise_iff_step60_interior (g : Star u v) (h5 : 5 ∣ d) (hd : d ∣ 60) :
    Pointwise u v ↔ Interior (fun m => value u v (d*m) = 0) :=
  ⟨fun pw => step60_interior g pw hd,
   fun full => (pointwise_iff_step60 g h5 hd).mpr (visits_late full)⟩

theorem pointwise_iff_sixty (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ value u v (60*n) = 0 :=
  pointwise_iff_step60 g (by decide) (by decide)

/-- The two quotient searches can be combined at a triple without
passing through a limit theorem. Only one integer denominator remains. -/
theorem sixty_projection (g : Star u v) {n : Nat} (hn : 24638256 ≤ n) (hp : Triple u v n) :
    ∃ d y, 0 < d ∧ d ≤ 2239488 ∧ value u v (60*y) = 0 ∧
      n/d ≤ y+6 ∧ y ≤ n/d+7 := by
  obtain ⟨r,m,_,hs,lo,hi,_,_,hd,hz⟩ := six_projection g (by omega) hp
  have pos : 0 < scale r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hq : 57033 ≤ n/scale r := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  obtain ⟨i,_,_,up,l,r',⟨y,rfl⟩,hit⟩ := twelve_of_six g (by omega) hd hz
  let e := scale12 i
  have pe : 0 < e := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have top : scale r * (2*e) ≤ 2239488 := Nat.mul_le_mul hs
    (Nat.mul_le_mul_left 2 up)
  rw [← Nat.mul_assoc] at hit
  refine ⟨scale r*(2*e),y,Nat.mul_pos pos (by omega),top,hit,?_,?_⟩ <;>
    rw [← Nat.div_div_eq_div_mul]
  · change 6*m/e ≤ 12*y+20 at l
    have lt := (Nat.div_lt_iff_lt_mul pe).mp (show 6*m/e < 12*y+21 by omega)
    rw [Nat.add_mul, Nat.mul_assoc] at lt
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (show 0 < 2*e by omega)).mpr
    rw [show (y+6).succ = y+7 by omega,Nat.add_mul,Nat.mul_left_comm y]
    omega
  · change 12*y ≤ 6*m/e+21 at r'
    have rhs := Nat.mul_le_mul_right e r'
    rw [Nat.add_mul,Nat.mul_assoc] at rhs
    have quot := Nat.div_mul_le_self (6*m) e
    have high := (Nat.div_lt_iff_lt_mul (show 0 < 2*e by omega)).mp
      (show n/scale r/(2*e) < n/scale r/(2*e)+1 by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_left_comm (n/scale r/(2*e))] at high
    by_cases good : y ≤ n/scale r/(2*e)+7
    · exact good
    have bad := Nat.mul_le_mul_right e (show n/scale r/(2*e)+8 ≤ y by omega)
    rw [Nat.add_mul] at bad
    omega

end IMark.Long.Train
