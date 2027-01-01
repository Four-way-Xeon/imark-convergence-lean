import IMark.Research.FifthStairRates23Sharp

/-!
# Testing any competing rational slope

Even an arbitrary starting cutoff cannot allow a smaller upper
or a larger lower slope. In the admissible direction an explicit
global additive bound suffices. We compare by cross multiplication.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

private theorem comparison {p q r s x y C E : Nat}
    (high : q*y ≤ p*x+C) (low : r*x ≤ s*y+E) :
    r*q*x ≤ p*s*x+(s*C+q*E) := by
  have u := Nat.mul_le_mul_left s high
  have v := Nat.mul_le_mul_left q low
  rw [Nat.mul_add,Nat.mul_left_comm s q,Nat.mul_left_comm s p] at u
  rw [Nat.mul_add,Nat.mul_left_comm q r] at v
  rw [Nat.mul_assoc r q,Nat.mul_assoc p s]
  omega

private theorem compare_late {r s x E : Nat}
    (large : E < x) (test : r*x ≤ s*x+E) : r ≤ s := by
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.mul_le_mul_right x (show s+1 ≤ r from bad)
  rw [Nat.succ_mul] at this
  omega

theorem upper_global (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F)
    {p q : Nat} (order : upNum d*q ≤ p*upDen d) (a : Nat) :
    q*F a ≤ p*a+q*upConstant d := by
  have head := Nat.mul_le_mul_right a order
  have bound := Nat.mul_le_mul_left q ((upper hd hm form).2.1 a)
  have extra := Nat.le_mul_of_pos_left (q*upConstant d) (positive hd).1
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_left_comm q (upNum d),← Nat.mul_assoc (upNum d) q] at bound
  rw [Nat.mul_right_comm p (upDen d),Nat.mul_comm (p*a)] at head
  apply Nat.le_of_mul_le_mul_left _ (positive hd).1
  rw [Nat.mul_add]
  omega

theorem lower_global (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F)
    {p q : Nat} (order : p*downDen d ≤ downNum d*q) (a : Nat) :
    p*a ≤ q*F a := by
  have head := Nat.mul_le_mul_right a order
  have exactBound := (spec hd hm form a).2.1.1
  have bound := Nat.mul_le_mul_left q (by omega : downNum d*a ≤ downDen d*F a)
  rw [Nat.mul_left_comm q (downNum d),← Nat.mul_assoc,Nat.mul_left_comm q (downDen d)] at bound
  rw [Nat.mul_right_comm p (downDen d),Nat.mul_comm (p*a)] at head
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans head bound) (positive hd).2

theorem upper_test (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) (p q : Nat) :
    (∃ N z, ∀ a, N ≤ a → q*F a ≤ p*a+z) ↔ upNum d*q ≤ p*upDen d := by
  constructor
  · rintro ⟨N,z,all⟩
    obtain ⟨a,le,high⟩ := (upper hd hm form).2.2 (N+upDen d*z+q*upConstant d+1)
    exact compare_late (by omega) (comparison (all a (by omega)) high)
  exact fun order => ⟨0,q*upConstant d,fun a _ => upper_global hd hm form order a⟩

theorem lower_test (hd : 6 ≤ d) (hm : d%5=1) (form : Formula23 d F) (p q : Nat) :
    (∃ N z, ∀ a, N ≤ a → p*a ≤ q*F a+z) ↔ p*downDen d ≤ downNum d*q := by
  constructor
  · rintro ⟨N,z,all⟩
    obtain ⟨a,le,low⟩ := (lower hd hm form).2.2 (N+q*tailGap d+downDen d*z+1)
    exact compare_late (by omega) (comparison low (all a (by omega)))
  exact fun order => ⟨0,0,fun a _ => lower_global hd hm form order a⟩

end IMark.Driven.Fifth.Stair.Second
