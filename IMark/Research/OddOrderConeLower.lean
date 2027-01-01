import IMark.Research.OddOrderConeSmall

/-!
# Comparing the layers immediately below the common power

At unit indices the layer of even order j agrees with order zero.
Before the first subtraction this uses the initial-heap argument.
Later, even indices are nonzero and odd indices see no zero third.
-/

namespace IMark.Long.OddOrder.Cone
open ThirdLayers
variable {A u v x y n j : Nat}

/-- Normalize the subtraction and halving arguments, leaving just
the third expressed in the original scale. -/
theorem scaled (hu : 0<u) (hv : 0<v) (hn : 0<n) (odd : A%2=1) :
    value (A*u) (A*v) (A*n) = 0 ↔
      (u ≤ n → value (A*u) (A*v) (A*(n-u)) ≠ 0) ∧
      (v ≤ n → value (A*u) (A*v) (A*(n-v)) ≠ 0) ∧
      (2 ∣ n → value (A*u) (A*v) (A*(n/2)) ≠ 0) ∧
      (3 ∣ A*n → value (A*u) (A*v) (A*n/3) ≠ 0) := by
  have p : 0<A := by omega
  have half : 2 ∣ A*n ↔ 2 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,odd];omega
  rw [direct (Nat.mul_pos p hu) (Nat.mul_pos p hv) (Nat.mul_pos p hn),
    Nat.mul_le_mul_left_iff p,Nat.mul_le_mul_left_iff p,← Nat.mul_sub_left_distrib,
    ← Nat.mul_sub_left_distrib,half]
  by_cases e : 2 ∣ n
  · rw [Nat.mul_div_assoc _ e]
  simp [e]

theorem larger (g : ThirdTail.Cone u v) (j : Nat) : ThirdTail.Cone (3^j*u) (3^j*v) := by
  have hp : 0<3^j := Nat.pow_pos (by decide)
  refine ⟨Nat.mul_pos hp g.pos,?_,?_,?_,Nat.dvd_mul_left_of_dvd g.left _,
    Nat.dvd_mul_left_of_dvd g.right _⟩
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ g.ratio
  · rw [Nat.mul_mod,ThirdLayers.pow_odd,g.odd]
  rw [Nat.mul_mod,Nat.mul_mod (3^j) u,g.same]

private theorem previous (g : ThirdTail.Cone u v) (even : 2 ∣ j)
    (unit : ¬3 ∣ n) (o : ¬2 ∣ n) (d : 3 ∣ 3^j*n) :
    value (3^j*u) (3^j*v) (3^j*n/3) ≠ 0 := by
  cases j with
  | zero => simp [unit] at d
  | succ j =>
    have h := (ExactThird.layers (j:=j) (larger g (j+1))
      (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)).2 (by omega)
    apply (h _ (exact_mul unit (j:=j+1)).third.2).1
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<3),
      Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,ThirdLayers.pow_odd]
    omega

theorem lower (g : ThirdTail.Cone u v) (even : 2 ∣ j) (unit : ¬3 ∣ n) :
    value (3^j*u) (3^j*v) (3^j*n)=0 ↔ value u v n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have pos : 0<n := by omega
    by_cases early : n<u
    · exact initial g.lt pos early even
    have hp : 0<3^j := Nat.pow_pos (by decide)
    have left := g.left
    have right := g.right
    have a := g.pos
    have b := g.lt
    by_cases e : 2 ∣ n
    · have small := ThirdTail.even g unit e
      have du : 3^(j+1) ∣ 3^j*u := by rw [Nat.pow_succ];exact Nat.mul_dvd_mul_left _ left
      have dv : 3^(j+1) ∣ 3^j*v := by rw [Nat.pow_succ];exact Nat.mul_dvd_mul_left _ right
      have big := ((ExactThird.layers (larger g j) du dv).1 even _ (exact_mul unit)).1
        (Nat.dvd_mul_left_of_dvd e (3^j))
      have le := Nat.mul_le_mul_left (3^j) (show u≤n by omega)
      exact iff_of_false (fun z => Nat.not_lt_of_ge le (big z).1)
        (fun z => early (small z).1)
    have l (le : u≤n) := ih (n-u) (by omega) (by omega)
    have r (le : v≤n) := ih (n-v) (by omega) (by omega)
    have no := previous g even unit e
    rw [scaled a (by omega) pos (ThirdLayers.pow_odd j),direct a (by omega) pos]
    clear ih
    grind only

end IMark.Long.OddOrder.Cone
