import IMark.Research.EvenAlignedConflict
import IMark.Research.EvenMixed
import IMark.Research.EvenScaleParity

/-!
# An obstruction for two even subtractions of equal 2-adic order

Let A be positive and even. For odd x and y with 4 dividing x+y,
there is no uniform synchronization bound for the steps Ax and Ay.
The argument uses the genuine odd and even heaps together. No
coprimality assumption or restriction modulo three is needed.

Combining this with the earlier obstructions, the only candidates
among even steps have odd reduced steps equal modulo twelve and
a sum prime to three.
-/

namespace IMark.Long.EvenAligned

variable {A u v x y k c : Nat}

private theorem primitive (pos : 0 < x) (lt : x < y) (scale : 0 < A)
    (even : 2 ∣ A) (odd : x%2 = 1) (four : 4 ∣ x+y)
    (cop : Nat.Coprime x y) (c : Nat) : ¬ PaperBound (A*x) (A*y) c := by
  have pu := Nat.mul_pos scale pos
  have pv := Nat.mul_lt_mul_of_pos_left lt scale
  have eu := Nat.dvd_mul_right_of_dvd even x
  have ev := Nat.dvd_mul_right_of_dvd even y
  by_cases three : 3 ∣ A*x+A*y
  · exact SumSix.even_steps pu pv (by omega) eu c
  intro bound
  let h := (x+y)/2
  let d := (y-x)/2
  have unit : Nat.Coprime h d := by
    have dh := Nat.gcd_dvd_left h d
    have dd := Nat.gcd_dvd_right h d
    have dx : h.gcd d ∣ x := by
      rw [show x=h-d by unfold h d;omega]
      exact Nat.dvd_sub dh dd
    have dy : h.gcd d ∣ y := by
      rw [show y=h+d by unfold h d;omega]
      exact Nat.dvd_add dh dd
    have dv := Nat.dvd_gcd dx dy
    rw [cop.gcd_eq_one] at dv
    exact Nat.eq_one_of_dvd_one dv
  have setup : Setup (A*x) (A*y) A h d c := by
    refine ⟨⟨pu,pv,eu,ev,three⟩,scale,even,?_,?_,?_,unit,bound⟩
    · rw [Nat.mul_comm A x,Nat.mul_mod_mul_right,odd,Nat.one_mul]
    · rw [← Nat.mul_add,show x+y=2*h by unfold h;omega]
      ac_rfl
    rw [← Nat.mul_sub,show y-x=2*d by unfold d;omega]
    ac_rfl
  exact setup.odd_half (by unfold h;omega)

/-- The two reduced steps are odd and opposite modulo four. Their
common factor may have any additional odd divisors. -/
theorem no_bound (pos : 0 < x) (lt : x < y) (scale : 0 < A)
    (even : 2 ∣ A) (odd : x%2 = 1) (four : 4 ∣ x+y) (c : Nat) :
    ¬ PaperBound (A*x) (A*y) c := by
  obtain ⟨g,r,s,hg,cop,ex,ey⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y pos)
  have ro : r%2 = 1 ∧ g%2 = 1 := by
    rw [ex,Nat.mul_mod] at odd
    rcases (show g%2=0 ∨ g%2=1 by omega) with e|e <;> rw [e] at odd <;> omega
  have sum : 4 ∣ r+s := by
    rw [ex,ey,← Nat.add_mul,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod] at four
    rcases (show g%4=1 ∨ g%4=3 by omega) with e|e <;> rw [e] at four <;> omega
  have hr : 0 < r := by omega
  have hs := Nat.lt_of_mul_lt_mul_right (show r*g < s*g by omega)
  rw [ex,ey,Nat.mul_comm r g,Nat.mul_comm s g,← Nat.mul_assoc,← Nat.mul_assoc]
  exact primitive hr hs (Nat.mul_pos scale hg) (Nat.dvd_mul_right_of_dvd even g)
    ro.1 sum cop c

theorem power_two (pos : 0 < x) (lt : x < y) (hk : 0 < k)
    (odd : x%2 = 1) (four : 4 ∣ x+y) (c : Nat) :
    ¬ PaperBound (2^k*x) (2^k*y) c :=
  no_bound pos lt (Nat.pow_pos (by decide)) (Nat.pow_dvd_pow 2 hk) odd four c

/-- Arithmetic restrictions for any uniformly synchronizing pair
of even steps, using the full gcd for the reduction. -/
theorem necessary (pos : 0 < u) (lt : u < v) (eu : 2 ∣ u) (ev : 2 ∣ v)
    (bound : PaperBound u v c) :
    ¬3 ∣ u+v ∧ (u/u.gcd v)%2 = 1 ∧ (v/u.gcd v)%2 = 1 ∧
      (u/u.gcd v)%12 = (v/u.gcd v)%12 := by
  have nd : ¬3 ∣ u+v := fun three => SumSix.even_steps pos lt (by omega) eu c bound
  let g := u.gcd v
  let a := u/g
  let b := v/g
  have size : 0 < g := Nat.gcd_pos_of_pos_left v pos
  have even : 2 ∣ g := Nat.dvd_gcd eu ev
  have ea : g*a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have eb : g*b = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hc : PaperBound (g*a) (g*b) c := by rwa [ea,eb]
  have ha : 0 < a := Nat.pos_of_mul_pos_left (by rwa [ea] : 0 < g*a)
  have hb := Nat.lt_of_mul_lt_mul_left (by rwa [ea,eb] : g*a < g*b)
  have par : (a+b)%2 ≠ 1 := fun e => EvenOrbit.mixed ha hb size even e c hc
  have pair : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd size
  have odd : a%2 = 1 ∧ b%2 = 1 := by
    have : ¬(2 ∣ a ∧ 2 ∣ b) := fun e =>
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) e.1 e.2 pair
    omega
  have three : a%3 = b%3 := Classical.byContradiction fun ne =>
    EvenScaleParity.no_bound ha hb size even odd.1 odd.2 ne c hc
  have four : ¬4 ∣ a+b := fun e => no_bound ha hb size even odd.1 e c hc
  exact ⟨nd,odd.1,odd.2,show a%12=b%12 by omega⟩

end IMark.Long.EvenAligned
