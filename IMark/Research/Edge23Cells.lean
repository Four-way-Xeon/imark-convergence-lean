import IMark.Research.Edge23Clause
import IMark.Research.RankWeightCost
import IMark.Research.Tracks

/-!
# Quotient coordinates at a one-sided boundary

For a centre n the column t means n−t. Every quotient is exact.
A short smooth factor and a short backward displacement would give
a cheap path from a zero to n−5. Such a zero is excluded by the
assumed lower bound on the weight of n−5.
-/

namespace IMark.Long.Edge23

open Tracks OffsetGrid

abbrev Z (n : Nat) := value 2 3 n = 0
abbrev W (n : Nat) := weight 2 3 (n-5)
def Hit (n i j t : Nat) : Prop := d i j ∣ n-t ∧ Z ((n-t)/d i j)

instance (n i j t : Nat) : Decidable (Hit n i j t) := by unfold Hit; infer_instance

variable {n i j t m v r : Nat}

theorem denom_pos (i j : Nat) : 0 < d i j :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem half_scale (i j : Nat) : d (i+1) j = d i j*2 := by
  unfold d
  rw [Nat.pow_succ,Nat.mul_right_comm]

private theorem third_scale (i j : Nat) : d i (j+1) = d i j*3 := by
  unfold d
  rw [Nat.pow_succ,Nat.mul_assoc]

private theorem offset (large : t ≤ n) : n%v = t%v ↔ v ∣ n-t := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp h
    have h₁ := Nat.dvd_mul_left v b
    have h₂ := Nat.dvd_mul_left v a
    rw [show n-t = b*v-a*v by omega]
    exact Nat.dvd_sub h₁ h₂
  rintro ⟨a,e⟩
  rw [Nat.mul_comm] at e
  exact Nat.mod_eq_mod_iff.mpr ⟨0,a,by rw [Nat.zero_mul];omega⟩

theorem Hit.clock (h : Hit n i j t) (large : t ≤ n) :
    n%2^i = t%2^i ∧ n%3^j = t%3^j :=
  ⟨(offset large).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) h.1),
   (offset large).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) h.1)⟩

private theorem shift (e : d i j*m = n-t) (a : t+r*d i j ≤ n) :
    Hit n i j (t+r*d i j) ↔ Z (m-r) := by
  have he : n-(t+r*d i j) = d i j*(m-r) := by
    rw [Nat.mul_sub,Nat.mul_comm _ r]; omega
  rw [Hit,he,Nat.mul_div_cancel_left _ (denom_pos i j)]
  exact and_iff_right (Nat.dvd_mul_right _ _)

private theorem scale {i' j' : Nat} (e : d i j*m = n-t)
    (h : d i' j' = d i j*v) :
    Hit n i' j' t ↔ v ∣ m ∧ Z (m/v) := by
  rw [Hit,h,← e,Nat.mul_dvd_mul_iff_left (denom_pos i j),
    ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (denom_pos i j)]

theorem rule (big : t+3*d i j ≤ n) (a₀ : n%2^i = t%2^i) (b₀ : n%3^j = t%3^j) :
    Hit n i j t ∨ Hit n i j (t+2*d i j) ∨ Hit n i j (t+3*d i j) ∨
    Hit n (i+1) j t ∨ Hit n i (j+1) t := by
  have cop := ((by decide : Nat.Coprime 2 3).pow_left i).pow_right j
  have hd : d i j ∣ n-t :=
    cop.mul_dvd_of_dvd_of_dvd ((offset (by omega)).mp a₀) ((offset (by omega)).mp b₀)
  let m := (n-t)/d i j
  have eq : d i j*m = n-t := Nat.mul_div_cancel' hd
  have hm : 3 ≤ m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm _ 3,eq];omega) (denom_pos i j)
  rw [shift eq (show t+2*d i j ≤ n by omega),shift eq big,scale eq (half_scale i j),
    scale eq (third_scale i j)]
  by_cases z : Z m
  · exact .inl ⟨hd,z⟩
  by_cases z₂ : Z (m-2)
  · exact .inr (.inl z₂)
  by_cases z₃ : Z (m-3)
  · exact .inr (.inr (.inl z₃))
  exact .inr (.inr (.inr (gate_cases (gate_of_ne (by decide) (by decide) hm z z₃ z₂))))

theorem Hit.no_sub (h : Hit n i j t) (big : t+r*d i j ≤ n) (hr : r = 2 ∨ r = 3) :
    ¬ Hit n i j (t+r*d i j) := by
  have eq := Nat.mul_div_cancel' h.1
  have le : r ≤ (n-t)/d i j := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm _ r,eq];omega) (denom_pos i j)
  rw [shift eq big]
  rcases hr with rfl|rfl
  · exact sub_u_ne (by decide) le h.2
  exact sub_v_ne (by decide) le h.2

private theorem Hit.no_factor {i' j' : Nat} (h : Hit n i j t) (big : t < n)
    (e : d i' j' = d i j*v) (hv : v = 2 ∨ v = 3) : ¬ Hit n i' j' t := by
  have eq := Nat.mul_div_cancel' h.1
  rw [scale eq e]
  rintro ⟨⟨x,hx⟩,hz⟩
  have pos : 0 < x := by
    by_cases h0 : x = 0
    · rw [h0,Nat.mul_zero] at hx
      rw [hx,Nat.mul_zero] at eq
      omega
    omega
  rw [hx,Nat.mul_div_cancel_left _ (by omega : 0 < v)] at hz
  apply quotient_ne hv pos _ hz
  rw [← hx]
  exact h.2

theorem Hit.no_half (h : Hit n i j t) (big : t < n) : ¬ Hit n (i+1) j t :=
  h.no_factor big (half_scale i j) (by decide)

theorem Hit.no_third (h : Hit n i j t) (big : t < n) : ¬ Hit n i (j+1) t :=
  h.no_factor big (third_scale i j) (by decide)

theorem cost (big : t ≤ n) (hw : 36 ≤ W n) (pos : 0 < t) (five : t%5 = 0)
    (low : d i j+2^i+2*(t/5) < 76) : ¬ Hit n i j t := by
  intro h
  have eq : 2^i*(3^j*((n-t)/d i j)) + (t/5-1)*5 = n-5 := by
    rw [← Nat.mul_assoc,show 2^i*3^j = d i j by rfl,Nat.mul_div_cancel' h.1]
    omega
  have cut := factor_cost (by decide) (by decide) rfl h.2 (Factor.one.two.pow i) eq
  rw [Nat.mul_one, Nat.mul_succ] at cut
  unfold W at hw
  unfold d at low
  omega

end IMark.Long.Edge23
