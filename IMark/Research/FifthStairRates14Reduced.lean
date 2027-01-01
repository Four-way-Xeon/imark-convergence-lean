import IMark.Research.FifthStairRates14Sharp

/-!
# Reduced upper slope and the exact reduced constant

The common factor of the numerator and denominator is gcd(12,d+4).
It also divides the sharp intercept. Cancelling it preserves precisely
the same set of extremizing starts.
-/

namespace IMark.Driven.Fifth.Stair.First

variable {d : Nat} {F : Nat → Nat}

def factor (d : Nat) := Nat.gcd 12 (d+4)
def num (d : Nat) := p d / factor d
def den (d : Nat) := q d / factor d
def constant (d : Nat) := top d / factor d

theorem factor_pos (d : Nat) : 0 < factor d := Nat.gcd_pos_of_pos_left _ (by decide)

private theorem divides_linear (hd : 6 ≤ d) {t : Nat} (hp : t ∣ p d) (hq : t ∣ q d) :
    t ∣ 2*d-4 := by
  have e : q d*(2*d-4) = 5*p d+(2*d-4) := by
    have eq : q d = 5*(d-1)+1 := by unfold q;omega
    rw [eq,p]
    grind
  have h := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hq (2*d-4))
    (Nat.dvd_mul_left_of_dvd hp 5)
  rwa [e,Nat.add_sub_cancel_left] at h

theorem factor_eq (hd : 6 ≤ d) : Nat.gcd (p d) (q d) = factor d := by
  have quo : q d = 2*(2*d-4)+(d+4) := by unfold q;omega
  have lin : 2*(d+4) = (2*d-4)+12 := by omega
  apply Nat.dvd_antisymm
  · have hp := Nat.gcd_dvd_left (p d) (q d)
    have hq := Nat.gcd_dvd_right (p d) (q d)
    have hv := divides_linear hd hp hq
    have hw : Nat.gcd (p d) (q d) ∣ d+4 := by
      have h := Nat.dvd_sub hq (Nat.dvd_mul_left_of_dvd hv 2)
      rwa [show q d-2*(2*d-4)=d+4 by omega] at h
    have h := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hw 2) hv
    rw [lin,Nat.add_sub_cancel_left] at h
    exact Nat.dvd_gcd h hw
  have ht : factor d ∣ 12 := Nat.gcd_dvd_left _ _
  have hw : factor d ∣ d+4 := Nat.gcd_dvd_right _ _
  have hv := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd hw 2) ht
  rw [lin,Nat.add_sub_cancel] at hv
  have hq : factor d ∣ q d := by
    rw [quo]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hv 2) hw
  exact Nat.dvd_gcd (Nat.dvd_mul_left_of_dvd hv (d-1)) hq

theorem divides (hd : 6 ≤ d) : factor d ∣ p d ∧ factor d ∣ q d ∧ factor d ∣ top d := by
  have hp : factor d ∣ p d := by rw [← factor_eq hd];exact Nat.gcd_dvd_left _ _
  have hq : factor d ∣ q d := by rw [← factor_eq hd];exact Nat.gcd_dvd_right _ _
  have hk : factor d ∣ offset d := Nat.dvd_mul_left_of_dvd (divides_linear hd hp hq) d
  exact ⟨hp,hq,Nat.dvd_sub
    (Nat.dvd_add hk (Nat.dvd_mul_right_of_dvd (Nat.dvd_add hp hq) (6*d+5)))
    (Nat.dvd_mul_left_of_dvd hq 2)⟩

theorem reduced (hd : 6 ≤ d) : Nat.Coprime (num d) (den d) := by
  rw [num,den,← factor_eq hd]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (q_pos hd))

/-- A sharp upper estimate together with every equality case. -/
structure UpperData (d : Nat) (F : Nat → Nat) (u v C : Nat) : Prop where
  positive : 0 < v
  bound : ∀ a, v*F a ≤ u*a+C
  sharp : ∀ a, v*F a = u*a+C ↔ Peak d a
  hit : ∀ A, ∃ a, A ≤ a ∧ v*F a = u*a+C

theorem upper_data (hd : 6 ≤ d) (form : Formula14 d F) :
    UpperData d F (p d) (q d) (top d) := by
  refine ⟨q_pos hd,upper_bound hd form,top_iff hd form,?_⟩
  intro A
  obtain ⟨a,lo,_,eq⟩ := adjacent_extrema hd form A
  exact ⟨a+1,by omega,eq⟩

namespace UpperData

variable {u v C : Nat}

theorem divide (D : UpperData d F u v C) {k : Nat} (pos : 0 < k)
    (hu : k ∣ u) (hv : k ∣ v) (hc : k ∣ C) :
    UpperData d F (u/k) (v/k) (C/k) := by
  have left (a : Nat) : k*(v/k*F a) = v*F a := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' hv]
  have right (a : Nat) : k*(u/k*a+C/k) = u*a+C := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hc]
  have same (a : Nat) : v/k*F a = u/k*a+C/k ↔ v*F a = u*a+C := by
    rw [← left a,← right a]
    exact ⟨congrArg (k*·),Nat.mul_left_cancel pos⟩
  constructor
  · by_cases zero : v/k = 0
    · have e := Nat.mul_div_cancel' hv
      rw [zero,Nat.mul_zero] at e
      have := D.positive
      omega
    exact Nat.pos_of_ne_zero zero
  · intro a
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [left,right]
    exact D.bound a
  · exact fun a => (same a).trans (D.sharp a)
  intro A
  obtain ⟨a,ha,eq⟩ := D.hit A
  exact ⟨a,ha,(same a).mpr eq⟩

theorem joint (D : UpperData d F u v C) : Joint.Upper F u v C := by
  refine ⟨D.positive,D.bound,?_⟩
  intro A
  obtain ⟨a,ha,eq⟩ := D.hit A
  exact ⟨a,ha,by omega⟩

end UpperData

theorem reduced_data (hd : 6 ≤ d) (form : Formula14 d F) :
    UpperData d F (num d) (den d) (constant d) := by
  obtain ⟨hp,hq,hc⟩ := divides hd
  exact (upper_data hd form).divide (factor_pos d) hp hq hc

theorem upper (hd : 6 ≤ d) (form : Formula14 d F) :
    Joint.Upper F (p d) (q d) (top d) :=
  (upper_data hd form).joint

theorem upper_reduced (hd : 6 ≤ d) (form : Formula14 d F) :
    Joint.Upper F (num d) (den d) (constant d) :=
  (reduced_data hd form).joint

theorem lower (hd : 6 ≤ d) (form : Formula14 d F) :
    Joint.Lower F 0 1 (bottom d) := by
  refine ⟨by decide,by simp,?_⟩
  intro A
  obtain ⟨a,ha,eq,_⟩ := adjacent_extrema hd form A
  exact ⟨a,ha,by simp [eq]⟩

end IMark.Driven.Fifth.Stair.First
