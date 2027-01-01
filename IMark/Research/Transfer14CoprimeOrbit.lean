import IMark.Research.Transfer14Coprime

/-!
# Unconditional hits in multiplicative orbits of residues

A nonzero residue modulo five has two possible orientations relative
to the subtraction residues. In either orientation one of the factors
two and three moves it onto a losing flank of a sufficiently heavy
centre. This permits arbitrary moduli divisible by five, as long as
the original residue itself is not divisible by five.
-/

namespace IMark.Long.CoprimeSteps

open GrowthWeight OffsetGrid
open Rank (Star)

variable {u v D A B s n k h t x y r δ a b : Nat}

/-- Membership in the forward orbit of A modulo D. -/
def Orbit (D A x : Nat) : Prop := ∃ i j : Nat, x%D = (2^i*3^j*A)%D

theorem Orbit.unit (hd : 5 ∣ D) (ha : ¬ 5 ∣ A) (m : Orbit D A x) : ¬ 5 ∣ x := by
  obtain ⟨i,j,e⟩ := m
  have cp : Nat.Coprime 5 (2^i*3^j) :=
    ((by decide : Nat.Coprime 5 2).pow_right i).mul_right
      ((by decide : Nat.Coprime 5 3).pow_right j)
  intro dv
  apply ha
  apply cp.dvd_of_dvd_mul_left
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd _ hd,← e,Nat.mod_mod_of_dvd _ hd]
  exact Nat.mod_eq_zero_of_dvd dv

theorem Orbit.lift (m : Orbit D A x) (s : Nat) (hs : s = 1 ∨ s = 2 ∨ s = 3) :
    Orbit D A (s*x) := by
  obtain ⟨i,j,e⟩ := m
  have f : (s*x)%D = (s*(2^i*3^j*A))%D := by rw [Nat.mul_mod,e,← Nat.mul_mod]
  rcases hs with rfl|rfl|rfl
  · exact ⟨i,j,by simpa using f⟩
  · exact ⟨i+1,j,by rw [f,Nat.pow_succ]; congr 1; ac_rfl⟩
  exact ⟨i,j+1,by rw [f,Nat.pow_succ]; congr 1; ac_rfl⟩

/-- The cost of the shift is independent of the base point n. -/
private theorem offset (g : Star u v) (hd : 5 ∣ D) (hD : 0 < D)
    (hw : ¬ 5 ∣ x) (big : 10*D+238 < 3^k) :
    ∃ δ t e h, 0 < δ ∧ 0 < t ∧ t ≤ D ∧ (e = 1 ∨ e = 2) ∧ (h = u ∨ h = v) ∧
      D ∣ δ+e*x ∧ δ+5*t = 5*(13001*3^k-20)+h := by
  have pick : ∃ e h, (e = 1 ∨ e = 2) ∧ (h = u ∨ h = v) ∧ (e*x+h)%5 = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases (show x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 by omega)
        with e|e|e|e
      · exact ⟨1,4,by omega,by omega,by omega⟩
      · exact ⟨2,1,by omega,by omega,by omega⟩
      · exact ⟨2,4,by omega,by omega,by omega⟩
      exact ⟨1,1,by omega,by omega,by omega⟩
    rcases (show x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 by omega)
        with e|e|e|e
    · exact ⟨2,3,by omega,by omega,by omega⟩
    · exact ⟨1,3,by omega,by omega,by omega⟩
    · exact ⟨1,2,by omega,by omega,by omega⟩
    exact ⟨2,2,by omega,by omega,by omega⟩
  obtain ⟨e,h,he,hh,good⟩ := pick
  let z := 13001*3^k-20
  let c := D-(e*x)%D
  have lo := Nat.mod_lt (e*x) hD
  have pos : 0 < c ∧ c ≤ D := by unfold c; omega
  have rem : D ∣ c+e*x := by
    refine ⟨1+(e*x)/D,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div (e*x) D
    unfold c
    omega
  have lim : 0 < h ∧ h < 5 := by unfold Star at g; omega
  have dv := Nat.dvd_trans hd rem
  let q := z-1-(c-h)/5
  have eq : 5*q+c+5 = 5*z+h := by unfold q z; omega
  refine ⟨c+5*(D*(q/D)),q%D+1,e,h,by omega,by omega,by have := Nat.mod_lt q hD; omega,
    he,hh,?_,?_⟩
  · rw [Nat.add_right_comm]
    exact Nat.dvd_add rem (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
  have := Nat.div_add_mod q D
  change _ = 5*z+h
  omega

private theorem shifted (g : Star u v) (big : 10*D+238 < 3^k)
    (ht : 0 < t) (hl : t ≤ D) (hh : h = u ∨ h = v)
    (eq : δ+5*t = 5*(13001*3^k-20)+h)
    (dvd : 3^k ∣ x) (high : 39003*3^k ≤ weight u v x) :
    δ < x ∧ value u v (x-δ) = 0 := by
  let z := 13001*3^k-20
  have zone := zone_of_weight (x := x) (r := z) g (by unfold z; omega)
  have right := zone.left
  have hv : 0 < h ∧ h < 5 := by unfold Star at g; omega
  have gap : δ+5*t = 5*z+h := eq
  have H : 5*z = 65005*3^k-100 := by unfold z; omega
  obtain ⟨m,hm⟩ := dvd
  have pm : 65005 ≤ m := by
    by_cases p : 65005 ≤ m
    · exact p
    have := Nat.mul_le_mul_left (3^k) (show m ≤ 65004 by omega)
    omega
  let q := m-65005
  have e : 3^k*q = x-65005*3^k := by rw [hm,Nat.mul_comm 65005,← Nat.mul_sub]
  have hit := zone.flanks (k := k) (L := D) g (by unfold z; omega) ht hl q (by omega) (by omega)
  refine ⟨by omega,?_⟩
  rw [show x-δ = x-5*z+5*t-h by omega]
  rcases hh with rfl|rfl
  · exact hit.2
  exact hit.1

/-- Either a smooth multiplier works directly, or a fixed translation
of the largest multiplier works. In the second case its residue agrees
with one more multiplication by two or three. -/
structure OrbitCover (u v D A a b δ : Nat) : Prop where
  bound : 2^a*3^b ≤ cap D
  hits : ∀ n, 0 < n → n%D = A%D →
    (∃ i j, i ≤ a ∧ j ≤ b ∧ value u v (2^i*3^j*n) = 0) ∨
    (δ < 2^a*3^b*n ∧ value u v (2^a*3^b*n-δ) = 0 ∧ Orbit D A (2^a*3^b*n-δ))

theorem orbit_cover (g : Star u v) (hd : 5 ∣ D) (hD : 0 < D) (ha : ¬ 5 ∣ A) :
    ∃ a b δ, OrbitCover u v D A a b δ := by
  obtain ⟨k,big,small⟩ := next_power (by decide : 1 < 3) (by omega : 0 < 10*D+238)
  let R := 39003*3^k
  have low : 0 < R := by unfold R; omega
  have large : R ≤ radius D := by unfold R radius; omega
  obtain ⟨a,b,pa,pb,_,cap'⟩ := Aligned.balanced low
  have k_le : k ≤ b := by
    by_cases h : k ≤ b
    · exact h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show b+1 ≤ k by omega)
    unfold R at pb
    omega
  have base : Orbit D A (2^a*3^b*A) := ⟨a,b,rfl⟩
  obtain ⟨δ,t,e,h,_,ht,hl,he,hh,dv,eq⟩ := offset g hd hD (base.unit hd ha) big
  refine ⟨a,b,δ,Nat.le_trans cap' ?_,?_⟩
  · rw [cap,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul large large)
  intro n _ same
  let x := 2^a*3^b*n
  by_cases high : R ≤ weight u v x
  · right
    have div : 3^k ∣ x := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 3 k_le) _) _
    obtain ⟨lt,hit⟩ := shifted g big ht hl hh eq div high
    refine ⟨lt,hit,?_⟩
    have phase : x%D = (2^a*3^b*A)%D := by unfold x; rw [Nat.mul_mod,same,← Nat.mul_mod]
    have same' : (x-δ)%D = ((1+e)*(2^a*3^b*A))%D := by
      calc
        _ = (x-δ+(δ+e*(2^a*3^b*A)))%D := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv]; simp
        _ = (x+e*(2^a*3^b*A))%D := by rw [← Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt lt)]
        _ = _ := by rw [Nat.add_mod,phase,← Nat.add_mod,Nat.add_mul,Nat.one_mul]
    obtain ⟨i,j,u⟩ := base.lift (1+e) (by omega)
    exact ⟨i,j,same'.trans u⟩
  left
  obtain ⟨i,j,hi,hj,z⟩ := Aligned.box_multiple (r := R-1) (a := a) (b := b)
    (x := n) (by omega) (by omega) (show weight u v x ≤ R-1 by omega)
  exact ⟨i,j,hi,hj,by rwa [Nat.mul_comm]⟩

end IMark.Long.CoprimeSteps
