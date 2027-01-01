import IMark.Research.RayWeightCoprime
import IMark.Research.GrowthCost

/-!
# Residues and two samples describe all shorter suffixes

The comparison word is the parity of the total number of factors
two and three. Multiplication by a fixed positive number preserves
equality of its letters. Thus knowledge of all length-j continuations
of a prefix also describes every shorter continuation.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity Complexity

variable {x y d i j b t r m : Nat}

private theorem times_prime (prime : d=2 ∨ d=3) (pos : 0 < x) :
    odd (d*x) = !odd x := by
  have pd : 0 < d := by omega
  rw [flip prime (Nat.mul_pos pd pos) (Nat.dvd_mul_right _ _),Nat.mul_div_cancel_left _ pd]

theorem odd_unit (pos : 0 < d) (two : ¬2 ∣ d) (three : ¬3 ∣ d) (px : 0 < x) :
    odd (d*x)=odd x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h₂ : 2 ∣ x
    · obtain ⟨z,rfl⟩ := h₂
      have pz : 0 < z := by omega
      rw [Nat.mul_left_comm,times_prime (.inl rfl) (Nat.mul_pos pos pz),
        times_prime (.inl rfl) pz,ih z (by omega) pz]
    by_cases h₃ : 3 ∣ x
    · obtain ⟨z,rfl⟩ := h₃
      have pz : 0 < z := by omega
      rw [Nat.mul_left_comm,times_prime (.inr rfl) (Nat.mul_pos pos pz),
        times_prime (.inr rfl) pz,ih z (by omega) pz]
    have a : ¬2 ∣ d*x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,show d%2=1 by omega]
      omega
    have c : ¬3 ∣ d*x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
      rcases (show d%3=1 ∨ d%3=2 by omega) with e|e <;> rw [e] <;> omega
    rw [core (Nat.mul_pos pos px) a c,core px h₂ h₃]

theorem odd_cancel (pd : 0 < d) (px : 0 < x) (py : 0 < y) :
    odd (d*x)=odd (d*y) ↔ odd x=odd y := by
  have neg (a c : Bool) : (!a)=(!c) ↔ a=c := by cases a <;> cases c <;> decide
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h₂ : 2 ∣ d
    · obtain ⟨z,rfl⟩ := h₂
      have pz : 0 < z := by omega
      rw [Nat.mul_assoc,Nat.mul_assoc,times_prime (.inl rfl) (Nat.mul_pos pz px),
        times_prime (.inl rfl) (Nat.mul_pos pz py),neg]
      exact ih z (by omega) pz
    by_cases h₃ : 3 ∣ d
    · obtain ⟨z,rfl⟩ := h₃
      have pz : 0 < z := by omega
      rw [Nat.mul_assoc,Nat.mul_assoc,times_prime (.inr rfl) (Nat.mul_pos pz px),
        times_prime (.inr rfl) (Nat.mul_pos pz py),neg]
      exact ih z (by omega) pz
    rw [odd_unit pd h₂ h₃ px,odd_unit pd h₂ h₃ py]

def Suffixes (b j x y : Nat) :=
  ∀ t, t ≤ j → ∀ r, r < b^t → odd (b^t*x+r)=odd (b^t*y+r)

theorem pad (hb : 1 < b) (px : 0 < x) (py : 0 < y)
    (full : ∀ r, r < b^j → odd (b^j*x+r)=odd (b^j*y+r)) : Suffixes b j x y := by
  intro t le r lt
  let D := b^(j-t)
  have pd : 0 < D := Nat.pow_pos (by omega)
  have e : D*b^t=b^j := by unfold D;rw [← Nat.pow_add,Nat.sub_add_cancel le]
  have lo := Nat.mul_lt_mul_of_pos_left lt pd
  rw [e] at lo
  have p : 0 < b^t := Nat.pow_pos (by omega)
  apply (odd_cancel pd (Nat.add_pos_left (Nat.mul_pos p px) r)
    (Nat.add_pos_left (Nat.mul_pos p py) r)).mp
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,e]
  exact full _ lo

/-- A block starting above its modulus needs no small-input exceptions. -/
theorem stable (hx : 2^i*3^j ≤ x) (hy : 2^i*3^j ≤ y)
    (r : x%(2^i*3^j)=y%(2^i*3^j)) (u : ¬2^i ∣ x) (v : ¬3^j ∣ x) :
    odd x=odd y := by
  apply PairExample.stable (i := i) (j := j) (by omega) (by omega)
  · rw [Nat.mul_mod,Nat.mul_mod 13 y,r]
  · exact fun h => u (((by decide : Nat.Coprime 2 13).pow_left i).dvd_of_dvd_mul_left h)
  exact fun h => v (((by decide : Nat.Coprime 3 13).pow_left j).dvd_of_dvd_mul_left h)

def gap (d x : Nat) := if x%d=0 then 0 else d-x%d
def flag (d x : Nat) := (odd (x+gap d x)).toNat

theorem flag_lt (d x : Nat) : flag d x < 2 := by
  unfold flag
  cases odd _ <;> decide

theorem sample (dv : d ∣ m) (same : x%m=y%m) (bits : flag d x=flag d y)
    (lt : r < d) (hit : d ∣ x+r) : odd (x+r)=odd (y+r) := by
  have h : x%d=y%d := by
    rw [← Nat.mod_mod_of_dvd x dv,← Nat.mod_mod_of_dvd y dv,same]
  have e : gap d x=r := by
    have size := Nat.mod_lt x (by omega : 0 < d)
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod] at hit
    unfold gap
    by_cases small : x%d+r < d
    · rw [Nat.mod_eq_of_lt small] at hit
      split <;> omega
    rw [Nat.mod_eq_sub_mod (by omega : d ≤ x%d+r),Nat.mod_eq_of_lt (by omega)] at hit
    split <;> omega
  have eq : gap d y=gap d x := by simp [gap,h]
  rw [flag,flag,eq,e] at bits
  cases a : odd (x+r) <;> cases c : odd (y+r) <;> simp [a,c] at bits ⊢

end IMark.Long.OffsetGrid.StateCost
