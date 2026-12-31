import IMark.Research.Density
import IMark.PairFormula

/-!
# A uniform discrepancy estimate for two-prime parity

Let E(N) count positive integers up to N from which an even number
of factors of two and three can be removed. The exact four-term
identity below factors as (1 + division by 2)(1 + division by 3).
This yields a quadratic logarithmic error *independent of the start*
for the expected frequency 7/12. All estimates use integer arithmetic.
-/

namespace IMark.Long.GrowthParity

open Density
open IMark.Pair (bit double triple)

variable {m n i j a b d A B N k : Nat}

/-- Multiplying by 13 keeps the odd core away from both exceptional
cores in Pair.bit. On positive n this is exactly the parity of the
total number of factors 2 and 3 in n. -/
def odd (n : Nat) := bit (13*n)

def even (n : Nat) : Nat := if odd n then 0 else 1

theorem core (_hn : 0 < n) (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n) : odd n = false := by
  unfold odd
  rw [bit]
  simp [show ¬ 2 ∣ 13*n by omega,show ¬ 3 ∣ 13*n by omega,
    show 13*n ≠ 5 by omega,show 13*n ≠ 11 by omega]

theorem flip (hd : d = 2 ∨ d = 3) (hn : 0 < n) (div : d ∣ n) :
    odd n = !odd (n/d) := by
  have pos : 0 < 13*(n/d) := Nat.mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd hn div) (by omega))
  have eq : 13*n = d*(13*(n/d)) := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' div]
  unfold odd
  conv => lhs; rw [eq]
  rcases hd with rfl|rfl
  · exact double pos
  · exact triple pos

theorem pair (hd : d = 2 ∨ d = 3) (hn : 0 < n) (div : d ∣ n) :
    even n + even (n/d) = 1 := by
  unfold even
  rw [flip hd hn div]
  cases odd (n/d) <;> rfl

theorem step (hn : 0 < n) :
    even n + (if 2 ∣ n then even (n/2) else 0) +
      (if 3 ∣ n then even (n/3) else 0) + (if 6 ∣ n then even (n/6) else 0) =
      1 + (if 6 ∣ n then 1 else 0) := by
  by_cases h₂ : 2 ∣ n <;> by_cases h₃ : 3 ∣ n
  · have p := pair (.inl rfl) hn h₂
    have q := pair (d := 2) (.inl rfl) (n := n/3) (by omega) (by omega)
    rw [Nat.div_div_eq_div_mul,show (3 : Nat)*2 = 6 by decide] at q
    simp only [h₂,h₃,show 6 ∣ n by omega,ite_true]
    omega
  · simpa [h₂,h₃,show ¬ 6 ∣ n by omega] using pair (.inl rfl) hn h₂
  · simpa [h₂,h₃,show ¬ 6 ∣ n by omega] using pair (.inr rfl) hn h₃
  · simp [h₂,h₃,show ¬ 6 ∣ n by omega,even,core hn h₂ h₃]

def E (n : Nat) := total even 1 n

theorem succ (n : Nat) : E (n+1) = E n + even (n+1) := by
  unfold E
  rw [total_add,total,total,Nat.add_zero,Nat.add_comm 1 n]

private theorem diff (n d : Nat) :
    E ((n+1)/d) = E (n/d) + (if d ∣ n+1 then even ((n+1)/d) else 0) := by
  by_cases hd : d ∣ n+1
  · rw [Nat.succ_div_of_dvd hd,succ,ite_eq_left hd]
  · rw [Nat.succ_div_of_not_dvd hd,ite_eq_right hd,Nat.add_zero]

/-- Integer renewal identity for every positive prefix, including
the exact floor terms. -/
theorem identity (n : Nat) :
    E n + E (n/2) + E (n/3) + E (n/6) = n+n/6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := step (n := n+1) (by omega)
    have e := Nat.succ_div (a := n) (b := 6)
    rw [succ,diff,diff,diff]
    omega

def remainder (n : Nat) : Int := 12*(E n : Int) - 7*n

def auxiliary (n : Nat) := remainder n + remainder (n/3)

private theorem bounded (n : Nat) :
    -10 ≤ auxiliary n + auxiliary (n/2) ∧ auxiliary n + auxiliary (n/2) ≤ 10 := by
  have := identity n
  unfold auxiliary remainder
  rw [Nat.div_div_eq_div_mul,show (2 : Nat)*3 = 6 by decide]
  omega

private theorem unit (ha : A ≤ B) (hb : B ≤ A+1) :
    -7 ≤ remainder B - remainder A ∧ remainder B - remainder A ≤ 7 := by
  by_cases e : B = A
  · rw [e]; omega
  rw [show B = A+1 by omega]
  have h : even (A+1) ≤ 1 := by unfold even; split <;> decide
  unfold remainder
  rw [succ]
  omega

private theorem linear (ha : A ≤ B) (hb : B ≤ A+2^k) :
    -20*((k : Int)+1) ≤ auxiliary B - auxiliary A ∧
      auxiliary B - auxiliary A ≤ 20*((k : Int)+1) := by
  induction k generalizing A B with
  | zero =>
    rw [Nat.pow_zero] at hb
    have := unit ha hb
    have := unit (A := A/3) (B := B/3) (by omega) (by omega)
    unfold auxiliary
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hb
    have := ih (A := A/2) (B := B/2) (by omega) (by omega)
    have := bounded A
    have := bounded B
    omega

theorem quadratic (ha : A ≤ B) (hb : B ≤ A+2^k) :
    -20*(((k+1)^2 : Nat) : Int) ≤ remainder B - remainder A ∧
      remainder B - remainder A ≤ 20*(((k+1)^2 : Nat) : Int) := by
  induction k generalizing A B with
  | zero =>
    rw [Nat.pow_zero] at hb
    have := unit ha hb
    omega
  | succ k ih =>
    have h := linear ha hb
    rw [Nat.pow_succ] at hb
    have := ih (A := A/3) (B := B/3) (by omega) (by omega)
    unfold auxiliary at h
    rw [Nat.pow_two,Nat.succ_mul,Nat.mul_succ (k+1) (k+1),← Nat.pow_two]
    omega

/-- Uniform two-sided error for a length-N block starting at A+1. -/
theorem interval (A : Nat) (size : N ≤ 2^k) :
    12*total even (A+1) N ≤ 7*N+20*(k+1)^2 ∧
    7*N ≤ 12*total even (A+1) N+20*(k+1)^2 := by
  have h := quadratic (A := A) (B := A+N) (k := k) (by omega) (by omega)
  unfold remainder E at h
  rw [total_add,Nat.add_comm 1 A] at h
  omega

end IMark.Long.GrowthParity
