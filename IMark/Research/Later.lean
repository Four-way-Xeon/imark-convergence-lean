import IMark.Research.Tracks

/-!
# Local implications for both nonperiodicity proofs

A position in a certificate is encoded as a*k+b, with k arbitrary.
The assumptions on coefficients in Last allow a single finite list
of implications to apply to a whole arithmetic progression.
-/

namespace IMark.Long.Later

open Tracks

def P (u v k a b : Nat) : Prop := value u v (a*k+b) = 0

def Last (u v w k L M : Nat) : Prop :=
  P u v k L M ∧ ∀ a b, L ≤ a ∧ M < b ∧ a ≤ 6*L ∧ b < 6*M ∧
    ((5 ∣ a ∧ 5 ∣ b) ∨ (10 ∣ a ∧ b%10 = w)) → ¬ P u v k a b

theorem su (u v k a b : Nat) (hu : 0 < u) : P u v k a (b+u) → ¬ P u v k a b :=
  fun h z => add_u_ne hu z (by simpa [P, Nat.add_assoc] using h)

theorem sv (u v k a b : Nat) (hv : 0 < v) : P u v k a (b+v) → ¬ P u v k a b :=
  fun h z => add_v_ne hv z (by simpa [P, Nat.add_assoc] using h)

theorem d2 (u v k a b : Nat) (hb : 0 < b) : P u v k (2*a) (2*b) → ¬ P u v k a b := by
  intro h z
  unfold P at *
  apply quotient_ne (.inl rfl) (by omega) _ z
  rwa [Nat.mul_add, ← Nat.mul_assoc]

theorem d3 (u v k a b : Nat) (hb : 0 < b) : P u v k (3*a) (3*b) → ¬ P u v k a b := by
  intro h z
  unfold P at *
  apply quotient_ne (.inr rfl) (by omega) _ z
  rwa [Nat.mul_add, ← Nat.mul_assoc]

theorem step (u v k a b : Nat) (h : 6 ∣ a ∧ v ≤ b ∧ (0 < u ∧ u < v)) :
    P u v k a b ∨ P u v k a (b-u) ∨ P u v k a (b-v) ∨
      (2 ∣ b ∧ P u v k (a/2) (b/2)) ∨ (3 ∣ b ∧ P u v k (a/3) (b/3)) := by
  by_cases z : P u v k a b
  · exact .inl z
  by_cases y : P u v k a (b-u)
  · exact .inr (.inl y)
  by_cases w : P u v k a (b-v)
  · exact .inr (.inr (.inl w))
  have d : 6 ∣ a*k := Nat.dvd_mul_right_of_dvd h.1 k
  unfold P at *
  have g := gate_of_ne (by omega) (by omega) (by omega) z
    (by rwa [show a*k+b-v = a*k+(b-v) by omega])
    (by rwa [show a*k+b-u = a*k+(b-u) by omega])
  refine .inr (.inr (.inr ?_))
  rcases gate_cases g with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · refine .inl ⟨by omega, ?_⟩
    have eq : (a/2)*k*2 = a*k := by
      rw [Nat.mul_right_comm, show a/2*2 = a by omega]
    rwa [show a/2*k+b/2 = (a*k+b)/2 by omega]
  · refine .inr ⟨by omega, ?_⟩
    have eq : (a/3)*k*3 = a*k := by
      rw [Nat.mul_right_comm, show a/3*3 = a by omega]
    rwa [show a/3*k+b/3 = (a*k+b)/3 by omega]

theorem r1 (u v k a b : Nat) (h : 6 ∣ a ∧ v ≤ b ∧ (0 < u ∧ u < v) ∧ ¬ 2 ∣ b ∧ ¬ 3 ∣ b) :
    P u v k a b ∨ P u v k a (b-u) ∨ P u v k a (b-v) := by
  have := step u v k a b ⟨h.1, h.2.1, h.2.2.1⟩
  grind only

theorem r2 (u v k a b : Nat) (h : 6 ∣ a ∧ v ≤ b ∧ (0 < u ∧ u < v) ∧ ¬ 3 ∣ b) :
    P u v k a b ∨ P u v k a (b-u) ∨ P u v k a (b-v) ∨ P u v k (a/2) (b/2) := by
  have := step u v k a b ⟨h.1, h.2.1, h.2.2.1⟩
  grind only

theorem r3 (u v k a b : Nat) (h : 6 ∣ a ∧ v ≤ b ∧ (0 < u ∧ u < v) ∧ ¬ 2 ∣ b) :
    P u v k a b ∨ P u v k a (b-u) ∨ P u v k a (b-v) ∨ P u v k (a/3) (b/3) := by
  have := step u v k a b ⟨h.1, h.2.1, h.2.2.1⟩
  grind only

theorem r6 (u v k a b : Nat) (h : 6 ∣ a ∧ v ≤ b ∧ (0 < u ∧ u < v)) :
    P u v k a b ∨ P u v k a (b-u) ∨ P u v k a (b-v) ∨ P u v k (a/2) (b/2) ∨ P u v k (a/3) (b/3) := by
  have := step u v k a b h
  grind only

theorem affine {u v w k L M n : Nat} (z : value u v n = 0)
    (last : ∀ m, n < m → m < 6*n → (5 ∣ m ∨ m%10 = w) → value u v m ≠ 0)
    (eq : n = L*k+M) : Last u v w k L M := by
  refine ⟨by unfold P; rwa [← eq], ?_⟩
  intro a b cond
  have := Nat.mul_le_mul_right k cond.1
  have hi := Nat.mul_le_mul_right k cond.2.2.1
  rw [Nat.mul_assoc] at hi
  apply last _ (by omega) (by omega)
  rcases cond.2.2.2.2 with ⟨ha,hb⟩|⟨ha,hb⟩
  · have := Nat.dvd_mul_right_of_dvd ha k
    omega
  · have := Nat.dvd_mul_right_of_dvd ha k
    omega

end IMark.Long.Later
