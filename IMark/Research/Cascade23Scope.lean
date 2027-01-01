import IMark.Research.CascadeHalf
import IMark.Research.TernaryStack23

/-!
# A finite neighbourhood around a single losing centre

All indices are measured in blocks of five. If both alternatives
fail, a high-weight half row is available within the working window
at every scale, and every such window contains an empty cut.
-/

namespace IMark.Long.Cascade.Finite23

open Mantissa Waves23

abbrev P := center 2 3
abbrev span (k : Nat) := 200000000000000*k
abbrev radius (K : Nat) := 13002*3^(5*K)

/-- Common bounds for the finite descent. -/
structure Scope (n k K : Nat) : Prop where
  start : P n
  pos : 1 ≤ k
  height : 40 ≤ K
  spare : 100*span k ≤ 3^K
  big : ∀ h, h ≤ 3*K → 3^(9*K) ≤ n/3^h
  safe : ∀ h, h ≤ 3*K → ∀ m, Near m (n/3^h) (3^(4*K)) → ClearHalf 2 3 (radius K) m
  gap : ∀ a, (a=1 ∨ a=2) → ∀ h, h ≤ 3*K → ∀ x, Near x (a*(n/3^h)) (3^(4*K)) →
    ∃ y, x ≤ y ∧ y+100 ≤ x+span k ∧ ∀ z, y ≤ z → z ≤ y+100 → ¬ P z

variable {n k h a x y t K : Nat}

theorem power (e : x ≤ y) : 3^x ≤ 3^y := Nat.pow_le_pow_right (by decide) e

theorem expand (high : 40 ≤ K) (t : Nat) : 1000000*3^t ≤ 3^(K+t) := by
  have large : 1000000 ≤ 3^K :=
    Nat.le_trans (by decide : 1000000 ≤ 3^13) (power (by omega))
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ large

theorem allowance (hk : 1 ≤ k) : 100*span k ≤ 3^(40*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ 40,Nat.pow_add]
    by_cases z : k=0
    · subst k;decide
    have := ih (by omega)
    have hi : 2*3^(40*k) ≤ 3^(40*k)*3^40 := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by decide)
    unfold span at *
    omega

/-- Return from the divided index to the original scale. -/
theorem lift (ha : a = 1 ∨ a = 2) (s : Near x (a*(n/3^h)) t) :
    Near (3^h*x) (a*n) (3^h*(t+2)) := by
  have pos : 0 < 3^h := Nat.pow_pos (by decide)
  have lo := Nat.mul_div_le n (3^h)
  have hi := Nat.lt_mul_div_succ n pos
  rw [Nat.mul_succ] at hi
  have l := Nat.mul_le_mul_left (3^h) s.1
  have r := Nat.mul_le_mul_left (3^h) s.2
  rw [Nat.mul_add,Nat.mul_left_comm] at l
  rw [Nat.mul_left_comm (3^h) a,Nat.mul_add] at r
  unfold Near
  rw [Nat.mul_add]
  rcases ha with rfl|rfl <;> omega

theorem scope (pn : P n) (hk : 1 ≤ k) (high : 40 ≤ K)
    (room : 100*span k ≤ 3^K) (hn : 3^(12*K) ≤ n)
    (back : ¬ Back P n (3^(12*K))) (crowd : ¬ Crowd P n k (3^(12*K))) :
    Scope n k K := by
  have big (h : Nat) (lh : h ≤ 3*K) : 3^(9*K) ≤ n/3^h := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr
    rw [← Nat.pow_add]
    exact Nat.le_trans (power (by omega)) hn
  have width : 100*span k ≤ 3^(4*K) := Nat.le_trans room (power (by omega))
  have pos4 : 0 < 3^(4*K) := Nat.pow_pos (by decide)
  have pos5 : 0 < 3^(5*K) := Nat.pow_pos (by decide)
  have ratio : 1000000*3^(5*K) ≤ 3^(9*K) :=
    Nat.le_trans (expand high _) (power (by omega))
  have restore {h a x : Nat} (lh : h ≤ 3*K) (ha : a=1 ∨ a=2)
      (s : Near x (a*(n/3^h)) (2*3^(4*K))) :
      Near (3^h*x) (a*n) (3^(12*K)/2) := by
    have cut := lift ha s
    have down : 3^h*(2*3^(4*K)+2) ≤ 3^(12*K)/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [Nat.mul_assoc]
      have e : (2*3^(4*K)+2)*2 ≤ 3^(K+4*K) :=
        Nat.le_trans (by omega) (expand high (4*K))
      apply Nat.le_trans (Nat.mul_le_mul_left _ e)
      rw [← Nat.pow_add]
      exact power (by omega)
    unfold Near at cut ⊢
    omega
  refine ⟨pn,hk,high,room,big,?_,?_⟩
  · intro h lh m close
    have size := big h lh
    have le : 3^(4*K) ≤ 3^(5*K) := power (by omega)
    have ready : Near m (1*(n/3^h)) (2*3^(4*K)) := by unfold Near at *;omega
    have near := restore lh (.inl rfl) ready
    rw [Nat.one_mul] at near
    apply Cascade.clear game23 back _ _ _ near
    · unfold radius;omega
    · have budget : 10*radius K+10 ≤ 3^(K+5*K) :=
        Nat.le_trans (by unfold radius;omega) (expand high (5*K))
      apply Nat.le_trans (Nat.mul_le_mul_left _ budget)
      rw [← Nat.pow_add]
      exact power (by omega)
    unfold Near radius at *
    omega
  intro a ha h lh x close
  apply Classical.byContradiction
  intro bad
  apply crowd
  apply Crowd.of_intervals (x := x) ha (power (by omega : h ≤ 12*K))
  · intro y ly uy
    have e : Near y (a*(n/3^h)) (2*3^(4*K)) := by unfold Near at *;unfold span at *;omega
    have cut := restore lh ha e
    unfold Near at cut ⊢
    omega
  intro j hj
  apply Classical.byContradiction
  intro empty
  apply bad
  refine ⟨x+200000000000000*j,by omega,by unfold span;omega,?_⟩
  exact fun z lo hi p => empty ⟨z,lo,by omega,p⟩

end IMark.Long.Cascade.Finite23
