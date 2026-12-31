import IMark.Research.TernaryWeight
import IMark.Research.TernaryStrip
import IMark.Research.Ternary

/-!
# Removing the margins uniformly on all ternary scales
-/

namespace IMark.Long.Mantissa

open Rank IMark.Ternary

variable {u v a b r K : Nat}

/-- The same fixed-radius test is met throughout each dilate. -/
def Band (u v r a b : Nat) : Prop :=
  ∀ t n, a*3^t ≤ n → n ≤ b*3^t → ClearHalf u v r n

theorem Band.inside (h : Band u v r a b) {l s : Nat} (hl : a ≤ l) (hs : s ≤ b) :
    Band u v r l s := fun t n lo hi => h t n
  (Nat.le_trans (Nat.mul_le_mul_right _ hl) lo)
  (Nat.le_trans hi (Nat.mul_le_mul_right _ hs))

/-- It suffices to transfer a band with a fixed local radius.
The exponent K only has to satisfy 2r ≤ 2^K. -/
theorem transfer_of_band (g : Star u v) (hr : 2*r ≤ 2^K)
    (localStep : ∀ a b : Nat, 0 < a → a < b → Band u v r a b →
      ∀ l s : Nat, a < l → l < s → s < b → Gap (center u v) 1 l s) :
    Transfer (center u v) K := by
  intro a b ha _ gaps l s al ls sb
  obtain ⟨N,hN⟩ := simultaneous gaps
  let M := 5*r+4
  let D := N+2*r+M
  have hm : M < 3^D := Nat.lt_of_le_of_lt (show M ≤ D by unfold D; omega)
    (Nat.lt_pow_self (by decide : 1 < 3))
  let A := a*3^D+M
  let B := b*3^D-M
  have hA : A < l*3^D := by
    have := Nat.mul_le_mul_right (3^D) al
    rw [Nat.succ_mul] at this
    unfold A
    omega
  have hB : s*3^D < B := by
    have := Nat.mul_le_mul_right (3^D) sb
    rw [Nat.succ_mul] at this
    unfold B
    omega
  have hls := Nat.mul_lt_mul_of_pos_right ls (Nat.pow_pos (n := D) (by decide : 0 < 3))
  apply Gap.unshift D
  refine localStep A B (by unfold A M; omega) (by omega) ?_ _ _ hA hls hB
  intro t n lo hi
  have le := Nat.le_mul_of_pos_right M (Nat.pow_pos (n := t) (by decide : 0 < 3))
  have left : a*3^(D+t)+M ≤ n := by
    unfold A at lo
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add] at lo
    omega
  have right : n+M ≤ b*3^(D+t) := by
    have sum : B+M = b*3^D := by unfold B at hB ⊢; omega
    have eq := congrArg (fun x => x*3^t) sum
    rw [Nat.add_mul, Nat.mul_assoc b, ← Nat.pow_add] at eq
    omega
  exact clear_of_gaps g hr hN (t := D+t) (by unfold D; omega) left right

theorem center_interior (ndStep : ND (center u v) → Transfer (center u v) K)
    (inf : ∀ N, ∃ n, N ≤ n ∧ center u v n) : Interior (center u v) := by
  apply interior_iff.mpr
  intro nd
  obtain ⟨N,hn⟩ := finite_of_nd nd (ndStep nd)
  obtain ⟨n,hn',h⟩ := inf N
  exact hn n hn' h

theorem infinite_of_interior {P : Nat → Prop} (h : IMark.Ternary.Interior P) (N : Nat) :
    ∃ n, N ≤ n ∧ P n := by
  obtain ⟨a,b,ha,hb,f⟩ := h
  have hgap := Nat.mul_le_mul_right 3 hb
  rw [Nat.succ_mul] at hgap
  obtain ⟨k,hk,m,hl,_,hm⟩ := f 1 (a*3+1) (a*3+2)
    (by simp) (by omega) (by simp only [Nat.pow_one]; omega) N
  have hpow := Nat.lt_pow_self (a := 3) (n := k) (by decide)
  have := Nat.le_mul_of_pos_left (3^k) (show 0 < a*3+1 by omega)
  exact ⟨m,by omega,hm⟩

end IMark.Long.Mantissa
