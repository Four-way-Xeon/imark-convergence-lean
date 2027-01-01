import IMark.Research.OddOrderRuns
import IMark.Research.OddOrderCriterion
import IMark.Research.ThirdAffine

/-!
# What bounded gaps would force

Fix a putative bound K on the number of advances needed to find a
reset. If no third can block in the last K advances, the latest
reset forces a zero. If no pair of halves can jump, it forces a
nonzero. This statement concerns the true play only.
-/

namespace IMark.Long.OddOrder
variable {A x y j B h K n r s l u : Nat}

structure Bound (A x y j B h K : Nat) : Prop where
  pair : Pair A x y j
  prior : Prior A x y B
  sum : x+y = 6*h
  unit : ¬3 ∣ h
  cap : ∀ r, r%6=3 → ∃ i ≤ K, Reset A x y (r+i*(x+y))

def pad (x y K : Nat) := K*(x+y)+12*y

/-- Both endpoints have a fixed safety margin which gets absorbed on dilation. -/
def Near (x y K l u n : Nat) :=
  l ≤ n+pad x y K ∧ n ≤ u+pad x y K

def Zone (A x y h K l u r : Nat) (q : Prop) :=
  ∀ n, Near x y K l u n → n%6=3 → n%h=r%h → (Z A x y n ↔ q)

def Large (B x y K l u : Nat) :=
  3*B+10*pad x y K+10*y+1 ≤ l ∧ l<u

namespace Bound

variable (b : Bound A x y j B h K)
include b

theorem facts : 0 < h ∧ h%2=1 ∧ 0<x ∧ x<y ∧ ¬9 ∣ x+y := by
  have := b.pair.facts
  have := b.sum
  have := b.unit
  omega

theorem cop : Nat.Coprime h 6 :=
  Nat.Coprime.coprime_dvd_right (by decide : 6 ∣ 18) (ThirdAffine.coprime b.facts.2.1 b.unit)

omit b in
theorem cancel {k i t a : Nat} (co : Nat.Coprime h k)
    (eq : (k*i+a)%h = (k*t+a)%h) : i%h=t%h := by
  have div (v w : Nat) (same : (k*v+a)%h = (k*w+a)%h) : h ∣ v-w := by
    have z := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    rw [Nat.add_sub_add_right,← Nat.mul_sub] at z
    exact co.dvd_of_dvd_mul_left z
  obtain ⟨p,hp⟩ := div i t eq
  obtain ⟨q,hq⟩ := div t i eq.symm
  apply Nat.mod_eq_mod_iff.mpr
  exact ⟨q,p,by rw [Nat.mul_comm q h,Nat.mul_comm p h];omega⟩

theorem advance (n i : Nat) : (n+i*(x+y))%h=n%h := by
  rw [b.sum,← Nat.mul_assoc,Nat.add_mul_mod_self_right]

theorem force {q : Prop} (late : 3*B+pad x y K ≤ n) (row : n%6=3)
    (clear : ∀ r, n ≤ r+K*(x+y) → r ≤ n → r%6=3 → r%h=n%h →
      (q → ¬Z A x y (r/3)) ∧ (¬q → ¬Jump A x y r)) :
    Z A x y n ↔ q := by
  let w := n-K*(x+y)
  have e : w+K*(x+y) = n := by unfold w pad at *; omega
  have := b.pair.progress K
  have base : w%6=3 := by omega
  obtain ⟨i,small,reset⟩ := b.cap w base
  have entry (t : Nat) (lo : i ≤ t) (hi : t ≤ K) : Z A x y (w+t*(x+y)) ↔ q := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have le := Nat.mul_le_mul_right (x+y) hi
      have := b.pair.progress t
      have rr : (w+t*(x+y))%6=3 := by omega
      have res : (w+t*(x+y))%h=n%h := (b.advance w t).trans (by rw [← e,b.advance])
      obtain ⟨no,stop⟩ := clear _ (by omega) (by omega) rr res
      rw [b.pair.true_row b.prior (by unfold pad at late;omega) rr]
      by_cases first : i=t
      · rw [first] at reset
        unfold Reset at reset
        grind
      have old : Z A x y (w+t*(x+y)-(x+y)) ↔ q := by
        have l := ih (t-1) (by omega) (by omega) (by omega)
        rw [show w+t*(x+y)-(x+y)=w+(t-1)*(x+y) by
          have ht : t*(x+y) = (t-1)*(x+y)+(x+y) := by
            rw [← Nat.succ_mul,show (t-1).succ=t by omega]
          omega]
        exact l
      grind
  simpa only [e] using entry K small (Nat.le_refl _)

end Bound
end IMark.Long.OddOrder
