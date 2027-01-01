import IMark.Research.RayIntervals
import IMark.Research.RaySlopeRead

/-!
# Testing a lower logarithmic slope by excluding smaller finite slopes

The lower estimate may have an unknown additive constant. A smaller
finite slope contradicts it by taking a sufficiently late power of 3.
Conversely the classification of the growth alternatives supplies
the estimate whenever all smaller slopes are excluded.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density Cascade

variable {u v B p q k : Nat}

theorem Lower.le (h : Lower u v p) (g : Star u v) (exactSlope : Linear u v q) :
    p ≤ q := by
  obtain ⟨C,low⟩ := h
  obtain ⟨D,high⟩ := exactSlope
  let j := C+D+1
  have window := low j _ (Nat.le_refl _)
  have up := (high j _ (Nat.le_refl _) (Nat.pow_lt_pow_right (by decide) (by omega))).1
  have eq := loss_eq g (3^j)
  apply Nat.le_of_not_gt
  intro bad
  have sep := Nat.mul_le_mul_right j (show q+1 ≤ p by omega)
  rw [Nat.succ_mul] at sep
  unfold j at *
  omega

theorem lower_iff (g : Star u v) :
    Lower u v p ↔ ∀ q, Linear u v q → p ≤ q :=
  ⟨fun h _ e => h.le g e,lower g⟩

theorem lower_iff_no_smaller (g : Star u v) :
    Lower u v p ↔ ¬ ∃ q, q < p ∧ Linear u v q := by
  rw [lower_iff g]
  exact ⟨fun h ⟨q,lt,e⟩ => Nat.not_lt_of_ge (h q e) lt,
    fun h q e => Nat.le_of_not_gt fun lt => h ⟨q,lt,e⟩⟩

/-- At small requests use 100, which is already below every finite
slope in either game. The spare loss absorbs interval endpoints. -/
theorem Lower.boost (h : Lower u v p) (g : Star u v) : Lower u v (max 100 p) := by
  apply lower g
  intro q e
  have minimumQ := (e.restrictions g).1
  have := h.le g e
  unfold minimum at minimumQ
  split at minimumQ <;> omega

def startExponent (u p : Nat) := windowCost u*(10*max 100 p)

theorem IntervalLower.weaken (floor : IntervalLower u v q B) (le : p ≤ q) :
    IntervalLower u v p B := by
  intro M w j pos hm room
  have smaller := Nat.mul_le_mul_right (j+1) le
  have := floor M w j pos hm room
  omega

set_option exponentiation.threshold 3000 in
/-- If no late centre is present, it suffices to know the starting
index of the ray classification. Otherwise one centre is enough. -/
theorem Lower.intervals_of_tail (h : Lower u v p) (g : Star u v)
    (classify : ∀ N : Nat, 1 ≤ N → (∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0) →
      ∃ b q : Nat, b ≤ 4*(3^3000*N) ∧ Linear u v q ∧ IntervalLower u v q b) :
    IntervalLower u v (max 100 p) (3^(startExponent u p)) := by
  let k := 10*max 100 p
  by_cases hit : Trigger u v k
  · exact triggered g (by omega) hit
  have hk : 751 ≤ k := by unfold k; omega
  have high {d : Nat} (hd : d ≤ 3000) :
      4*(3^d*3^(shellCost u*k)) ≤ 3^(startExponent u p) := by
    have le := Nat.mul_le_mul_right (3^d*3^(shellCost u*k)) (by decide : 4 ≤ 3^2)
    rw [← Nat.pow_add,← Nat.pow_add] at le
    rw [← Nat.pow_add]
    apply Nat.le_trans le
    apply Nat.pow_le_pow_right (by decide)
    change 2+(d+shellCost u*k) ≤ (shellCost u+4)*k
    rw [Nat.add_mul]
    omega
  obtain ⟨b,q,below,e,mid⟩ := classify (3^(shellCost u*k)) (Nat.pow_pos (by decide))
    (fun x l d z => hit ⟨x,l,d,z⟩)
  have early := Nat.le_trans below (high (Nat.le_refl _))
  have le := (h.boost g).le g e
  intro M w j pos hm room
  exact mid.weaken le M w j pos (Nat.le_trans early hm) room

theorem Lower.of_explicit (h : ∀ j N : Nat, 3^j ≤ N →
    p*j+5*count u v 0 N ≤ 2*N+7 + p*(startExponent u p+10)) :
    Lower u v p := by
  exact ⟨p*(startExponent u p+10),h⟩

theorem IntervalLower.explicit (h : IntervalLower u v (max 100 p) (3^(startExponent u p)))
    (g : Star u v) (j N : Nat) (hn : 3^j ≤ N) :
    p*j + 5*count u v 0 N ≤ 2*N+7 + p*(startExponent u p+10) := by
  by_cases big : startExponent u p+10 ≤ j
  · have low := h.prefix g (by omega) (j := j-(startExponent u p+10))
      (by rwa [Nat.add_sub_of_le big])
    have small := Nat.mul_le_mul_right (j-(startExponent u p+10))
      (show p ≤ max 100 p by omega)
    rw [Nat.mul_sub p] at small
    omega
  have cut := Nat.mul_le_mul_left p (show j ≤ startExponent u p+10 by omega)
  have head := count_le g 0 N
  omega

end IMark.Long.OutcomeLoss.Direction
