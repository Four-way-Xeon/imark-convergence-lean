import IMark.Research.ThirtyShape
import IMark.Research.TwinSix

/-!
# Shift defects and the obstruction from four occurrences

We cover all shifts not divisible by twelve or eighteen. For
shifts congruent to ±6 modulo 36 a short repetition gives a
thirty-periodic interval. With a uniform bound even four distant
copies in the prescribed phases are forbidden.
-/

namespace IMark.Long.ThirtyPattern

open Matching Density

variable {u v a b p c n : Nat}

/-- The new residue classes of the shift. -/
theorem rigid (g : Row u v) (h : Segment u v a b p)
    (hp : p%36 = 6 ∨ p%36 = 30)
    (long : max (a+2734) (max a 33110+4*p+338) ≤ b) :
    5 ∣ p ∧ ∃ q, q < 10 ∧ Shape u v a b q := by
  have thirty := Quad.thirty g h hp (by omega)
  obtain ⟨q,hq,s⟩ := classify g thirty (by omega)
  exact ⟨(s.divisors g hq h (by omega)).1,q,hq,s⟩

/-- A lower bound on shift disagreements that requires no
convergence hypothesis. -/
theorem defects_six (g : Row u v) (hp : p%36 = 6 ∨ p%36 = 30)
    (h5 : ¬5 ∣ p) (A N : Nat) :
    N/(3*p+33449) ≤ total (defect u v p) A N := by
  apply PeriodCopy.count (by omega)
  intro a h
  exact h5 (rigid g h hp (by omega)).1

def widthShift (p : Nat) := if 6 ∣ p then 3*p+33449 else 216*p+433

theorem defects (g : Row u v) (h₁ : ¬12 ∣ p) (h₂ : ¬18 ∣ p)
    (h5 : ¬5 ∣ p) (A N : Nat) :
    N/widthShift p ≤ total (defect u v p) A N := by
  unfold widthShift
  split
  · exact defects_six g (by omega) h5 A N
  exact PeriodCopy.defects g (by omega) h5 A N

theorem four_bound {x : Nat → Nat} (g : Row u v) (hc : PaperBound u v c)
    (large : ∀ s, s < 4 → 33110 ≤ x s)
    (align : ∀ s, s < 4 → x s%36 = (x 0+6*s)%36)
    (same : ∀ s, s < 4 → ∀ i, i ≤ n →
      (value u v (x 0+i) = 0 ↔ value u v (x s+i) = 0)) :
    n+v ≤ c+3051 := by
  have := bound g (Quad.four g large align same) hc
  omega

/-- Either ordering of the four copies is allowed. -/
private theorem no_copies (g : Row u v) (hc : PaperBound u v c) (ha : 200000 ≤ a)
    (h₁ : ¬12 ∣ p) (h₂ : ¬18 ∣ p)
    (w : ∀ s, s < 4 → ∀ i, i < c+3050 →
      (value u v (a+i) = 0 ↔ value u v (a+s*p+i) = 0)) : False := by
  have hv : 3 ≤ v := by unfold Row at g;omega
  by_cases divisible : 6 ∣ p
  · let r (s : Nat) := if p%36 = 6 then s else 3-s
    let x (s : Nat) := a+r s*p
    have large (s : Nat) (_ : s < 4) : 33110 ≤ x s := by unfold x;omega
    have align (s : Nat) (hs : s < 4) : x s%36 = (x 0+6*s)%36 := by
      have rem : p%36 = 6 ∨ p%36 = 30 := by omega
      unfold x r
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl|rfl|rfl|rfl <;>
        split <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.reduceSub,Nat.reduceMul] <;>
        rcases rem with eq|eq <;> omega
    have too := four_bound (n := c+3049) g hc large align (by
      intro s hs i hi
      exact (w (r 0) (by unfold r;split <;> omega) i (by omega)).symm.trans
        (w (r s) (by unfold r;split <;> omega) i (by omega)))
    omega
  have same (i : Nat) (hi : i < c+311) :
      value u v (a+i) = 0 ↔ value u v (a+p+i) = 0 := by
    simpa only [Nat.one_mul] using w 1 (by decide) i (by omega)
  have := TwinSix.read_mod_six g hc ha (by omega) same
  omega

private def band (u v p x : Nat) :=
  defect u v p x + defect u v p (x+p) + defect u v p (x+2*p)

private theorem limit_zero {f : Nat → Nat} (zero : total f a n = 0)
    (i : Nat) (hi : i < n) : f (a+i) = 0 := by
  have t := total_add f a i (n-1-i+1)
  rw [show i+(n-1-i+1) = n by omega,total] at t
  omega

private theorem one_band (g : Row u v) (hc : PaperBound u v c) (ha : 200000 ≤ a)
    (h₁ : ¬12 ∣ p) (h₂ : ¬18 ∣ p) : 1 ≤ total (band u v p) a (c+3050) := by
  apply Nat.le_of_not_gt
  intro bad
  apply no_copies g hc ha h₁ h₂
  intro s hs i hi
  have z := limit_zero (show total (band u v p) a (c+3050) = 0 by omega) i hi
  unfold band at z
  have pass (m : Nat) (h : defect u v p m = 0) :
      value u v m = 0 ↔ value u v (m+p) = 0 := by
    unfold defect at h
    split at h
    · assumption
    exact (Nat.one_ne_zero h).elim
  have f := pass (a+i) (by omega)
  have r := pass (a+i+p) (by omega)
  have t := pass (a+i+2*p) (by omega)
  rw [show a+i+p+p = a+i+2*p by omega] at r
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl|rfl|rfl|rfl
  · simp
  · rw [show a+1*p+i = a+i+p by omega]; exact f
  · rw [show a+2*p+i = a+i+2*p by omega]; exact f.trans r
  rw [show a+3*p+i = a+i+2*p+p by omega]
  exact f.trans (r.trans t)

private theorem split_band (a n : Nat) :
    total (band u v p) a n = total (defect u v p) a n +
      total (defect u v p) (a+p) n + total (defect u v p) (a+2*p) n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [total,ih,band,show a+1+p = a+p+1 by omega,
      show a+1+2*p = a+2*p+1 by omega]
    omega

/-- The denominator is independent of the shift size. Three bands
are counted with multiplicity when they overlap. -/
theorem three_bands (g : Row u v) (hc : PaperBound u v c) (ha : 200000 ≤ a)
    (h₁ : ¬12 ∣ p) (h₂ : ¬18 ∣ p) (N : Nat) :
    N/(c+3050) ≤ total (defect u v p) a N + total (defect u v p) (a+p) N +
      total (defect u v p) (a+2*p) N := by
  rw [← split_band]
  let d := c+3050
  have many (k : Nat) : k ≤ total (band u v p) a (d*k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.mul_succ,total_add]
      exact Nat.add_le_add ih (one_band g hc (by omega) h₁ h₂)
  have t := total_add (band u v p) a (d*(N/d)) (N%d)
  rw [Nat.div_add_mod] at t
  exact Nat.le_trans (many (N/d)) (by rw [t];omega)

end IMark.Long.ThirtyPattern
