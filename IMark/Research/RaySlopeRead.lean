import IMark.Research.RaySlopeCutoff
import IMark.Research.RayMinimum

/-!
# Reading a logarithmic slope from a single finite interval

The first test is the absence of late centre hits. Once the ray law
is available, only a count on one interval is needed. In particular
the computation never evaluates a noncomputable seed-count function.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density Direction

variable {u v p q b : Nat}

/-- Count on the first interval where the exact identity applies. -/
def measure (u v b : Nat) : Nat :=
  if u = 1 then
    let n := 2*b
    5*(4*n - count u v (5*n-1) (10*n))
  else
    let n := 4*b
    5*(96*n - count u v (120*n-6) (240*n))

theorem measured14 (h : Phase14.Tail.Law b) : Linear 1 4 (measure 1 4 b) := by
  have step := h.exact (n := 2*b) (Nat.le_refl _)
  have eq : measure 1 4 b = 10*Phase14.Tail.seeds b := by
    simp only [measure,↓reduceIte]
    omega
  rw [eq]
  exact rate14 h

theorem measured23 (h : Rays.Law b) : Linear 2 3 (measure 2 3 b) := by
  have step := RayCounts.exact_count h (n := 4*b) (Nat.le_refl _)
  have eq : measure 2 3 b = 5*RayCounts.loss b := by
    simp only [measure, Nat.reduceEqDiff, ↓reduceIte]
    omega
  rw [eq]
  exact rate23 h

/-- The minimum and divisibility tests reject small or arithmetically
impossible slopes without evaluating a centre window. -/
def minimum (u : Nat) := if u = 1 then 1000 else 1500
def quantum (u : Nat) := if u = 1 then 10 else 5

theorem Linear.restrictions (h : Linear u v p) (g : Star u v) :
    minimum u ≤ p ∧ p % quantum u = 0 := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,_,_⟩ := minimum14 h
    change 1000 ≤ p ∧ p%10 = 0
    omega
  obtain ⟨_,_,_⟩ := minimum23 h
  change 1500 ≤ p ∧ p%5 = 0
  omega

/-- The window for an upper bound p also works for each q ≤ p.
The proof only uses values in the finite window inspected by `Stars.five`
when applying the converse supplied by the classification. -/
theorem Linear.empty_test (h : Linear u v q) (g : Star u v) (le : q ≤ p) :
    Stars.five u v (slopeCutoff u p) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨x,hx,hd,hz⟩ := (Stars.five_iff g _).mp hit
  have mono : slopeCutoff u q ≤ slopeCutoff u p :=
    Nat.pow_le_pow_right (by decide : 0 < 3)
      (Nat.mul_le_mul_left _ (show 10*q+1 ≤ 10*p+1 by omega))
  exact h.no_centers g x (Nat.le_trans mono hx) hd hz

end IMark.Long.OutcomeLoss
