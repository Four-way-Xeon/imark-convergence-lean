import IMark.Research.GrowthSamples

/-!
# Periodic samples in either star under unbounded weights

If an outcome sample along Dn+t has period p after a cutoff, its
values on that tail can be read in all four ordinary blocks based
at x, 2x, 3x, 4x. A common phase at the four bases forces x = 0
modulo five. This argument concerns the actual zero indicators.
-/

namespace IMark.Long.SamplePeriod

open GrowthSquare (place Ordinary)
open OffsetGrid (Unbounded)
open Rank (Star)

variable {u v D p A n t x : Nat}

/-- The period is in sample indices and the cutoff is inclusive. -/
def Tail (u v D t A p : Nat) := ∀ n, A ≤ n →
  (value u v (D*(n+p)+t) = 0 ↔ value u v (D*n+t) = 0)

theorem Tail.shift (h : Tail u v D t A p) (start : A ≤ n) (k : Nat) :
    value u v (D*(n+p*k)+t) = 0 ↔ value u v (D*n+t) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (h _ (by omega)).trans ih

/-- An occurrence can be shifted by a multiple of 5Dp into any
sufficiently long ordinary block without changing its residue. -/
private theorem Tail.read (h : Tail u v D t A p) (hd : 0 < D) (hp : 0 < p)
    (start : A ≤ n) (later : D*n+t ≤ x) (block : Ordinary u v (5*(D*p)) x) :
    value u v (D*n+t) = 0 ↔
      (D*n+t+5-x%5)%5 = u ∨ (D*n+t+5-x%5)%5 = v := by
  let k := (x-(D*n+t))/(5*(D*p))+1
  have pos : 0 < 5*(D*p) := Nat.mul_pos (by decide) (Nat.mul_pos hd hp)
  have range : x < D*n+t+5*(D*p)*k ∧ D*n+t+5*(D*p)*k ≤ x+5*(D*p) := by
    have q := Nat.div_add_mod (x-(D*n+t)) (5*(D*p))
    have rem := Nat.mod_lt (x-(D*n+t)) pos
    unfold k
    rw [Nat.mul_succ]
    omega
  let z := D*n+t+5*(D*p)*k-x
  have copy := h.shift start (5*k)
  have eq : D*(n+p*(5*k))+t = x+z := by
    rw [Nat.mul_add,Nat.mul_left_comm p 5,Nat.mul_left_comm D 5,← Nat.mul_assoc D,
      ← Nat.mul_assoc 5]
    unfold z
    omega
  rw [eq] at copy
  have congr : z%5 = (D*n+t+5-x%5)%5 := by
    unfold z
    rw [Nat.mul_assoc 5] at range ⊢
    omega
  exact copy.symm.trans (by rw [block z (by unfold z; omega),congr])

private theorem four {P : Prop} {a : Nat} (g : Star u v)
    (h₁ : P ↔ (a+5-x%5)%5 = u ∨ (a+5-x%5)%5 = v)
    (h₂ : P ↔ (a+5-(2*x)%5)%5 = u ∨ (a+5-(2*x)%5)%5 = v)
    (h₃ : P ↔ (a+5-(3*x)%5)%5 = u ∨ (a+5-(3*x)%5)%5 = v)
    (h₄ : P ↔ (a+5-(4*x)%5)%5 = u ∨ (a+5-(4*x)%5)%5 = v) :
    P ↔ a%5 = u ∨ a%5 = v := by
  have align : x%5 = 0 := by
    have m (d : Nat) : (d*x)%5 = (d*(x%5))%5 := by
      rw [Nat.mul_mod d x,Nat.mul_mod d (x%5),Nat.mod_mod]
    rw [m 2] at h₂
    rw [m 3] at h₃
    rw [m 4] at h₄
    by_cases z : x%5 = 0
    · exact z
    have residues : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
    rcases residues with e|e|e|e <;> simp [e] at h₁ h₂ h₃ h₄ <;>
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      by_cases b : P <;> simp only [b,true_iff,false_iff] at h₁ h₂ h₃ h₄ <;> omega
  rw [align,Nat.sub_zero,show (a+5)%5 = a%5 by omega] at h₁
  exact h₁

/-- In both games, unbounded weights leave only the ordinary residue
pattern on any ultimately periodic sample, from its very cutoff. -/
theorem Tail.ordinary (h : Tail u v D t A p) (g : Star u v)
    (high : Unbounded u v) (hd : 0 < D) (hp : 0 < p) (start : A ≤ n) :
    value u v (D*n+t) = 0 ↔ (D*n+t)%5 = u ∨ (D*n+t)%5 = v := by
  obtain ⟨x,hx,sq⟩ := GrowthSquare.ordinary_square g high 2 (5*(D*p)) (D*n+t)
  have one : Ordinary u v (5*(D*p)) x := by
    simpa [place] using sq 0 0 (by decide) (by decide)
  have two : Ordinary u v (5*(D*p)) (2*x) := sq 1 0 (by decide) (by decide)
  have three : Ordinary u v (5*(D*p)) (3*x) := sq 0 1 (by decide) (by decide)
  have fourfold : Ordinary u v (5*(D*p)) (4*x) := sq 2 0 (by decide) (by decide)
  exact four g (h.read hd hp start (by omega) one) (h.read hd hp start (by omega) two)
    (h.read hd hp start (by omega) three) (h.read hd hp start (by omega) fourfold)

private theorem step_five {a d : Nat} (g : Star u v)
    (same : ∀ q, ((a+d*q)%5 = u ∨ (a+d*q)%5 = v) ↔ a%5 = u ∨ a%5 = v) :
    5 ∣ d := by
  have check (u v : Nat) (gu : Star u v) :
      ∀ a d : Fin 5, (∀ q : Fin 5,
        (((a.val+d.val*q.val)%5 = u ∨ (a.val+d.val*q.val)%5 = v) ↔
          a.val = u ∨ a.val = v)) → d.val = 0 := by
    rcases gu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  apply check u v g ⟨a%5,by omega⟩ ⟨d%5,by omega⟩
  intro q
  have eq : (a+d*q.val)%5 = (a%5+d%5*q.val)%5 := by
    calc
      _ = (a%5+(d%5*(q.val%5))%5)%5 := by rw [Nat.add_mod,Nat.mul_mod]
      _ = _ := by
        symm
        rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.mod_mod]
  have e := same q.val
  rw [eq] at e
  exact e

/-- When the weights are unbounded the step times the period must
be divisible by five. This applies to every nonnegative offset. -/
theorem Tail.five (h : Tail u v D t A p) (g : Star u v)
    (high : Unbounded u v) (hd : 0 < D) (hp : 0 < p) : 5 ∣ D*p := by
  apply step_five (a := D*A+t) g
  intro q
  have after := h.ordinary g high hd hp (by omega : A ≤ A+p*q)
  have before := h.ordinary g high hd hp (Nat.le_refl A)
  have e := after.symm.trans ((h.shift (Nat.le_refl A) q).trans before)
  rw [show D*(A+p*q)+t = D*A+t+D*p*q by rw [Nat.mul_add,← Nat.mul_assoc]; omega] at e
  exact e

end IMark.Long.SamplePeriod
