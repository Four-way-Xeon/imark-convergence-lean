import IMark.Research.CrossWords

/-!
# Independent delays and quantitative separation

Failure in both games forces rectangles of pairs of delay parameters.
At every point of such a rectangle, the joint error word contains all
three nonzero pairs. The delays may be chosen independently, including
different positions in the two rows. In the pointwise failure case
one fixed pair of starts supplies an infinite rectangle.
-/

namespace IMark.Long.Cross

open Rank SplitCount Density
variable {u v a b t s k : Nat} {x : Pair 1 4} {y : Pair 2 3} {p q : Bool}

def Full (x : Pair 1 4) (y : Pair 2 3) :=
  ∀ p q : Bool, p = true ∨ q = true → Has x y p q

theorem full (hx : ¬ x.Stable 62) (hy : ¬ y.Stable 62) : Full x y := by
  intro p q h
  cases p <;> cases q
  · simp at h
  · exact right_only x hy
  · exact left_only hx y
  exact simultaneous hx hy

theorem Full.overlap (h : Full (first a t) (second b t)) : ¬ Disjoint a b t := by
  obtain ⟨j,hj,both⟩ := h true true (.inl rfl)
  exact fun no => no j hj both

private theorem slow (g : Star u v) (fail : ¬ Uniform u v) (K : Nat) :
    ∃ a, ∀ t, t ≤ K → ¬ (probe g a t).Stable 62 := by
  apply Classical.byContradiction
  intro none
  apply fail
  refine ⟨_,restore g (c := K+170) ?_⟩
  intro a
  exact Classical.byContradiction fun no =>
    none ⟨a,fun _ ht stable => no (late g stable ht)⟩

private theorem perpetual (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ a, ∀ t, ¬ (probe g a t).Stable 62 := by
  apply Classical.byContradiction
  intro none
  apply fail
  apply (pointwise_iff_correct g).mpr
  intro a
  exact Classical.byContradiction fun no =>
    none ⟨a,fun _ stable => no ⟨_,stable⟩⟩

/-- The same two starts work throughout the entire square of delays. -/
theorem finite_rectangles :
    (¬ Uniform 1 4 ∧ ¬ Uniform 2 3) ↔
    ∀ K, ∃ a b, ∀ t s, t ≤ K → s ≤ K → Full (first a t) (second b s) := by
  constructor
  · rintro ⟨h,g⟩ K
    obtain ⟨a,ha⟩ := slow (.inl ⟨rfl,rfl⟩) h K
    obtain ⟨b,hb⟩ := slow (.inr ⟨rfl,rfl⟩) g K
    exact ⟨a,b,fun t s ht hs => full (ha t ht) (hb s hs)⟩
  intro rect
  apply not_or.mp
  intro bound
  obtain ⟨K,ok⟩ := either_iff.1.mp bound
  obtain ⟨a,b,h⟩ := rect K
  exact (h K K (Nat.le_refl _) (Nat.le_refl _)).overlap (ok a b)

/-- A single pair of starts works for all pairs of delays. -/
theorem infinite_rectangle :
    (¬ Pointwise 1 4 ∧ ¬ Pointwise 2 3) ↔
    ∃ a b, ∀ t s, Full (first a t) (second b s) := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨a,ha⟩ := perpetual (.inl ⟨rfl,rfl⟩) h
    obtain ⟨b,hb⟩ := perpetual (.inr ⟨rfl,rfl⟩) g
    exact ⟨a,b,fun t s => full (ha t) (hb s)⟩
  rintro ⟨a,b,h⟩
  apply not_or.mp
  intro bound
  obtain ⟨t,ok⟩ := either_iff.2.mp bound a b
  exact (h t t).overlap ok

/-- The error comparison starts at offset 34 in each game. -/
def hits (x : Pair 1 4) (y : Pair 2 3) (p q : Bool) (i : Nat) :=
  if x.flag i = p ∧ y.flag i = q then 1 else 0

private def Pair.shift (z : Pair u v) (k : Nat) : Pair u v :=
  { z with
    base := z.base+36*k
    large := Nat.le_trans z.large (Nat.le_add_right _ _)
    aligned := Nat.dvd_add z.aligned (Nat.dvd_mul_right _ _)
    after := Nat.le_trans z.after (Nat.le_add_right _ _) }

private theorem Pair.shift_flag (z : Pair u v) (k i : Nat) :
    (z.shift k).flag i = z.flag (36*k+i) := by
  simp only [flag,shift,show z.base+36*k+34+i = z.base+34+(36*k+i) by omega]

private theorem one {f : Nat → Nat} {i : Nat} (hi : i < 32) (h : f (a+i) = 1) :
    1 ≤ total f a 36 := by
  have z := total_add f a i (35-i+1)
  rw [show i+(35-i+1)=36 by omega,
    show total f (a+i) (35-i+1) = f (a+i)+total f (a+i+1) (35-i) by rfl,h] at z
  omega

/-- Each nonzero error pair appears at least k times over 36*k
successive joint observations whenever both histories persist. -/
theorem count (hx : ¬ x.Stable (62+36*k)) (hy : ¬ y.Stable (62+36*k))
    (nz : p = true ∨ q = true) : k ≤ total (hits x y p q) 0 (36*k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have old {u v : Nat} {z : Pair u v} (h : ¬ z.Stable (62+36*(k+1))) :
        ¬ z.Stable (62+36*k) ∧ ¬ (z.shift k).Stable 62 := by
      refine ⟨fun e => h (SameFrom.later e (by omega)),fun e => h ?_⟩
      change SameFrom _ _ (z.base+36*k+62) at e
      exact e.later (by omega)
    have prev := ih (old hx).1 (old hy).1
    obtain ⟨i,hi,h₁,h₂⟩ := full (old hx).2 (old hy).2 p q nz
    rw [Pair.shift_flag] at h₁ h₂
    have tile : 1 ≤ total (hits x y p q) (36*k) 36 :=
      one hi (by simp only [hits,ite_eq_left (And.intro h₁ h₂)])
    rw [Nat.mul_succ,total_add,Nat.zero_add]
    omega

end IMark.Long.Cross
