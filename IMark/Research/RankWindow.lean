import IMark.Research.ComplexityDriver

/-!
# Exact localization of a rank drop

The rank of a finite transformation counts its possible final memories.
If every width-W window has rank at most r+1, a longer interval drops
to rank r or less precisely when one contained width-(W+1) window does.
This extends the two-history splice argument to every finite rank and
every stream of memory updates.
-/

namespace IMark.Driven.RankWindow

open Endo IMark.Gaps

variable {M r W k n t a : Nat} {F : Nat → Endo M}

def Cap (F : Nat → Endo M) (r W : Nat) :=
  ∀ n, rank (steps F n W) ≤ r

/-- The bit at n tests W+1 updates, one more than the width in the cap. -/
def dropBit (F : Nat → Endo M) (r W n : Nat) :=
  decide (rank (steps F n (W+1)) ≤ r)

private theorem concat (F : Nat → Endo M) (n t k : Nat) :
    steps F n (t+k) = steps F (n+t) k ∘ steps F n t :=
  funext (steps_add F n t k)

theorem rank_inside (F : Nat → Endo M) (lo : n ≤ a) (hi : a+k ≤ n+t) :
    rank (steps F n t) ≤ rank (steps F a k) := by
  rw [show t = a-n+k+(n+t-(a+k)) by omega,concat,concat F n (a-n) k,
    Nat.add_sub_of_le lo]
  exact Nat.le_trans (rank_first _ _) (rank_last _ _)

/-- Once h is injective on the image of g, it is also injective on
the smaller image of g after any first map f. -/
private theorem splice (f g h : Endo M) (cap : rank g ≤ r+1) :
    rank (h ∘ (g ∘ f)) ≤ r ↔ rank (g ∘ f) ≤ r ∨ rank (h ∘ g) ≤ r := by
  refine ⟨?_,?_⟩
  · intro low
    by_cases short : rank (h ∘ g) ≤ r
    · exact .inr short
    have full : rank (h ∘ g) = rank g := by have := rank_first g h; omega
    have inject := compatible_iff.mpr full
    have sub : image (g ∘ f) ⊆ image g := by
      intro x hx
      obtain ⟨y,rfl⟩ := in_image.mp hx
      exact in_image.mpr ⟨f y,rfl⟩
    have keep : Compatible (g ∘ f) h :=
      fun x hx y hy => inject _ (sub hx) _ (sub hy)
    exact .inl (by rwa [compatible_iff.mp keep] at low)
  · rintro (left|right)
    · exact Nat.le_trans (rank_first _ _) left
    exact Nat.le_trans (rank_last f (h ∘ g)) right

private theorem next (h : Cap F (r+1) W) (n k : Nat) :
    rank (steps F n (W+1+(k+1))) ≤ r ↔
      rank (steps F n (W+1+k)) ≤ r ∨ dropBit F r W (n+k+1) = true := by
  rw [dropBit,decide_eq_true_eq,
    show W+1+(k+1) = ((k+1)+W)+1 by omega,
    show W+1+k = (k+1)+W by omega,concat,concat F n (k+1) W,
    concat F (n+k+1) W 1,Nat.add_assoc n k 1,Nat.add_assoc n (k+1) W]
  exact splice _ _ _ (h _)

theorem localize (h : Cap F (r+1) W) (n k : Nat) :
    rank (steps F n (W+1+k)) ≤ r ↔
      ∃ a, n ≤ a ∧ a ≤ n+k ∧ dropBit F r W a = true := by
  induction k with
  | zero =>
    constructor
    · exact fun low => ⟨n,Nat.le_refl _,Nat.le_refl _,decide_eq_true low⟩
    rintro ⟨a,lo,hi,yes⟩
    rw [show a = n by omega] at yes
    exact of_decide_eq_true yes
  | succ k ih =>
    rw [next h,ih]
    constructor
    · rintro (⟨a,lo,hi,yes⟩|yes)
      · exact ⟨a,lo,by omega,yes⟩
      exact ⟨n+k+1,by omega,by omega,yes⟩
    rintro ⟨a,lo,hi,yes⟩
    by_cases e : a = n+k+1
    · exact .inr (by rwa [e] at yes)
    exact .inl ⟨a,lo,by omega,yes⟩

/-- No loss in the excess width k. -/
theorem Cap.lower_iff (h : Cap F (r+1) W) (k : Nat) :
    Cap F r (W+1+k) ↔ Bounded (dropBit F r W) k :=
  forall_congr' (fun n => localize h n k)

theorem Cap.of_uniform (syn : Uniform F) (hr : 0 < r) (W : Nat) :
    ∃ k, Cap F r (W+1+k) := by
  obtain ⟨t,h⟩ := syn
  refine ⟨t,?_⟩
  intro n
  have low := (rank_one _).mpr (h (n+1) (by omega))
  exact Nat.le_trans (rank_inside _ (Nat.le_succ n) (by omega : n+1+t ≤ n+(W+1+t)))
    (Nat.le_trans low hr)

theorem Cap.uniform (h : Cap F 1 W) : Uniform F :=
  ⟨W,fun n _ => (rank_one _).mp (h n)⟩

end IMark.Driven.RankWindow
