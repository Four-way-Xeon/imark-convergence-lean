import IMark.Research.RayCharges

/-!
# Quantitative bounds on all finite slopes from a finite sample

Every finite slope controls every collection of separated exceptional
zeros, regardless of how late the ternary classification first holds.
An asymptotic lower bound for all prefixes follows on both branches.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density

variable {k p b u v : Nat}

private theorem g14 : Star 1 4 := .inl ⟨rfl,rfl⟩
private theorem g23 : Star 2 3 := .inr ⟨rfl,rfl⟩

theorem rate14 (h : Phase14.Tail.Law b) : Linear 1 4 (10*Phase14.Tail.seeds b) := by
  let N := 2*b+1
  apply linear_of_steps (u := 1) (v := 4) (a := 5*N) (s := 1)
    g14 (by unfold N; omega)
  intro j
  have z := Nat.le_mul_of_pos_right N (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have e := h.exact (n := N*3^j) (by unfold N at *; omega)
  rw [Nat.mul_assoc, show 2*(5*(N*3^j)) = 10*(N*3^j) by omega]
  omega

theorem rate23 (h : Rays.Law b) : Linear 2 3 (5*RayCounts.loss b) := by
  let N := 4*b+1
  apply linear_of_steps (u := 2) (v := 3) (a := 120*N) (s := 6)
    g23 (by unfold N; omega)
  intro j
  have z := Nat.le_mul_of_pos_right N (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have e := RayCounts.exact_count h (n := N*3^j) (by unfold N at *; omega)
  rw [Nat.mul_assoc, show 2*(120*(N*3^j)) = 240*(N*3^j) by omega]
  omega

theorem slope14 (s : Samples 1 4 k) (hp : Linear 1 4 p) :
    ∃ r, k ≤ r ∧ p = 10*r := by
  have fail : ¬ Pointwise 1 4 := fun h => hp.excludes (superlog g14 h)
  obtain ⟨_,h⟩ := Phase14.Tail.failure_iff.mp fail
  exact ⟨_,seeds14 s h,unique hp (rate14 h)⟩

theorem slope23 (s : Samples 2 3 k) (hp : Linear 2 3 p) :
    ∃ r, 3*k ≤ r ∧ p = 5*r := by
  have fail : ¬ Pointwise 2 3 := fun h => hp.excludes (superlog g23 h)
  obtain ⟨_,h⟩ := Phase23.failure_iff_rays.mp fail
  exact ⟨_,loss23 s h,unique hp (rate23 h)⟩

/-- An additive constant works for all exponents and all prefixes,
including the initial segment and prefixes ending between powers. -/
def Lower (u v p : Nat) : Prop :=
  ∃ C : Nat, ∀ j N : Nat, 3^j ≤ N → p*j + 5*count u v 0 N ≤ 2*N+7+C

theorem lower (g : Star u v) (rate : ∀ r, Linear u v r → p ≤ r) : Lower u v p := by
  by_cases h : Pointwise u v
  · obtain ⟨J,all⟩ := superlog g h p
    refine ⟨p*J,?_⟩
    intro j N hn
    have exactN := loss_eq g N
    rcases Nat.le_total J j with big|small
    · have e := all j big N hn
      rw [Nat.mul_succ] at e
      omega
    have := Nat.mul_le_mul_left p small
    omega
  obtain ⟨r,_,hr⟩ := linear_of_failure g h
  have le := rate _ hr
  obtain ⟨C,hc⟩ := hr
  refine ⟨C+7,?_⟩
  intro j N hn
  have hi : 3^j < 3^(j+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have e := (hc j (3^j) (Nat.le_refl _) hi).2
  have left := Nat.mul_le_mul_right j le
  have q := compare g hn
  have exactN := loss_eq g N
  omega

theorem lower14 (s : Samples 1 4 k) : Lower 1 4 (10*k) := by
  apply lower g14
  intro r h
  obtain ⟨_,_,_⟩ := slope14 s h
  omega

theorem lower23 (s : Samples 2 3 k) : Lower 2 3 (15*k) := by
  apply lower g23
  intro r h
  obtain ⟨_,_,_⟩ := slope23 s h
  omega

/-- Arbitrarily large separated samples rule out a finite slope. -/
theorem pointwise_of_samples (g : Star u v) (s : ∀ k, Samples u v k) :
    Pointwise u v := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨p,_,h⟩ := linear_of_failure g fail
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,_,_⟩ := slope14 (s (p+1)) h
    omega
  obtain ⟨_,_,_⟩ := slope23 (s (p+1)) h
  omega

end IMark.Long.OutcomeLoss.Direction
