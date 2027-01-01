import IMark.Research.SixWavesSharpUpper

/-!
# Exact minimum delays

F is the least offset at which every pair of legal histories agrees
forever on the entire game value. T is defined in the same way with
only zero versus nonzero observed. The existence proof uses the
pointwise convergence theorem. Both offsets are relative to a.
-/

namespace IMark.Long.SixWaves.Sharp
open Sparse Tracks
variable {a c z w t : Nat}

private theorem minimum {P : Nat → Prop} (h : ∃ c, P c) :
    ∃ c, P c ∧ ∀ b, P b → c ≤ b := by
  obtain ⟨c,hc⟩ := h
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases d : ∃ b, b < c ∧ P b
    · obtain ⟨b,l,p⟩ := d
      exact ih b l p
    refine ⟨c,hc,?_⟩
    intro b hb
    exact Nat.le_of_not_gt fun l => d ⟨b,l,hb⟩

private theorem project (h : FullBound 3 15 a c) : LocalBound 3 15 a c := by
  intro f g hf hg m hm
  rw [h f g hf hg m hm]

private theorem exists_full (a : Nat) : ∃ c, FullBound 3 15 a c := by
  obtain ⟨t,q⟩ := pointwise a
  exact ⟨t,fun f g hf hg i hi =>
    (q f hf.1 i (by omega)).trans (q g hg.1 i (by omega)).symm⟩

private theorem exists_local (a : Nat) : ∃ c, LocalBound 3 15 a c := by
  obtain ⟨t,q⟩ := exists_full a
  exact ⟨t,project q⟩

/-- Minimum full-value synchronization delay over all legal initial guesses. -/
noncomputable def F (a : Nat) := Classical.choose (minimum (exists_full a))

/-- Minimum outcome synchronization delay over all legal initial guesses. -/
noncomputable def T (a : Nat) := Classical.choose (minimum (exists_local a))

theorem full_iff : FullBound 3 15 a c ↔ F a ≤ c := by
  have h := Classical.choose_spec (minimum (exists_full a))
  change FullBound 3 15 a (F a) ∧ _ at h
  exact ⟨h.2 c, fun l f g hf hg m hm => h.1 f g hf hg m (by omega)⟩

theorem local_iff : LocalBound 3 15 a c ↔ T a ≤ c := by
  have h := Classical.choose_spec (minimum (exists_local a))
  change LocalBound 3 15 a (T a) ∧ _ at h
  exact ⟨h.2 c, fun l f g hf hg m hm => h.1 f g hf hg m (by omega)⟩

theorem outcome_le (a : Nat) : T a ≤ F a :=
  local_iff.mp (project (full_iff.mpr (Nat.le_refl _)))

theorem Done.bound (h : Done a t) : F a ≤ t-a :=
  full_iff.mp fun f g hf hg m hm =>
    (h f hf.1 m (by omega)).trans (h g hg.1 m (by omega)).symm

theorem plateau_of_done (h : Band z) (lo : start z ≤ a) (hi : a+30 ≤ 36*z)
    (tail : Done a (36*z-29)) : F a = 36*z-29-a ∧ T a = 36*z-29-a := by
  have low : 36*z-29-a ≤ T a := by
    apply Nat.le_of_not_gt
    intro too
    have q := (local_iff (a := a)).mpr (Nat.le_refl _)
    exact (last h).2 ((q _ _ (legal h lo) (real_legal (by decide) (by decide) a)
      (36*z-30) (by omega)).mp (last h).1)
  have := outcome_le a
  have := tail.bound
  omega

/-- A whole interval of starts has the same absolute deadline. -/
theorem plateau (k : Nat) (lo : start (scale k) ≤ a) (hi : a+92 ≤ 36*scale k) :
    F a = 36*scale k-29-a ∧ T a = 36*scale k-29-a :=
  plateau_of_done (band k) lo (by omega) (twelve (powers k) rfl hi)

theorem peak (k : Nat) :
    F (start (scale k)) = 12*scale k+117 ∧ T (start (scale k)) = 12*scale k+117 := by
  have := (band k).large
  have q := plateau k (Nat.le_refl _) (by unfold start; omega)
  rwa [show 36*scale k-29-start (scale k)=12*scale k+117 by unfold start; omega] at q

/-- The earlier all-one construction had this exact delay over all guesses. -/
theorem sample (k : Nat) :
    F (beginAt (scale k)) = 9*scale k-8 ∧ T (beginAt (scale k)) = 9*scale k-8 := by
  have := (band k).large
  have q := plateau (a := beginAt (scale k)) k (by unfold start beginAt; omega)
    (by unfold beginAt; omega)
  rwa [show 36*scale k-29-beginAt (scale k)=9*scale k-8 by unfold beginAt; omega] at q

theorem sharp (large : 7685 ≤ a) :
    2*F a ≤ a+380 ∧ (2*F a = a+380 ↔ ∃ k, a = start (scale k)) ∧
    (2*T a = a+380 ↔ ∃ k, a = start (scale k)) := by
  obtain ⟨k,t,tail,bound,eq⟩ := upper large
  have := tail.bound
  have := outcome_le a
  refine ⟨by omega,⟨fun e => ⟨k,eq (by omega)⟩,?_⟩,⟨fun e => ⟨k,eq (by omega)⟩,?_⟩⟩
  · rintro ⟨i,e⟩
    rw [e,(peak i).1]
    have := (band i).large
    unfold start
    omega
  rintro ⟨i,e⟩
  rw [e,(peak i).2]
  have := (band i).large
  unfold start
  omega

end IMark.Long.SixWaves.Sharp
