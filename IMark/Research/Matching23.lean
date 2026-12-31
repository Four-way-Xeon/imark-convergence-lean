import IMark.Research.Matching

/-!
# Matching windows in the (2,3) game

The half and third agree at offset -1 only in the directions needed
to rule out a zero there. A zero at -4 would propagate to the half
and prevent the zero at -8 forced by the local recurrence.
-/

namespace IMark.Long.Matching

open Tracks

variable {n L : Nat}

private theorem Dominated.one (h : Dominated 2 3 n L) : value 2 3 (n-1) ≠ 0 := by
  have hl := h.large
  have hd := h.dvd
  intro z
  apply h.no_gate (gate_of_ne (by decide) (by decide) (by omega) h.center _ _)
  · rw [show n-3 = 3*(n/3-1) by omega]
    exact fun p => quotient_ne (.inr rfl) (by omega) p (h.thirdOne z)
  · rw [show n-2 = 2*(n/2-1) by omega]
    exact fun p => quotient_ne (.inl rfl) (by omega) p ((h.halfOne rfl).mpr z)

private theorem Dominated.two (h : Dominated 2 3 n L) : value 2 3 (n-2) = 0 := by
  have hl := h.large
  have hd := h.dvd
  by_cases z : value 2 3 (n-2) = 0
  · exact z
  have z3 : value 2 3 (n-3) = 0 := by
    by_cases e : value 2 3 (n-3) = 0
    · exact e
    exact False.elim (h.no_gate (gate_of_ne (by decide) (by decide) (by omega) h.center e z))
  have h5 := sub_u_ne (by decide) (by omega) z3
  have z4 : value 2 3 (n-4) = 0 := by
    by_cases e : value 2 3 (n-4) = 0
    · exact e
    have g := gate_of_ne (by decide) (by decide) (by omega) z
      (by rwa [show n-2-3 = n-3-2 by omega]) (by rwa [show n-2-2 = n-4 by omega])
    rcases gate_cases g with ⟨_, y⟩ | ⟨_, _⟩
    · apply False.elim
      apply h.one ((h.halfOne rfl).mp _)
      rwa [show n/2-1 = (n-2)/2 by omega]
    · omega
  have h7 := sub_v_ne (by decide) (by omega) z4
  have h8 : value 2 3 (n-8) ≠ 0 := by
    rw [show n-8 = 2*(n/2-4) by omega]
    exact fun p => quotient_ne (.inl rfl) (by omega) p (h.halfFour rfl z4)
  have g := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h5
    (by rwa [show n-3-2-3 = n-8 by omega]) (by rwa [show n-3-2-2 = n-4-3 by omega]))
  omega

instance rigid23 : Rigid 2 3 where
  pair := .inr ⟨rfl, rfl⟩
  initial := by
    intro n L t h ht small
    have hl := h.large
    have hd := h.dvd
    have h1 : value 2 3 (n+1) ≠ 0 := by
      rw [show n+1 = n-2+3 by omega]
      exact add_v_ne (by decide) h.two
    have off : ∀ d, d = 2 ∨ d = 3 → d ≤ L → value 2 3 (n/d+1) ≠ 0 := by
      intro d hdiv hb z
      obtain ⟨j,hj,hp,hz⟩ := h.earlier d hdiv 1 (by decide)
        (by omega) (by unfold Ideal; decide) z
      unfold Ideal at hp
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · exact h.center hz
      · exact h1 hz
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases cases_t with rfl|rfl|rfl|rfl
    · simp [Ideal, h.center]
    · simp [Ideal, h1]
    · refine iff_of_true ?_ (by unfold Ideal; decide)
      apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
      refine ⟨by rw [show n+2-3 = n-1 by omega]; exact h.one,
        by simpa using h.center, ?_⟩
      intro g
      rcases gate_cases g with ⟨_,z⟩ | ⟨_,_⟩
      · apply off 2 (.inl rfl) ht
        rwa [show n/2+1 = (n+2)/2 by omega]
      · omega
    · refine iff_of_true ?_ (by unfold Ideal; decide)
      apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
      refine ⟨by simpa using h.center, by simpa using h1, ?_⟩
      intro g
      rcases gate_cases g with ⟨_,_⟩ | ⟨_,z⟩
      · omega
      · apply off 3 (.inr rfl) ht
        rwa [show n/3+1 = (n+3)/3 by omega]

end IMark.Long.Matching
