import IMark.Research.Matching

/-!
# Matching windows in the (1,4) game

The center must be nonzero, with no zero division follower.
If the heap one step to the left is zero, it obstructs a zero three
steps to the left via the third. Otherwise the heap four steps to
the left is zero, with the same effect via subtraction.
-/

namespace IMark.Long.Matching

open Tracks

instance rigid14 : Rigid 1 4 where
  pair := .inl ⟨rfl,rfl⟩
  initial := by
    intro n L t h ht small
    have hl := h.large
    have hd := h.dvd
    have h3 : value 1 4 (n-3) ≠ 0 := by
      by_cases z : value 1 4 (n-1) = 0
      · intro p
        apply quotient_ne (.inr rfl) (by omega) _ (h.thirdOne z)
        rwa [show 3*(n/3-1) = n-3 by omega]
      have z4 : value 1 4 (n-4) = 0 := by
        by_cases p : value 1 4 (n-4) = 0
        · exact p
        exact False.elim (h.no_gate (gate_of_ne (by decide) (by decide)
          (by omega) h.center p z))
      rw [show n-3 = n-4+1 by omega]
      exact add_u_ne (by decide) z4
    have z1 : value 1 4 (n+1) = 0 := by
      apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
      refine ⟨by rwa [show n+1-4 = n-3 by omega], by simpa using h.center, ?_⟩
      intro gate
      have := gate_dvd gate
      omega
    have cases_t : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases cases_t with rfl|rfl|rfl|rfl
    · simp [Ideal, h.center]
    · simp [Ideal, z1]
    · have h2 : value 1 4 (n+2) ≠ 0 := add_u_ne (by decide) z1
      simp [Ideal, h2]
    · have h3' : value 1 4 (n+3) ≠ 0 := by
        intro p
        apply quotient_ne (.inr rfl) (by omega) _ (h.plusOne rfl ht z1)
        rwa [show 3*(n/3+1) = n+3 by omega]
      simp [Ideal, h3']

end IMark.Long.Matching
