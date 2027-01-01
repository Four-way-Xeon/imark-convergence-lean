import IMark.Research.SixWavesSharpWindows

/-!
# The division value two at the right edge of the long gap

At heap 12z-6 the true third in the scaled game has value two.
We use the previous band (w = z/6) once, to determine a zero
at cell 2z-12. All subsequent calculations use the current band.
-/

namespace IMark.Long.SixWaves.Sharp
local notation "G" => value 3 15
variable {z w n : Nat}

private theorem lower (p : Band w) (e : z = 6*w) : Z (2*z-12) := by
  have := p.large
  have := p.mult
  exact real_middle (by omega) (by omega)
    (no_double (by omega) (by omega) (p.middle (by omega) (by omega) (by omega) (by omega)))
    (avoid_third (by omega) (by omega) (p.middle (by omega) (by omega) (by omega) (by omega)))

private theorem upper (h : Band z) : Z (4*z-12) := by
  have := h.large
  have := h.mult
  exact real_middle (by omega) (by omega)
    (inner h (by omega) (by omega) (by omega))
    (no_double (by omega) (by omega) (h.high _ (by omega) (by omega) (by omega)))

private theorem lower_one (p : Band w) (e : z = 6*w) : G (3*(2*z-1)) = 1 := by
  have h : Band z := e.symm ▸ p.grow
  have := h.large
  have := h.mult
  have real₀ := real_follows (u := 3) (v := 15) (by decide) (by decide) 0
  have l : G (3*(2*z-7)) = 1 := by
    apply one real₀ (by omega) (by omega) (unit_odd (by omega) (by omega))
    · have zero := lower p e
      unfold Z at zero
      rw [show 2*z-7-5=2*z-12 by omega,zero]
      decide
    have v : Z (2*z-7-1) := h.middle (by omega) (by omega) (by omega) (by omega)
    unfold Z at v
    rw [v]
    decide
  have r : G (3*(2*z-6)) ≠ 1 := by
    have ne := mex_not_mem [G (3*(2*z-6-5)), G (3*(2*z-6-1)), G (3*((2*z-6)/2)), G (2*z-6)]
    rw [← even_rule (n := 2*z-6) real₀ (by omega) (by omega),
      show 2*z-6-1=2*z-7 by omega,l] at ne
    intro eq
    exact ne (by rw [eq]; simp)
  apply one real₀ (by omega) (by omega) (unit_odd (by omega) (by omega))
  · rwa [show 2*z-1-5=2*z-6 by omega]
  have v : Z (2*z-1-1) := h.middle (by omega) (by omega) (by omega) (by omega)
  unfold Z at v
  rw [v]
  decide

private theorem upper_one (h : Band z) : G (3*(4*z-7)) = 1 := by
  have := h.large
  have := h.mult
  have real₀ := real_follows (u := 3) (v := 15) (by decide) (by decide) 0
  apply one real₀ (by omega) (by omega) (unit_odd (by omega) (by omega))
  · have v := upper h
    unfold Z at v
    rw [show 4*z-7-5=4*z-12 by omega,v]
    decide
  exact avoid_one real₀ (by omega) (by omega) (by omega) (.inr (by omega))

theorem two (p : Band w) (e : z = 6*w) : G (12*z-6) = 2 := by
  have h : Band z := e.symm ▸ p.grow
  have := h.large
  have := h.mult
  have real₀ := real_follows (u := 3) (v := 15) (by decide) (by decide) 0
  have u := h.after
  unfold Z at u
  rw [show 12*z-6=3*(4*z-2) by omega,even_rule real₀ (by omega) (by omega),
    show 4*z-2-5=4*z-7 by omega,upper_one h,show 4*z-2-1=4*z-3 by omega,u,
    show (4*z-2)/2=2*z-1 by omega,lower_one p e,
    unit_one (n := 4*z-2) (by omega) (by omega) (.inl (by omega))]
  decide

end IMark.Long.SixWaves.Sharp
