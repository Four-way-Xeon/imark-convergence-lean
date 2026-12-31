import IMark.Stride

/-! Subtraction by three, with exact division by two or three. -/

namespace IMark

namespace Three

private abbrev G := grundy 3 [2, 3]
private abbrev H := Gate 3 [2, 3]

theorem parity {x : Nat} (hx : ¬ 3 ∣ x) : G x = 0 ↔ x % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hs : x < 3
    · have h : x = 1 ∨ x = 2 := by omega
      rcases h with rfl | rfl <;> decide +kernel
    rw [grundy_zero (by decide) (by omega), ne_eq, ih (x - 3) (by omega) (by omega)]
    constructor
    · intro h
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      intro hg
      obtain ⟨d, hd, _, _, hv, _⟩ := gate_iff.mp hg
      simp at hd
      rcases hd with rfl | rfl <;> omega

private theorem off_class {a : Nat} (ha : ¬ 3 ∣ a) : ¬ Rising 3 [2, 3] a 8 := by
  intro h
  let i := (a + 1) % 4 + 1
  have hi : 1 ≤ i ∧ i ≤ 4 ∧ (a + i * 3) % 4 = 2 := by unfold i; omega
  have hg : H (a + i * 3) := gate_iff.mpr
    ⟨2, by decide, by decide, by omega, by omega, (parity (by omega)).mpr (by omega)⟩
  obtain ⟨d, hd, _, _, hv, _⟩ :=
    gate_iff.mp (h i (i + 1) (by omega) (by omega) (by omega) hg)
  simp at hd
  rcases hd with rfl | rfl <;> omega

private theorem options {x : Nat} (h : H (3 * x)) :
    G x = 0 ∨ (2 ∣ x ∧ G (3 * (x / 2)) = 0) := by
  obtain ⟨d, hd, _, _, hv, hz⟩ := gate_iff.mp h
  simp at hd
  rcases hd with rfl | rfl
  · right
    refine ⟨by omega, ?_⟩
    rwa [show 3 * x / 2 = 3 * (x / 2) by omega] at hz
  · left
    simpa using hz

private theorem even_nonmultiple {x : Nat} (hx : ¬ 3 ∣ x) (he : x % 2 = 0)
    (h : H (3 * x)) : G (3 * (x / 2)) = 0 := by
  rcases options h with h0 | h2
  · have := (parity hx).mp h0
    omega
  · exact h2.2

/-- An anchor congruent to 1 modulo 6 would force two zero values
at distance three through the halving options. -/
private theorem first {a x : Nat} (h : Rising 3 [2, 3] (3 * a) 8)
    (hx : x % 6 = 1) (lo : a < x) (hi : x + 3 ≤ a + 8) : False := by
  have hg : H (3 * x) := gate_mul (by decide) (by decide) (by omega)
    ((parity (by omega)).mpr (by omega))
  have h1 := even_nonmultiple (by omega) (by omega)
    (h.scaled (y := x + 1) lo (by omega) (by omega) hg)
  have h3 := even_nonmultiple (by omega) (by omega)
    (h.scaled (y := x + 3) lo (by omega) (by omega) hg)
  rw [show 3 * ((x + 3) / 2) = 3 * ((x + 1) / 2) + 3 by omega] at h3
  exact next_nonzero (by decide) h1 h3

/-- At the other anchor (5 modulo 6), both possible causes for the
next gate conflict with a forced zero three steps further down. -/
private theorem second {a x : Nat} (h : Rising 3 [2, 3] (3 * a) 8)
    (hx : x % 6 = 5) (lo : a < x) (hi : x + 4 ≤ a + 8) : False := by
  have hg : H (3 * x) := gate_mul (by decide) (by decide) (by omega)
    ((parity (by omega)).mpr (by omega))
  have h3 := even_nonmultiple (by omega) (by omega)
    (h.scaled (y := x + 3) lo (by omega) (by omega) hg)
  have h4 := options (h.scaled (y := x + 4) lo (by omega) (by omega) hg)
  rcases options (h.scaled (y := x + 1) lo (by omega) (by omega) hg) with h1 | h1
  · have hn := next_nonzero (by decide) h1
    rcases h4 with h4 | h4
    · exact hn h4
    · omega
  · rw [show 3 * ((x + 3) / 2) = 3 * ((x + 1) / 2) + 3 by omega] at h3
    exact next_nonzero (by decide) h1.2 h3

theorem bound : ConvergesIn 3 [2, 3] 24 := by
  apply convergence_of_no_rise (c := 8) (by decide) (by decide)
  intro a h
  by_cases ha : 3 ∣ a
  case neg => exact off_class ha h
  obtain ⟨k, rfl⟩ := ha
  by_cases hk : 1 ≤ k % 6 ∧ k % 6 ≤ 4
  · exact second (x := 6 * (k / 6) + 5) h (by omega) (by omega) (by omega)
  · exact first (x := 6 * ((k + 5) / 6) + 1) h (by omega) (by omega) (by omega)

end Three
end IMark
