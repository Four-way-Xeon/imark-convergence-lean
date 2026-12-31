import IMark.Stride

/-!
# Subtract two, divide by three or four

On the even progression, write P(x) for a zero at heap 2x.
The critical implication is P(2t) → P(6t−1). It eliminates a possible
long interval without a falling edge just before a multiple of 24.
-/

namespace IMark.TwoFour

private def P (x : Nat) := grundy 2 [3, 4] (2 * x) = 0
private def H (x : Nat) := Gate 2 [3, 4] (2 * x)

variable {x t : Nat}

private theorem zero (hx : 0 < x) : P x ↔ ¬ P (x - 1) ∧ ¬ H x := by
  unfold P H
  rw [grundy_zero (by decide) (by omega), show 2 * x - 2 = 2 * (x - 1) by omega]

private theorem step (hx : P x) : ¬ P (x + 1) := by
  intro he
  exact ((zero (by omega)).mp he).1 (by simpa using hx)

private theorem options (h : H x) :
    (3 ∣ x ∧ P (x / 3)) ∨ (2 ∣ x ∧ grundy 2 [3, 4] (x / 2) = 0) := by
  obtain ⟨d, hd, _, _, hv, hz⟩ := gate_iff.mp h
  simp at hd
  rcases hd with rfl | rfl
  · left
    refine ⟨by omega, ?_⟩
    unfold P
    rwa [show 2 * x / 3 = 2 * (x / 3) by omega] at hz
  · right
    exact ⟨by omega, by rwa [show 2 * x / 4 = x / 2 by omega] at hz⟩

private theorem odd_free (hx : x % 2 = 1) (h3 : ¬ 3 ∣ x) : ¬ H x := by
  intro hh
  have := options hh
  omega

private theorem anchor (hx : x % 8 = 2) : H x := by
  apply gate_iff.mpr
  exact ⟨4, by decide, by decide, by omega, by omega,
    (odd_zero (Or.inr rfl) (by omega)).mpr (by omega)⟩

private theorem anchor_nonzero (hx : x % 8 = 2) : ¬ P x :=
  fun h => ((zero (by omega)).mp h).2 (anchor hx)

private theorem skip (hx : x % 2 = 0) (h3 : ¬ 3 ∣ x + 1)
    (hn : ¬ P x) : ¬ P (x + 2) := by
  apply step (x := x + 1)
  exact (zero (by omega)).mpr ⟨by simpa using hn, odd_free (by omega) h3⟩

private theorem skip14 (hx : x % 24 = 14) : ¬ P x := by
  have h0 := anchor_nonzero (x := x - 4) (by omega)
  have h2 := skip (by omega) (by omega) h0
  have h4 := skip (by omega) (by omega) h2
  rwa [show x - 4 + 2 + 2 = x by omega] at h4

private theorem skip20 (hx : x % 24 = 20) : ¬ P x := by
  have h0 := anchor_nonzero (x := x - 2) (by omega)
  have h2 := skip (by omega) (by omega) h0
  rwa [show x - 2 + 2 = x by omega] at h2

/-- If P(x−1) fails at a positive multiple of six, then P(x/3)
fails as well. The only hard case is the short chain ending at x−3. -/
private theorem third (hx : 0 < x) (h6 : 6 ∣ x) (h : ¬ P (x - 1)) : ¬ P (x / 3) := by
  have h2 : P (x - 2) := by
    apply Classical.byContradiction
    intro hn
    apply h
    exact (zero (by omega)).mpr ⟨by rwa [show x - 1 - 1 = x - 2 by omega],
      odd_free (by omega) (by omega)⟩
  have h4 : ¬ P (x - 4) := by
    have hcases : (x - 4) % 8 = 2 ∨ (x - 2) % 8 = 2 ∨
        (x - 4) % 24 = 14 ∨ (x - 4) % 24 = 20 := by
      have hx4 : x / 6 % 4 = 0 ∨ x / 6 % 4 = 1 ∨ x / 6 % 4 = 2 ∨ x / 6 % 4 = 3 := by omega
      rcases hx4 with h0 | h0 | h0 | h0 <;> omega
    rcases hcases with hh | hh | hh | hh
    · exact anchor_nonzero hh
    · exact False.elim (anchor_nonzero hh h2)
    · exact skip14 hh
    · exact skip20 hh
  have h3 : H (x - 3) := by
    apply Classical.byContradiction
    intro hn
    apply ((zero (by omega)).mp h2).1
    rw [show x - 2 - 1 = x - 3 by omega]
    exact (zero (by omega)).mpr ⟨by rwa [show x - 3 - 1 = x - 4 by omega], hn⟩
  rcases options h3 with hopt | hopt
  · have hnext := step hopt.2
    rwa [show (x - 3) / 3 + 1 = x / 3 by omega] at hnext
  · omega

/-- At least one of the gates before or at 24t must be present. -/
private theorem boundary (ht : 0 < t) :
    H (24 * t - 4) ∨ H (24 * t - 3) ∨ H (24 * t) := by
  by_cases h6 : P (6 * t - 1)
  · left
    apply gate_iff.mpr
    refine ⟨4, by decide, by decide, by omega, by omega, ?_⟩
    rwa [show 2 * (24 * t - 4) / 4 = 2 * (6 * t - 1) by omega]
  by_cases h8 : P (8 * t - 1)
  · right; left
    apply gate_iff.mpr
    refine ⟨3, by decide, by decide, by omega, by omega, ?_⟩
    rwa [show 2 * (24 * t - 3) / 3 = 2 * (8 * t - 1) by omega]
  right; right
  have hp : P (8 * t) := by
    apply (zero (by omega)).mpr
    refine ⟨h8, ?_⟩
    intro hg
    rcases options hg with h | h
    · exact third (by omega) (by omega) h8 h.2
    · apply third (by omega) (by omega) h6
      unfold P
      rw [show 2 * (6 * t / 3) = 8 * t / 2 by omega]
      exact h.2
  apply gate_iff.mpr
  refine ⟨3, by decide, by decide, by omega, by omega, ?_⟩
  rwa [show 2 * (24 * t) / 3 = 2 * (8 * t) by omega]

theorem bound : ConvergesIn 2 [3, 4] 18 := by
  apply convergence_of_no_rise (c := 9) (by decide) (by decide)
  intro a h
  by_cases ha : a % 2 = 1
  · exact no_rise_odd (Or.inr rfl) ha (by decide) h
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  let b := 8 * ((k + 6) / 8) + 2
  have hb : k < b ∧ b ≤ k + 8 ∧ b % 8 = 2 := by unfold b; omega
  have hg := anchor hb.2.2
  have next := h.scaled (x := b) (y := b + 1) (by omega) (by omega) (by omega) hg
  have h3 : 3 ∣ b + 1 := by
    have := options next
    omega
  by_cases hroom : b + 3 ≤ k + 9
  · have later := h.scaled (x := b) (y := b + 3) (by omega) (by omega) hroom hg
    exact odd_free (by omega) (by omega) later
  let t := (b - 2) / 24
  have ht : 0 < t ∧ b = 24 * t + 2 := by unfold t; omega
  have hn : ¬ H (b - 1) := odd_free (by omega) (by omega)
  apply hn
  rcases boundary ht.1 with h0 | h0 | h0
  · exact h.scaled (x := 24 * t - 4) (by omega) (by omega) (by omega) h0
  · exact h.scaled (x := 24 * t - 3) (by omega) (by omega) (by omega) h0
  · exact h.scaled (x := 24 * t) (by omega) (by omega) (by omega) h0

end IMark.TwoFour
