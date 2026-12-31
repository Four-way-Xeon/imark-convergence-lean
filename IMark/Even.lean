import IMark.Classification

/-! The exceptional nested-divisor pair {2,4}. -/

namespace IMark

private theorem odd_off (j : Nat) : ¬ Gate 1 [2, 4] (2 * j + 1) := by
  intro hg
  obtain ⟨d, hd, _, _, hv, _⟩ := gate_iff.mp hg
  simp at hd
  rcases hd with rfl | rfl <;> omega

/-- Every odd heap from five onwards has value zero. -/
theorem odd_zero24 (k : Nat) : grundy 1 [2, 4] (5 + 2 * k) = 0 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    apply (grundy_zero (by decide) (by omega)).mpr
    constructor
    · rw [show 5 + 2 * (k + 1) - 1 = 5 + 2 * k + 1 by omega]
      exact next_nonzero (by decide) ih
    · rw [show 5 + 2 * (k + 1) = 2 * (k + 3) + 1 by omega]
      exact odd_off _

theorem bound24 : ConvergesIn 1 [2, 4] 5 := by
  apply convergence_of_no_rise (c := 5) (by decide) (by decide)
  intro a h
  have hit : ∃ j, a < 2 * j ∧ 2 * j ≤ a + 4 ∧ Gate 1 [2, 4] (2 * j) := by
    have hz : grundy 1 [2, 4] 2 = 0 := by decide +kernel
    by_cases h4 : a < 4
    · exact ⟨2, by omega, by omega, gate_mul (by decide) (by decide) (by decide) hz⟩
    by_cases h8 : a < 8
    · exact ⟨4, by omega, by omega, gate_mul (d := 4) (by decide) (by decide) (by decide) hz⟩
    let k := (a - 6) / 4
    exact ⟨5 + 2 * k, by unfold k; omega, by unfold k; omega,
      gate_mul (by decide) (by decide) (by omega) (odd_zero24 k)⟩
  obtain ⟨j, hlo, hhi, hg⟩ := hit
  have h' := h (2 * j - a) (2 * j - a + 1) (by omega) (by omega) (by omega)
  rw [Nat.mul_one, Nat.mul_one, ← Nat.add_assoc, show a + (2 * j - a) = 2 * j by omega] at h'
  exact odd_off j (h' hg)

end IMark
