import IMark.Classification

/-! Working in a single residue class when the subtraction exceeds one. -/

namespace IMark

variable {a c s x y : Nat} {D : List Nat}

theorem Rising.scaled (h : Rising s D (s * a) c)
    (lo : a < x) (mid : x ≤ y) (hi : y ≤ a + c) (hg : Gate s D (s * x)) :
    Gate s D (s * y) := by
  have hp := h (x - a) (y - a) (by omega) (by omega) (by omega)
  rw [Nat.mul_comm (x - a), Nat.mul_comm (y - a), ← Nat.mul_add,
    ← Nat.mul_add, Nat.add_sub_cancel' (by omega : a ≤ x),
    Nat.add_sub_cancel' (by omega : a ≤ y)] at hp
  exact hp hg

/-- The odd part is identical for D = {2,3} and D = {3,4}. -/
private theorem div_odd (hD : D = [2, 3] ∨ D = [3, 4]) (hx : x % 2 = 1)
    (hd : s ∈ D) (hv : s ∣ x) : s = 3 := by
  rcases hD with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;> omega

theorem odd_zero (hD : D = [2, 3] ∨ D = [3, 4]) (hx : x % 2 = 1) :
    grundy 2 D x = 0 ↔ x % 4 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h1 : x = 1
    · subst x
      rcases hD with rfl | rfl <;> decide +kernel
    rw [grundy_zero (by decide) (by omega), ne_eq, ih (x - 2) (by omega) (by omega)]
    constructor
    · intro h
      omega
    · intro h
      refine ⟨by omega, ?_⟩
      intro hg
      obtain ⟨d, hd, _, _, hv, hz⟩ := gate_iff.mp hg
      have he := div_odd hD hx hd hv
      subst d
      have := (ih (x / 3) (by omega) (by omega)).mp hz
      omega

/-- The next six positions on an odd progression include a number
congruent to 3 modulo 12, a gate followed by a non-gate. -/
theorem no_rise_odd (hD : D = [2, 3] ∨ D = [3, 4]) (ha : a % 2 = 1)
    (hc : 7 ≤ c) : ¬ Rising 2 D a c := by
  intro h
  let i := 6 * (((a - 1) / 2 + 5) / 6) + 1 - (a - 1) / 2
  have hi : 1 ≤ i ∧ i ≤ 6 ∧ (a + i * 2) % 12 = 3 := by unfold i; omega
  have hd : 3 ∈ D := by rcases hD with rfl | rfl <;> decide
  have hg : Gate 2 D (a + i * 2) := by
    exact gate_iff.mpr ⟨3, hd, by decide, by omega, by omega,
      (odd_zero hD (by omega)).mpr (by omega)⟩
  have ht := h i (i + 1) (by omega) (by omega) (by omega) hg
  obtain ⟨d, hmem, _, _, hv, _⟩ := gate_iff.mp ht
  have := div_odd hD (by omega) hmem hv
  subst d
  omega

/-- A forced gate every four even positions, followed within three
steps by a non-gate. -/
theorem bound2_23 : ConvergesIn 2 [2, 3] 14 := by
  apply convergence_of_no_rise (c := 7) (by decide) (by decide)
  intro a h
  by_cases ha : a % 2 = 1
  · exact no_rise_odd (Or.inl rfl) ha (by decide) h
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
  let x := 4 * ((k + 3) / 4) + 1
  have hx : k < x ∧ x ≤ k + 4 ∧ x % 4 = 1 := by unfold x; omega
  have hg := gate_mul (by decide : 2 ∈ [2, 3]) (by decide) (show 0 < x by omega)
    ((odd_zero (Or.inl rfl) (by omega)).mpr (by omega))
  have h3 : 3 ∣ x + 2 := by
    have ht := h.scaled (y := x + 2) (by omega) (by omega) (by omega) hg
    obtain ⟨d, hd, _, _, hv, hz⟩ := gate_iff.mp ht
    simp at hd
    rcases hd with rfl | rfl
    · have := (odd_zero (Or.inl rfl) (by omega)).mp hz
      omega
    · omega
  have force (y : Nat) (hy : x < y) (hy' : y ≤ x + 3) (hn : ¬ 3 ∣ y) :
      grundy 2 [2, 3] y = 0 := by
    have ht := h.scaled (y := y) (by omega) (by omega) (by omega) hg
    obtain ⟨d, hd, _, _, hv, hz⟩ := gate_iff.mp ht
    simp at hd
    rcases hd with rfl | rfl
    · simpa using hz
    · omega
  exact next_nonzero (by decide) (force (x + 1) (by omega) (by omega) (by omega))
    (force (x + 3) (by omega) (by omega) (by omega))

end IMark
