import IMark.Spacing

/-!
# The extremal configuration

If the bound d(r+2)+r cannot be improved by one using falling edges,
the lower interval must have r+1 nonzero values followed by a zero.
It contains r consecutive gates, and so does the upper interval.
-/

namespace IMark

variable {a c d r : Nat} {D : List Nat}

theorem extremal (h : Rising 1 D a c) (hr : RunBound 1 D r) (hd : d ∈ D)
    (hd' : 1 < d) (hc : c + 1 = d * (r + 2) + r) :
    ∃ q, (∀ i, 1 ≤ i → i ≤ r → Gate 1 D (q + i)) ∧
      grundy 1 D (q + (r + 1)) = 0 ∧
      ∀ j, j < r → Gate 1 D (d * (q + (r + 1)) + j) := by
  have hp : 0 < d := by omega
  have h1 : d * (r + 1) = d * r + d := Nat.mul_succ _ _
  have h2 : d * (r + 2) = d * (r + 1) + d := Nat.mul_succ _ _
  obtain ⟨i, hi, hid, hdiv⟩ := reachable_one hp a
  have hshort := h.too_short hr (by decide) hd hd' hi hdiv
  have he : i = d := by omega
  rw [he, Nat.mul_one] at hdiv
  obtain ⟨q, hq⟩ := hdiv
  have hqpos : 0 < q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq
      omega
    omega
  have nonzero (k : Nat) (hk : k ≤ r) : grundy 1 D (q + k) ≠ 0 := by
    intro hz
    have hg := gate_mul hd hd' (show 0 < q + k by omega) hz
    rw [Nat.mul_add, ← hq, Nat.add_assoc] at hg
    have := Nat.mul_le_mul_left d hk
    have hoff := h.off hr (i := d + d * k) (by omega) (by omega)
    rw [Nat.mul_one] at hoff
    exact hoff hg
  have hzero : grundy 1 D (q + (r + 1)) = 0 := by
    obtain ⟨j, hj, hz⟩ := hr.zero_near (by decide) q
    rw [Nat.mul_one] at hz
    have : r < j := by
      apply Classical.byContradiction
      intro hn
      exact nonzero j (by omega) hz
    rwa [show j = r + 1 by omega] at hz
  refine ⟨q, ?_, hzero, ?_⟩
  · intro k hk hkr
    apply Classical.byContradiction
    intro hn
    apply nonzero k hkr
    apply (grundy_zero (by decide) (by omega)).mpr
    rw [show q + k - 1 = q + (k - 1) by omega]
    exact ⟨nonzero _ (by omega), hn⟩
  · intro j hj
    have hg := gate_mul hd hd' (show 0 < q + (r + 1) by omega) hzero
    have ht : d * (q + (r + 1)) = a + d * (r + 2) := by
      rw [Nat.mul_add, ← hq]
      omega
    rw [ht] at hg ⊢
    have hup := h (d * (r + 2)) (d * (r + 2) + j) (by omega) (by omega) (by omega)
    simp only [Nat.mul_one] at hup
    rw [Nat.add_assoc]
    exact hup hg

theorem bound35 : ConvergesIn 1 [3, 5] 13 := by
  apply convergence_of_no_rise (c := 13) (by decide) (by decide)
  intro a h
  obtain ⟨q, lo, _, hi⟩ :=
    extremal h (runBound_two 3 5) (by decide : 3 ∈ [3, 5]) (by decide) (by decide)
  have divisor (m : Nat) (hm : Gate 1 [3, 5] m) : 3 ∣ m ∨ 5 ∣ m := by
    obtain ⟨u, hu, _, _, hd, _⟩ := gate_iff.mp hm
    simp at hu
    rcases hu with rfl | rfl <;> simp [hd]
  have h1 := divisor _ (lo 1 (by decide) (by decide))
  have h2 := divisor _ (lo 2 (by decide) (by decide))
  have h3 := divisor _ (hi 1 (by decide))
  omega

theorem bound235 : ConvergesIn 1 [2, 3, 5] 12 := by
  apply convergence_of_no_rise (c := 12) (by decide) (by decide)
  intro a h
  obtain ⟨q, lo, hz, hi⟩ :=
    extremal h (runBound_three 2 3 5) (by decide : 2 ∈ [2, 3, 5]) (by decide) (by decide)
  obtain ⟨u, hu⟩ := (lo 1 (by decide) (by decide)).via
  obtain ⟨v, hv⟩ := (lo 2 (by decide) (by decide)).via
  obtain ⟨w, hw⟩ := (lo 3 (by decide) (by decide)).via
  have huw := hu.separate hw (by omega) (by omega)
  obtain ⟨b, hb⟩ := (hi 1 (by decide)).via
  obtain ⟨e, he⟩ := (hi 2 (by decide)).via
  have he2 : e ≠ 2 := by
    rintro rfl
    exact next_nonzero (by decide) hz
      (by simpa [show (2 * (q + (3 + 1)) + 2) / 2 = q + (3 + 1) + 1 by omega] using he.2.2.2)
  simp only [Via, List.mem_cons, List.not_mem_nil, or_false] at hu hv hw hb he
  rcases hb.1 with rfl | rfl | rfl <;>
    rcases he.1 with rfl | rfl | rfl <;> try omega
  all_goals
    rcases hu.1 with rfl | rfl | rfl <;> rcases hw.1 with rfl | rfl | rfl <;> try omega
  all_goals rcases hv.1 with rfl | rfl | rfl <;> omega

end IMark
