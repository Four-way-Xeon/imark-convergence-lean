import IMark.Classification

/-!
# Spacing of zero-valued division options for subtraction by one

The same divisor cannot account for two gates less than four positions
apart. Hence two divisors permit at most two consecutive gates, and
three divisors permit at most three.
-/

namespace IMark

variable {d e b x y z u v : Nat} {D : List Nat}

/-- A specified divisor witnessing a gate. -/
def Via (D : List Nat) (m d : Nat) : Prop :=
  d ∈ D ∧ 1 < d ∧ d ∣ m ∧ grundy 1 D (m / d) = 0

theorem Gate.via (h : Gate 1 D x) : ∃ d, Via D x d := by
  obtain ⟨d, hd, hd', _, hdv, hz⟩ := gate_iff.mp h
  exact ⟨d, hd, hd', hdv, hz⟩

theorem Via.separate (hp : Via D x u) (hq : Via D y v)
    (hxy : x < y) (hclose : y < x + 4) : u ≠ v := by
  rintro rfl
  obtain ⟨_, hu, hx, hz⟩ := hp
  obtain ⟨_, _, hy, hw⟩ := hq
  have he := Nat.mul_div_cancel' hx
  have hf := Nat.mul_div_cancel' hy
  have hlt : x / u < y / u := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_left u (show y / u ≤ x / u by omega)
    omega
  have hns := next_nonzero (by decide : 0 < 1) hz
  have hneq : y / u ≠ x / u + 1 := by
    intro h
    exact hns (h ▸ hw)
  have hgap := Nat.mul_le_mul_left u (show x / u + 2 ≤ y / u by omega)
  rw [Nat.mul_add] at hgap
  omega

theorem runBound_two (d e : Nat) : RunBound 1 [d, e] 2 := by
  intro x
  by_cases h0 : Gate 1 [d, e] x
  case neg => exact ⟨0, by decide, by simpa using h0⟩
  by_cases h1 : Gate 1 [d, e] (x + 1)
  case neg => exact ⟨1, by decide, h1⟩
  refine ⟨2, by decide, ?_⟩
  intro h2
  obtain ⟨u, hu⟩ := h0.via
  obtain ⟨v, hv⟩ := h1.via
  obtain ⟨w, hw⟩ := h2.via
  have := hu.separate hv (by omega) (by omega)
  have := hu.separate hw (by omega) (by omega)
  have := hv.separate hw (by omega) (by omega)
  simp only [Via, List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
  omega

theorem runBound_three (d e b : Nat) : RunBound 1 [d, e, b] 3 := by
  intro x
  by_cases h0 : Gate 1 [d, e, b] x
  case neg => exact ⟨0, by decide, by simpa using h0⟩
  by_cases h1 : Gate 1 [d, e, b] (x + 1)
  case neg => exact ⟨1, by decide, h1⟩
  by_cases h2 : Gate 1 [d, e, b] (x + 2)
  case neg => exact ⟨2, by decide, h2⟩
  refine ⟨3, by decide, ?_⟩
  intro h3
  obtain ⟨u, hu⟩ := h0.via
  obtain ⟨v, hv⟩ := h1.via
  obtain ⟨w, hw⟩ := h2.via
  obtain ⟨t, ht⟩ := h3.via
  have := hu.separate hv (by omega) (by omega)
  have := hu.separate hw (by omega) (by omega)
  have := hu.separate ht (by omega) (by omega)
  have := hv.separate hw (by omega) (by omega)
  have := hv.separate ht (by omega) (by omega)
  have := hw.separate ht (by omega) (by omega)
  simp only [Via, List.mem_cons, List.not_mem_nil, or_false] at hu hv hw ht
  omega

/-- Linear in the smaller divisor when it is listed first. -/
theorem two_divisors (hd : 1 < d) (e : Nat) : ConvergesIn 1 [d, e] (d * 4 + 2) := by
  simpa using convergence_of_runBound (by decide : 0 < 1) (by simp : d ∈ [d, e]) hd
    (reachable_one (by omega)) (runBound_two d e)

theorem three_divisors (hd : 1 < d) (e b : Nat) :
    ConvergesIn 1 [d, e, b] (d * 5 + 3) := by
  simpa using convergence_of_runBound (by decide : 0 < 1) (by simp : d ∈ [d, e, b]) hd
    (reachable_one (by omega)) (runBound_three d e b)

end IMark
