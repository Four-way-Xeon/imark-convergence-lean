import IMark.Classification

/-!
# Two divisors and any fixed subtraction size

Four positions suffice to interrupt a run of gates. This argument
removes the non-divisibility assumption of `classification` when
there are only two divisors.
-/

namespace IMark

variable {a s d e : Nat} {D : List Nat}

private def Marks (s : Nat) (D : List Nat) (d x : Nat) : Prop :=
  d ∣ x ∧ grundy s D (x / d) = 0

/-- A single divisor cannot witness both ends of an edge of length d*s. -/
private theorem exclusive (hs : 0 < s) (hd : 0 < d) {x : Nat}
    (hx : Marks s D d x) : ¬ Marks s D d (x + d * s) := by
  rintro ⟨_, hy⟩
  rw [Nat.add_mul_div_left _ _ hd] at hy
  exact next_nonzero hs hx.2 hy

private theorem mark_cases (hD : ∀ b ∈ D, b = d ∨ b = e) {x : Nat}
    (h : Gate s D x) : Marks s D d x ∨ Marks s D e x := by
  obtain ⟨b, hb, _, _, hv, hz⟩ := gate_iff.mp h
  rcases hD b hb with rfl | rfl
  · exact Or.inl ⟨hv, hz⟩
  · exact Or.inr ⟨hv, hz⟩

/-- Take x not divisible by e. At x and x+e*s, only d could mark
a gate. Translating both by d*s forces two incompatible e-marks. -/
theorem rectangle_bound (hs : 0 < s) (hd : 0 < d) (he : 0 < e)
    (hne : ¬ e ∣ s) (hD : ∀ b ∈ D, b = d ∨ b = e) :
    RunBound s D (d + e + 1) := by
  intro a
  obtain ⟨i, hi, hx⟩ : ∃ i ≤ 1, ¬ e ∣ a + i * s := by
    by_cases ha : e ∣ a
    · refine ⟨1, by decide, ?_⟩
      rw [Nat.one_mul, ← Nat.dvd_add_iff_right ha]
      exact hne
    · exact ⟨0, by decide, by simpa using ha⟩
  let x := a + i * s
  apply Classical.byContradiction
  intro hn
  have gate (j : Nat) (hj : j ≤ d + e) : Gate s D (x + j * s) := by
    unfold x
    rw [Nat.add_assoc, ← Nat.add_mul]
    apply Classical.byContradiction
    exact fun h => hn ⟨i + j, by omega, h⟩
  have h0 : Gate s D x := by simpa using gate 0 (by omega)
  have bottom : Marks s D d x := (mark_cases hD h0).resolve_right (fun h => hx h.1)
  have top : Marks s D d (x + e * s) := by
    apply (mark_cases hD (gate e (by omega))).resolve_right
    intro h
    exact hx ((Nat.dvd_add_iff_left (Nat.dvd_mul_right e s)).mpr h.1)
  have right := (mark_cases hD (gate d (by omega))).resolve_left (exclusive hs hd bottom)
  have opposite : Gate s D (x + e * s + d * s) := by
    rw [Nat.add_assoc, ← Nat.add_mul]
    exact gate (e + d) (by omega)
  have last := (mark_cases hD opposite).resolve_left (exclusive hs hd top)
  rw [Nat.add_right_comm] at last
  exact exclusive hs he right last

private theorem from_two (hs : 0 < s) (hd : 1 < d) (he : 1 < e)
    (hD : ∀ b ∈ D, b = d ∨ b = e) (hem : e ∈ D) (hc : Nat.gcd s e = 1) :
    ConvergesIn s D ((e * (d + e + 1 + 2) + (d + e + 1)) * s) := by
  have hn : ¬ e ∣ s := by
    intro hv
    have : Nat.gcd s e = e := Nat.gcd_eq_right hv
    omega
  exact convergence_of_runBound hs hem he (reachable_of_gcd (by omega) hc)
    (rectangle_bound hs (by omega) (by omega) hn hD)

/-- Full classification for every singleton subtraction and every
pair of divisors, even if one of them divides the subtraction. -/
theorem classification_two (hs : 0 < s) (hd : 1 < d) (he : 1 < e) :
    (∃ c, PaperBound s [d, e] c) ↔ Nat.gcd s d = 1 ∨ Nat.gcd s e = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    apply Classical.byContradiction
    intro hn
    apply no_coprime_no_convergence hs _ c hc
    intro b hb
    simp at hb
    rcases hb with rfl | rfl <;> omega
  · rintro (h | h)
    · exact ⟨_, (from_two (D := [d, e]) hs he hd
        (by intro b hb; simp at hb; exact hb.symm) (by simp) h).paper⟩
    · exact ⟨_, (from_two (D := [d, e]) hs hd he
        (by intro b hb; simpa using hb) (by simp) h).paper⟩

end IMark
