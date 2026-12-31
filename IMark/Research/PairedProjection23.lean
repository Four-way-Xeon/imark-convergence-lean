import IMark.Research.PairedWindow23

/-!
# A common half-scale profile on five consecutive levels

The six input signals are unchanged by descent through the exact
thirds of a sufficiently aligned centre. The initial radius supplies a
million steps even at the last of the five levels. The half-centre
itself need not be even.
-/

namespace IMark.Long.Paired23

open Waves23 Signals

variable {X p i j : Nat}

private theorem expected_iff :
    expected p i = true ↔ ((i/2%5 = 2 ∨ i/2%5 = 3) ↔ i ∉ deviations p) := by
  unfold expected
  by_cases h₂ : i/2%5 = 2 <;> by_cases h₃ : i/2%5 = 3 <;>
    by_cases hm : i ∈ deviations p <;> simp [h₂,h₃,hm]

theorem profile (hd : 270 ∣ X) (h : Zone (X/2) 1000000)
    (he : ∀ i, Diff (X/2) i ↔ i ∈ deviations p) : HalfProfile X p := by
  intro i hl hu h2
  have hx := h.left
  rw [show (X+i-120)/2 = X/2+i/2-60 by omega,
    readout h (by omega) hl hu h2, he, expected_iff]

/-- Any prescribed finite depth is allowed with the corresponding
divisibility and radius hypotheses. -/
theorem profile_down (hd : 270*3^j ∣ X) (h : Zone (X/2) (1000000*3^j))
    (he : ∀ i, Diff (X/2) i ↔ i ∈ deviations p) : HalfProfile (X/3^j) p := by
  induction j generalizing X with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one,Nat.div_one] at hd h ⊢
    exact profile hd h he
  | succ j ih =>
    have hx : 270 ∣ X := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    have ht : 270*3^j ∣ X/3 := by
      apply Nat.dvd_div_of_mul_dvd
      rw [Nat.mul_comm 3,Nat.mul_assoc,← Nat.pow_succ]
      exact hd
    have hp : 0 < 3^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h
    have hs : Zone (X/3/2) (1000000*3^j) := h.third (by omega) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (3^j) 3, ← Nat.div_div_eq_div_mul]
    apply ih ht hs
    intro i
    rw [show X/3/2 = X/2/3 by omega]
    exact (diff_third (h.trim (by omega)) (by omega) i).symm.trans (he i)

/-- The same one of the eight candidate profiles works throughout
the first five levels of the tower. -/
theorem profiles (hd : 10*3^7 ∣ X) (h : Zone (X/2) 81000000) :
    ∃ p, p < 8 ∧ ∀ j, j < 5 → HalfProfile (X/3^j) p := by
  have hd' : 270*3^4 ∣ X := hd
  have hx : 270 ∣ X := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd'
  obtain ⟨p,hp,he⟩ := Signals.table (h.trim (by decide : 192000 ≤ 81000000)) (by omega)
  refine ⟨p,hp,?_⟩
  intro j hj
  have hdj := Nat.pow_dvd_pow 3 (by omega : j ≤ 4)
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j ≤ 4)
  exact profile_down (Nat.dvd_trans (Nat.mul_dvd_mul_left _ hdj) hd')
    (h.trim (Nat.mul_le_mul_left 1000000 hj')) he

end IMark.Long.Paired23
