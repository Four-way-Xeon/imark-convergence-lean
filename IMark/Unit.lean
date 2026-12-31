import IMark.Bound

/-!
# Subtract one with any nonempty finite set of exact divisors

A position congruent to 1 modulo a common multiple has no division
followers. This short proof is independent of the more general treatment
of a subtraction of size `s`.
-/

namespace IMark

variable {M d : Nat} {D : List Nat}

theorem reachable_one (hd : 0 < d) : Reachable 1 d := by
  intro a
  have h := Nat.mod_lt a hd
  refine ⟨d - a % d, by omega, by omega, ?_⟩
  rw [Nat.mul_one]
  refine ⟨a / d + 1, ?_⟩
  rw [Nat.mul_succ]
  have := Nat.mod_add_div a d
  omega

/-- No restrictions on the number of divisors, their parity, or common factors. -/
theorem runBound_one (hM : 0 < M) (hdiv : ∀ b ∈ D, b ∣ M) :
    RunBound 1 D (M - 1) := by
  intro x
  by_cases hx : x = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp [hx, gate_iff]
  by_cases hx1 : x = 1
  · refine ⟨0, Nat.zero_le _, ?_⟩
    intro hg
    obtain ⟨b, _, hb, _, bd, _⟩ := gate_iff.mp hg
    simp only [hx1, Nat.zero_mul, Nat.add_zero] at bd
    have := Nat.le_of_dvd (by decide : 0 < 1) bd
    omega
  obtain ⟨j, hj, hjM, hjdiv⟩ := reachable_one hM (x - 2)
  refine ⟨j - 1, by omega, ?_⟩
  rintro hg
  obtain ⟨b, hb, hb', _, bd, _⟩ := gate_iff.mp hg
  simp only [Nat.mul_one] at bd hjdiv
  have hprev : b ∣ x - 2 + j := Nat.dvd_trans (hdiv b hb) hjdiv
  -- A multiple plus one is never a multiple of the same b > 1.
  have hdiff : b ∣ 1 := by
    have := Nat.dvd_sub bd hprev
    have he : x + (j - 1) - (x - 2 + j) = 1 := by omega
    rwa [he] at this
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiff
  omega

/-- A convenient, computable common multiple. -/
def period : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.lcm d (period ds)

theorem dvd_period (hd : d ∈ D) : d ∣ period D := by
  induction D with
  | nil => simp at hd
  | cons x xs ih =>
    rw [period]
    rcases List.mem_cons.mp hd with rfl | ht
    · exact Nat.dvd_lcm_left ..
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_lcm_right ..)

theorem period_pos (h : ∀ b ∈ D, 1 < b) : 0 < period D := by
  induction D with
  | nil => decide
  | cons x xs ih =>
    rw [period]
    have hx := h x (by simp)
    have hy := ih (fun b hb => h b (by simp [hb]))
    exact Nat.lcm_pos (by omega) hy

/-- For any chosen divisor `d`, with `M = lcm D`, convergence takes at
most `d (M + 1) + M - 1` positions. The smallest divisor gives the
strongest bound of this form. -/
theorem subtract_one (h : ∀ b ∈ D, 1 < b) (hd : d ∈ D) :
    ConvergesIn 1 D (d * (period D + 1) + (period D - 1)) := by
  have hp := period_pos h
  have hbig := h d hd
  have hconv := convergence_of_runBound (by decide : 0 < 1) hd hbig
    (reachable_one (by omega)) (runBound_one hp (fun _ hb => dvd_period hb))
  rwa [Nat.mul_one, show period D - 1 + 2 = period D + 1 by omega] at hconv

end IMark
