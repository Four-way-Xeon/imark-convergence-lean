import IMark.Unit

/-!
# Arithmetic progressions of legal moves

A coprime divisor can be reached on every progression. In the other
direction, a progression of difference `s` can avoid all divisors
simultaneously at some point provided none divides `s`. We give the
elementary latter argument without using a prime factorization library.
-/

namespace IMark

variable {s d x M : Nat} {D : List Nat}

/-- A Bézout coefficient solves the linear congruence. -/
theorem reachable_of_gcd (hd : 0 < d) (h : Nat.gcd s d = 1) : Reachable s d := by
  intro a
  let u := (Nat.extendedGcd s d).coeffA
  let v := (Nat.extendedGcd s d).coeffB
  have he : (1 : Int) = s * u + d * v := by
    have hbez := Nat.extendedGcd_bezout s d
    rw [h] at hbez
    exact hbez
  let z : Int := -((a : Int) + s) * u
  have hlo := Int.emod_nonneg z (show (d : Int) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos z (show 0 < (d : Int) by omega)
  refine ⟨(z % d).toNat + 1, by omega, by omega, Int.ofNat_dvd.mp ?_⟩
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.toNat_of_nonneg hlo]
  refine ⟨((a : Int) + s) * v - z / d * s, ?_⟩
  rw [Int.emod_def]
  calc
    _ = ((a : Int) + s) * 1 + (z - d * (z / d)) * s := by grind
    _ = _ := by
      rw [he]
      generalize z / (d : Int) = w
      unfold z
      rw [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.neg_mul]
      rw [show ((a : Int) + s) * (s * u) = ((a : Int) + s) * u * s by ac_rfl,
        show ((a : Int) + s) * (d * v) = d * (((a : Int) + s) * v) by ac_rfl,
        show (d : Int) * w * s = d * (w * s) by ac_rfl]
      omega

/-- Split off factors of `M` shared with `x` until the remaining factor
`k` is coprime to `x`. Adding `k * s` then avoids every factor of `M`
when `x` and `s` are coprime. -/
private theorem avoid_coprime (x s M : Nat) (hM : 0 < M) (hc : Nat.gcd x s = 1) :
    ∃ k, k ∣ M ∧ Nat.gcd x k = 1 ∧ Nat.gcd (x + k * s) M = 1 := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases he : Nat.gcd x M = 1
    · exact ⟨M, Nat.dvd_refl _, he, by simpa using he⟩
    let g := Nat.gcd x M
    have hg : 1 < g := by
      have := Nat.gcd_pos_of_pos_right x hM
      unfold g
      omega
    have hgM : g ∣ M := Nat.gcd_dvd_right x M
    have hrec : 0 < M / g := Nat.div_pos (Nat.le_of_dvd hM hgM) (by omega)
    obtain ⟨k, hk, hkx, hkM⟩ := ih (M / g) (Nat.div_lt_self hM hg) hrec
    have heq : g * (M / g) = M := Nat.mul_div_cancel' hgM
    have hx : Nat.gcd (x + k * s) x = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_self_add_right, Nat.gcd_mul_right_right_of_gcd_eq_one hkx]
      exact hc
    have hsmall : Nat.gcd (x + k * s) g = 1 := by
      have hh := Nat.gcd_dvd_gcd_of_dvd_right (x + k * s) (show g ∣ x from Nat.gcd_dvd_left x M)
      rw [hx] at hh
      exact Nat.eq_one_of_dvd_one hh
    refine ⟨k, Nat.dvd_trans hk (show M / g ∣ M from ⟨g, by rw [Nat.mul_comm]; exact heq.symm⟩), hkx, ?_⟩
    calc
      Nat.gcd (x + k * s) M = Nat.gcd (x + k * s) (g * (M / g)) :=
        congrArg _ heq.symm
      _ = 1 := by rw [Nat.gcd_mul_right_right_of_gcd_eq_one hsmall, hkM]

/-- The gcd with the modulus can be made a divisor of the step size. -/
theorem progression_avoids (hs : 0 < s) (hM : 0 < M) (x : Nat) :
    ∃ i < M, Nat.gcd (x + i * s) M ∣ s := by
  let g := Nat.gcd x s
  let q := x / g
  let t := s / g
  have hx : g * q = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x s)
  have hst : g * t = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right x s)
  have hc : Nat.gcd q t = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_right hs
  obtain ⟨k, hk, hkq, hg⟩ := avoid_coprime q t M hM hc
  have hkm := Nat.le_of_dvd hM hk
  have hi : ∃ i < M, Nat.gcd (q + i * t) M = 1 := by
    by_cases he : k = M
    · exact ⟨0, hM, by simpa [he] using hkq⟩
    · exact ⟨k, by omega, hg⟩
  obtain ⟨i, hi, hcop⟩ := hi
  refine ⟨i, hi, ?_⟩
  have heq : x + i * s = g * (q + i * t) := by
    rw [Nat.mul_add, hx, Nat.mul_left_comm g i, hst]
  rw [heq, Nat.gcd_comm, Nat.gcd_mul_left_right_of_gcd_eq_one
    (show Nat.gcd M (q + i * t) = 1 by rw [Nat.gcd_comm]; exact hcop)]
  exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right x s)

/-- If no allowed divisor divides the subtraction size, all residue
classes regularly contain a position with no division options. -/
theorem runBound_of_not_dvd (hs : 0 < s) (hD : ∀ b ∈ D, 1 < b)
    (h : ∀ b ∈ D, ¬ b ∣ s) : RunBound s D (period D - 1) := by
  intro x
  obtain ⟨i, hi, hsmall⟩ := progression_avoids hs (period_pos hD) x
  refine ⟨i, by omega, ?_⟩
  intro hg
  obtain ⟨b, hb, _, _, hdiv, _⟩ := gate_iff.mp hg
  exact h b hb (Nat.dvd_trans (Nat.dvd_gcd hdiv (dvd_period hb)) hsmall)

theorem subtract_coprime (hs : 0 < s) (hD : ∀ b ∈ D, 1 < b)
    (h : ∀ b ∈ D, ¬ b ∣ s) (hd : d ∈ D) (hc : Nat.gcd s d = 1) :
    ConvergesIn s D ((d * (period D + 1) + (period D - 1)) * s) := by
  have hp := period_pos hD
  have hbig := hD d hd
  have hconv := convergence_of_runBound hs hd hbig
    (reachable_of_gcd (by omega) hc) (runBound_of_not_dvd hs hD h)
  rwa [show period D - 1 + 2 = period D + 1 by omega] at hconv

end IMark
