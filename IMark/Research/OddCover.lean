import IMark.Research.OddObstruction

/-!
# A subtraction family for every finite divisor set

Let M be any positive common multiple of the divisors. Take only odd
subtractions, covering all odd residues modulo 2M. This includes, for
example, every initial segment 1,3,...,2K-1 with K at least M.
-/

namespace IMark.Driven.Rules

variable {R : Rules} {M m n : Nat}

/-- A representative of every odd residue. No fixed representatives
are required. -/
def CoversOdds (R : Rules) (M : Nat) : Prop :=
  ∀ n, n%2 = 1 → ∃ s ∈ R.S, n%(2*M) = s%(2*M)

private theorem divisible_difference (h : n%m = M%m) (le : M ≤ n) : m ∣ n-M := by
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
  rw [show n-M = j*m-i*m by omega]
  exact (Nat.dvd_sub_iff_left (by omega) (Nat.dvd_mul_left _ _)).mpr (Nat.dvd_mul_left _ _)

theorem protected_of_cover (odd : ∀ s ∈ R.S, s%2 = 1) (full : R.CoversOdds M)
    (common : ∀ d ∈ R.D, d ∣ M) : R.Protected oddSide := by
  refine ⟨odd_switch odd,?_,?_⟩
  · intro n hn he
    have pos := R.positive
    simp [oddSide] at he
    obtain ⟨s,hs,eq⟩ := full (n-1) (by omega)
    have le := (R.steps_le _ hs).2
    have o := odd _ hs
    have dv := divisible_difference eq (by omega)
    refine ⟨s,hs,?_⟩
    intro d hd hit
    have small := Nat.dvd_trans (Nat.dvd_trans (common _ hd) (Nat.dvd_mul_left M 2)) dv
    have e : d ∣ 1 := by
      rw [show 1 = (n-s)-(n-1-s) by omega]
      exact Nat.dvd_sub hit small
    have := R.divs d hd
    have := Nat.le_of_dvd (by decide : 0 < 1) e
    omega
  · intro n hn he
    simp [oddSide] at he
    obtain ⟨s,hs,eq⟩ := full n he
    have le := (R.steps_le _ hs).2
    have dv := divisible_difference eq (by omega)
    refine ⟨s,hs,?_⟩
    intro d hd _
    have lt := R.divs d hd
    have e : 2*d ∣ n-s := Nat.dvd_trans
      (Nat.mul_dvd_mul (Nat.dvd_refl 2) (common _ hd)) dv
    obtain ⟨k,hk⟩ := e
    have even : (n-s)/d = 2*k := by
      rw [hk, Nat.mul_comm 2 d, Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega)]
    simp [oddSide,even]

theorem covers_of_initial (hm : 0 < M)
    (full : ∀ n, n%2 = 1 → n < 2*M → n ∈ R.S) : R.CoversOdds M := by
  intro n hn
  have small : n%(2*M) < 2*M := Nat.mod_lt _ (by omega)
  have eq : n%(2*M)%2 = 1 := by
    rw [Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 2 M)]
    exact hn
  exact ⟨_,full _ eq small,(Nat.mod_eq_of_lt small).symm⟩

theorem initial_odd_separation (hm : 0 < M)
    (odd : ∀ s ∈ R.S, s%2 = 1) (full : ∀ n, n%2 = 1 → n < 2*M → n ∈ R.S)
    (common : ∀ d ∈ R.D, d ∣ M) : R.Separated oddSide :=
  (protected_of_cover odd (covers_of_initial hm full) common).separated

theorem initial_odd_no_bound (hm : 0 < M)
    (odd : ∀ s ∈ R.S, s%2 = 1) (full : ∀ n, n%2 = 1 → n < 2*M → n ∈ R.S)
    (common : ∀ d ∈ R.D, d ∣ M) (c : Nat) : ¬ R.PaperBound c :=
  (initial_odd_separation hm odd full common).no_bound c

end IMark.Driven.Rules
