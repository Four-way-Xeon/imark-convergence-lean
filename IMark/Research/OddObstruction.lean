import IMark.Research.ProtectedColour

/-!
# Odd subtraction sets with mixed exact divisors

For divisors 2 and 3 it suffices that the odd subtraction steps
occupy both odd residues modulo four and at least two residues
modulo three. The witnesses for the two moduli can be different.
-/

namespace IMark.Driven.Rules

variable {R : Rules} {u v n d p s t M : Nat}

def oddSide (n : Nat) : Bool := decide (n%2 = 1)

def SplitMod (R : Rules) (p : Nat) := ∃ s ∈ R.S, ∃ t ∈ R.S, s%p ≠ t%p

theorem odd_switch (odd : ∀ s ∈ R.S, s%2 = 1) : R.Switch oddSide := by
  intro n hn s hs
  obtain ⟨_,_⟩ := R.steps_le _ hs
  have := odd _ hs
  apply Bool.eq_iff_iff.mpr
  simp [oddSide]
  omega

private theorem choose_odd (s₀ : s ∈ R.S) (t₀ : t ∈ R.S) (hne : s%p ≠ t%p)
    (hn : R.w ≤ n) : ∃ x ∈ R.S, ¬ p ∣ n-x := by
  by_cases hs : p ∣ n-s
  · refine ⟨t,t₀,?_⟩
    intro ht
    have hm {x : Nat} (hx : x ∈ R.S) (hd : p ∣ n-x) : n%p = x%p := by
      obtain ⟨k,hk⟩ := hd
      have hle := Nat.le_trans (R.steps_le x hx).2 hn
      rw [show n = x+p*k by omega,Nat.add_mul_mod_self_left]
    exact hne ((hm s₀ hs).symm.trans (hm t₀ ht))
  exact ⟨s,s₀,hs⟩

private theorem even_quotient (hd : d%4 ≠ 0) (dv : d ∣ n) (hn : n%4 = 0) :
    (n/d)%2 = 0 := by
  have e := Nat.mul_div_cancel' dv
  have eq : (d%4 * (n/d%4))%4 = 0 := by rw [← Nat.mul_mod,e]; exact hn
  have : d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
  rcases this with h|h|h <;> rw [h] at eq <;> omega

/-- Odd divisors may have any common factor p. Even divisors are
allowed as long as no divisor is a multiple of four. -/
theorem mixed_parity (odd : ∀ s ∈ R.S, s%2 = 1)
    (four : R.SplitMod 4) (sep : R.SplitMod p)
    (common : ∀ d ∈ R.D, d%2 = 0 ∨ p ∣ d)
    (order : ∀ d ∈ R.D, d%4 ≠ 0) : R.Protected oddSide := by
  refine ⟨odd_switch odd,?_,?_⟩
  · intro n hn he
    simp [oddSide] at he
    obtain ⟨s,hs,t,ht,ne⟩ := sep
    obtain ⟨x,hx,hp⟩ := choose_odd hs ht ne hn
    refine ⟨x,hx,?_⟩
    intro d hd dv
    rcases common d hd with ev|mul
    · have := Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr ev) dv
      have := odd _ hx
      have := (R.steps_le _ hx).2
      omega
    exact hp (Nat.dvd_trans mul dv)
  · intro n hn he
    simp [oddSide] at he
    obtain ⟨s,hs,t,ht,ne⟩ := four
    have os := odd _ hs
    have ot := odd _ ht
    have se := (R.steps_le _ hs).2
    have te := (R.steps_le _ ht).2
    have pick : ∃ x ∈ R.S, (n-x)%4 = 0 := by
      by_cases eq : n%4 = s%4
      · exact ⟨s,hs,by omega⟩
      exact ⟨t,ht,by omega⟩
    obtain ⟨x,hx,div⟩ := pick
    exact ⟨x,hx,fun d hd dv => by simp [oddSide,even_quotient (order _ hd) dv div]⟩

/-- A rule for any number of odd subtractions. Both seeds are
explicit and separate at least once in every late w-window. -/
theorem odd23_separated (odd : ∀ s ∈ R.S, s%2 = 1)
    (four : R.SplitMod 4) (three : R.SplitMod 3) (divs : ∀ d ∈ R.D, d = 2 ∨ d = 3) :
    R.Separated oddSide :=
  (mixed_parity odd four three (fun d hd => by have := divs d hd; omega)
    (fun d hd => by have := divs d hd; omega)).separated

theorem odd23_no_bound (odd : ∀ s ∈ R.S, s%2 = 1)
    (four : R.SplitMod 4) (three : R.SplitMod 3) (divs : ∀ d ∈ R.D, d = 2 ∨ d = 3)
    (c : Nat) : ¬ R.PaperBound c :=
  (odd23_separated odd four three divs).no_bound c

/-- Specialization in the two-subtraction model used for Table 1. -/
theorem odd_pair_no_bound (hu : 0 < u) (hv : u < v)
    (ou : u%2 = 1) (ov : v%2 = 1) (three : u%3 ≠ v%3) (four : u%4 ≠ v%4)
    (c : Nat) : ¬ Long.PaperBound u v c := by
  intro h
  have odd : ∀ s ∈ (pair23 hu hv).S, s%2 = 1 := by
    intro s hs
    change s ∈ [v,u] at hs
    simp at hs
    omega
  exact odd23_no_bound (R := pair23 hu hv) odd
    ⟨u,by simp [pair23,pair],v,by simp [pair23,pair],four⟩
    ⟨u,by simp [pair23,pair],v,by simp [pair23,pair],three⟩
    (by simp [pair23,pair]) c ((bound_long hu hv c).mpr h)

theorem odd_progressions (i j : Nat) (c : Nat) :
    ¬ Long.PaperBound (2*i+1) (2*i+1+12*j+2) c ∧
    ¬ Long.PaperBound (2*i+1) (2*i+1+12*j+10) c :=
  ⟨odd_pair_no_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c,
    odd_pair_no_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c⟩

end IMark.Driven.Rules
