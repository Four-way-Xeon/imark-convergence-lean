import IMark.Research.Grid

/-!
# Forward propagation from aligned division grids

A clear grid of depth `k+3` in the (1,4) game determines the true zero
pattern over an exponentially long interval to the right of the top.
Whether arbitrarily deep clear grids exist is a separate question.
-/
namespace IMark.Long.Grid

open Tracks

variable {u v k m n : Nat}

/-- The centres in a clear grid are exact quotients of a common top. -/
structure Aligned (u v n k : Nat) : Prop where
  dvd : 6^k ∣ n
  clear : Clear u v n k

theorem Aligned.nonzero (h : Aligned u v n k) : value u v n ≠ 0 := h.clear.top

theorem Aligned.aligned (h : Aligned u v n (k+1)) : 6 ≤ n ∧ 6 ∣ n := by
  have hp : n ≠ 0 := by
    intro he
    apply h.nonzero
    rw [he, value_eq, mex_eq_zero_iff]
    simp [moves, IMark.moves, divisions, show ¬ (0 < v ∧ v = 0) by omega,
      show ¬ (0 < u ∧ u = 0) by omega]
  have hd := (divisibility h.dvd).1
  omega

theorem Aligned.half (h : Aligned u v n (k+1)) : Aligned u v (n/2) k :=
  ⟨(divisibility h.dvd).2.1, h.clear.half⟩

theorem Aligned.third (h : Aligned u v n (k+1)) : Aligned u v (n/3) k :=
  ⟨(divisibility h.dvd).2.2, h.clear.third⟩

theorem Aligned.no_gate (h : Aligned u v n (k+1)) : 0 ∉ divValues u v n := by
  intro g
  rcases gate_cases g with ⟨_, z⟩ | ⟨_, z⟩
  · exact h.half.nonzero z
  · exact h.third.nonzero z

private theorem Aligned.left_aux14 (h : Aligned 1 4 n (k+1)) (hl : value 1 4 (n-1) ≠ 0) :
    value 1 4 (n-4) = 0 ∧ value 1 4 (n-2) = 0 := by
  have ha := h.aligned
  have z₄ : value 1 4 (n-4) = 0 := by
    by_cases hz : value 1 4 (n-4) = 0
    · exact hz
    exact False.elim (h.no_gate (gate_of_ne (by decide) (by decide) (by omega) h.nonzero hz hl))
  have h₅ := sub_u_ne (by decide) (by omega) z₄
  refine ⟨z₄, ?_⟩
  by_cases hz : value 1 4 (n-2) = 0
  · exact hz
  have := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) hl
    (by rwa [show n-1-4 = n-4-1 by omega]) (by rwa [show n-1-1 = n-2 by omega]))
  omega

/-- The same obstruction at the centre and its half forces a zero just to
the left. Otherwise both `n-4` and its half would be zero. -/
theorem Aligned.left14 (h : Aligned 1 4 n (k+2)) : value 1 4 (n-1) = 0 := by
  by_cases hz : value 1 4 (n-1) = 0
  · exact hz
  have ha := h.aligned
  obtain ⟨z₄, z₂⟩ := h.left_aux14 hz
  have h₁ : value 1 4 (n/2-1) ≠ 0 := by
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
    rwa [show 2*(n/2-1) = n-2 by omega]
  have z := (h.half.left_aux14 h₁).2
  exfalso
  apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ z
  rwa [show 2*(n/2-2) = n-4 by omega]

/-- Applying the left-hand result at the third also forces the right zero. -/
theorem Aligned.right14 (h : Aligned 1 4 n (k+3)) : value 1 4 (n+1) = 0 := by
  have ha := h.aligned
  have h₃ : value 1 4 (n-3) ≠ 0 := by
    intro hz
    apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ h.third.left14
    rwa [show 3*(n/3-1) = n-3 by omega]
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨by rwa [show n+1-4 = n-3 by omega], by simpa using h.nonzero, ?_⟩
  intro g
  have := gate_dvd g
  omega

private theorem Aligned.seed14 (h : Aligned 1 4 n (k+3)) (hm : m < 4) :
    value 1 4 (n + m) = 0 ↔ m % 5 = 1 ∨ m % 5 = 4 := by
  have ha := h.aligned
  have h₂ : value 1 4 (n+2) ≠ 0 := add_u_ne (by decide) h.right14
  have h₃ : value 1 4 (n+3) ≠ 0 := by
    rw [show n+3 = n-1+4 by omega]
    exact add_v_ne (by decide) h.left14
  have cases_m : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases cases_m with rfl | rfl | rfl | rfl <;>
    simp [h.nonzero, h.right14, h₂, h₃]

/-- Depth three fixes the seed at the top. Each further layer doubles
the length on which both quotient sequences are known. -/
theorem Aligned.forward14 (h : Aligned 1 4 n (k+3)) (hm : m < 4 * 2^k) :
    value 1 4 (n + m) = 0 ↔ m % 5 = 1 ∨ m % 5 = 4 := by
  induction k generalizing n m with
  | zero => exact h.seed14 (by simpa using hm)
  | succ k ih =>
    rw [Nat.pow_succ] at hm
    have ha := h.aligned
    induction m using Nat.strongRecOn with
    | ind m inner =>
      by_cases hs : m < 4
      · exact h.seed14 hs
      have h₁ := inner (m-1) (by omega) (by omega)
      have h₄ := inner (m-4) (by omega) (by omega)
      rw [real_zero_iff (by decide) (by decide) (by omega),
        show n+m-4 = n+(m-4) by omega, show n+m-1 = n+(m-1) by omega]
      simp only [ne_eq, h₄, h₁]
      constructor
      · intro hx
        omega
      intro hx
      refine ⟨by omega, by omega, ?_⟩
      intro g
      rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
      · rw [show (n+m)/2 = n/2 + m/2 by omega] at hz
        have := (ih (m := m/2) h.half (by omega)).mp hz
        omega
      · rw [show (n+m)/3 = n/3 + m/3 by omega] at hz
        have := (ih (m := m/3) h.third (by omega)).mp hz
        omega

theorem forward14 (hd : 6^(k+3) ∣ n) (hg : Clear 1 4 n (k+3)) (hm : m < 4 * 2^k) :
    value 1 4 (n + m) = 0 ↔ m % 5 = 1 ∨ m % 5 = 4 :=
  Aligned.forward14 ⟨hd, hg⟩ hm

theorem Deep.pattern14 (h : Deep 1 4) : ArbitrarilyLong 1 4 := by
  intro L
  have hp : L < 4 * 2^L := by
    induction L with
    | zero => decide
    | succ L ih => rw [Nat.pow_succ]; omega
  obtain ⟨n, _, hd, hg⟩ := h (L+3)
  refine ⟨n, n, ?_⟩
  intro x hlo hhi hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  apply (forward14 hd hg (by omega)).mpr
  unfold flank at hx
  omega

end IMark.Long.Grid
