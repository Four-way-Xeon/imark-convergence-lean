import IMark.Research.Tracks

/-!
# Detecting a first central zero in the {2,3} game

If the preceding two centres are nonzero, the usual pair of half-scale
zeros and one conditional extra half-scale zero preclude a central zero.
Only a few subtraction exclusions are needed on the third-scale row.
-/

namespace IMark.Long.FirstEvent23

open Tracks

private abbrev Z (n : Nat) := value 2 3 n = 0
private abbrev Hit (d n : Nat) := d ∣ n ∧ Z (n/d)

variable {m n x k : Nat}

private theorem clash (h : Z m) (e : m+2 = n ∨ m+3 = n) : ¬ Z n := by
  rcases e with rfl | rfl
  · exact add_u_ne (by decide) h
  · exact add_v_ne (by decide) h

private theorem double (h : Z m) (hm : 0 < m) (e : 2*m = n) : ¬ Z n :=
  fun p => quotient_ne (Or.inl rfl) hm (e.symm ▸ p) h

private theorem missing (hn : 3 ≤ n) (h : ¬ Z n) :
    Z (n-3) ∨ Z (n-2) ∨ Hit 2 n ∨ Hit 3 n := by
  by_cases a : Z (n-3)
  · exact Or.inl a
  by_cases b : Z (n-2)
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (gate_cases (gate_of_ne (by decide) (by decide) hn h a b)))

private theorem even (hx : 40 ≤ x) (e : 2 ∣ x)
    (p₅ : ¬ Z (x-5)) (p₁₀ : ¬ Z (x-10))
    (h₃ : Z (x/2-3)) (h₇ : 3 ∣ x → Z (x/2-7)) : ¬ Z x := by
  intro p
  have d₃ : Hit 3 (x-3) := by
    have h := missing (by omega) (sub_v_ne (by decide) (by omega) p)
    rcases h with h | h | ⟨hd,_⟩ | h
    · exact False.elim (double h₃ (by omega) (by omega) h)
    · exact False.elim (p₅ h)
    · omega
    · exact h
  have hd := d₃.1
  have n₁₄ : ¬ Z (x-14) := double (h₇ (by omega)) (by omega) (by omega)
  have z₄ : Z (x-4) := by
    rcases missing (by omega) (sub_u_ne (by decide) (by omega) p) with h | h | ⟨_,h⟩ | ⟨a,_⟩
    · exact False.elim (p₅ h)
    · exact h
    · exact False.elim (clash h₃ (by omega) h)
    · omega
  have z₉ : Z (x-9) := by
    have h : ¬ Z (x-7) := fun q => clash q (by omega) z₄
    rcases missing (by omega) h with h | h | ⟨a,_⟩ | ⟨a,_⟩
    · exact False.elim (p₁₀ h)
    · exact h
    · omega
    · omega
  have z₁₃ : Z (x-13) := by
    have h : ¬ Z (x-11) := fun q => clash q (by omega) z₉
    rcases missing (by omega) h with h | h | ⟨a,_⟩ | ⟨a,_⟩
    · exact False.elim (n₁₄ h)
    · exact h
    · omega
    · omega
  have n₁₂ : ¬ Z (x-12) := fun q => clash q (by omega) z₉
  rcases missing (by omega) n₁₂ with h | h | ⟨_,h⟩ | ⟨_,h⟩
  · exact clash h (by omega) z₁₃
  · exact n₁₄ h
  · exact clash h (by omega) h₃
  · exact clash h (by omega) d₃.2

private theorem odd (hx : 40 ≤ x) (e : ¬ 2 ∣ x)
    (p₅ : ¬ Z (x-5)) (p₁₀ : ¬ Z (x-10))
    (h₃ : Z ((x-11)/2)) (h₂ : Z ((x-9)/2)) : ¬ Z x := by
  intro p
  have n₄ : ¬ Z (x-4) := by
    intro z₄
    have n₇ : ¬ Z (x-7) := fun q => clash q (by omega) z₄
    have d₇ : 3 ∣ x-7 := by
      rcases missing (by omega) n₇ with h | h | ⟨_,h⟩ | ⟨a,_⟩
      · exact False.elim (p₁₀ h)
      · exact False.elim (double h₂ (by omega) (by omega) h)
      · exact False.elim (clash h₃ (by omega) h)
      · exact a
    rcases missing (by omega) (sub_v_ne (by decide) (by omega) p) with h | h | ⟨_,h⟩ | ⟨a,_⟩
    · exact clash h (by omega) z₄
    · exact p₅ h
    · exact clash h₂ (by omega) h
    · omega
  have d₂ : Hit 3 (x-2) := by
    rcases missing (by omega) (sub_u_ne (by decide) (by omega) p) with h | h | ⟨a,_⟩ | h
    · exact False.elim (p₅ h)
    · exact False.elim (n₄ h)
    · omega
    · exact h
  have hd := d₂.1
  have z₆ : Z (x-6) := by
    rcases missing (by omega) (sub_v_ne (by decide) (by omega) p) with h | h | ⟨_,h⟩ | ⟨a,_⟩
    · exact h
    · exact False.elim (p₅ h)
    · exact False.elim (clash h₂ (by omega) h)
    · omega
  have n₈ : ¬ Z (x-8) := fun q => clash q (by omega) z₆
  rcases missing (by omega) n₈ with h | h | ⟨a,_⟩ | ⟨_,h⟩
  · exact double h₃ (by omega) (by omega) h
  · exact p₁₀ h
  · omega
  · exact clash h (by omega) d₂.2

/-- Only one extra half-scale zero is needed when the centre is
divisible by six. The third-scale inputs are otherwise unconstrained. -/
theorem first (hk : 40 ≤ k) (prev : value 2 3 (5*(k-1)) ≠ 0)
    (before : value 2 3 (5*(k-2)) ≠ 0)
    (h3 : value 2 3 (5*(k/2)-3) = 0) (h2 : value 2 3 (5*(k/2)-2) = 0)
    (h7 : 6 ∣ k → value 2 3 (5*(k/2)-7) = 0) : value 2 3 (5*k) ≠ 0 := by
  rw [Nat.mul_sub] at prev before
  by_cases e : 2 ∣ k
  · apply even (by omega) (by omega) prev before
    · rwa [show 5*k/2 = 5*(k/2) by omega]
    · intro t
      rw [show 5*k/2 = 5*(k/2) by omega]
      exact h7 (by omega)
  · apply odd (by omega) (by omega) prev before
    · rwa [show (5*k-11)/2 = 5*(k/2)-3 by omega]
    · rwa [show (5*k-9)/2 = 5*(k/2)-2 by omega]

end IMark.Long.FirstEvent23
