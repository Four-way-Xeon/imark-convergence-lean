import Std

/-!
# A linear contraction time for two integer scale relations

Write the centred integer walk as y, with half-scale error measured
relative to 5D. Comparing the two paths to n/6 first shows |5D| ≤ 10.
Choose an index x where |y| is maximal on the tested interval [K,M].
If x ≥ 2K, division by two would increase any magnitude above 12.
Otherwise multiply by three twice, then divide by two three times.
The final index is ⌊9x/8⌋, still in the interval. The resulting value
differs from −2y(x)+15D by at most 26. Thus |y| ≤ 56 everywhere.
Six consecutive divisions by three now suffice to rule out magnitudes
above two.
-/

namespace IMark.Long.Rank.Phase.Linear

variable {y : Nat → Int} {K M : Nat} {D : Int}

structure Laws (y : Nat → Int) (K M : Nat) (D : Int) : Prop where
  half : ∀ n, K ≤ n → n ≤ M →
    -2 ≤ 2*y n + y (n/2) - 5*D ∧ 2*y n + y (n/2) - 5*D ≤ 2
  third : ∀ n, K ≤ n → n ≤ M →
    -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2

private theorem peak (y : Nat → Int) (h : K ≤ M) :
    ∃ x, K ≤ x ∧ x ≤ M ∧ ∀ n, K ≤ n → n ≤ M → (y n).natAbs ≤ (y x).natAbs := by
  induction M with
  | zero => exact ⟨0,h,Nat.le_refl _,fun n _ hn => by rw [show n = 0 by omega]; omega⟩
  | succ m ih =>
    by_cases he : K = m+1
    · exact ⟨m+1,h,Nat.le_refl _,fun n h₁ h₂ => by rw [show n = m+1 by omega]; omega⟩
    obtain ⟨x,h₁,h₂,hmax⟩ := ih (by omega)
    by_cases hb : (y x).natAbs ≤ (y (m+1)).natAbs
    · refine ⟨m+1,h,Nat.le_refl _,?_⟩
      intro n hl hu
      by_cases hi : n = m+1
      · rw [hi]; omega
      exact Nat.le_trans (hmax n hl (by omega)) hb
    refine ⟨x,h₁,by omega,?_⟩
    intro n hl hu
    by_cases hi : n = m+1
    · rw [hi]; omega
    exact hmax n hl (by omega)

private theorem delta (h : Laws y K M D) (hm : 6*K ≤ M) : -2 ≤ D ∧ D ≤ 2 := by
  have a := h.half (6*K) (by omega) hm
  have b := h.third (6*K) (by omega) hm
  have c := h.third (3*K) (by omega) (by omega)
  have d := h.half (2*K) (by omega) (by omega)
  rw [show 6*K/2 = 3*K by omega] at a
  rw [show 6*K/3 = 2*K by omega] at b
  rw [show 3*K/3 = K by omega] at c
  rw [show 2*K/2 = K by omega] at d
  omega

private theorem cycle (h : Laws y K M D) (x : Nat) (hx : K ≤ x) (hm : 9*x ≤ M) :
    -26 ≤ y (9*x/8) + 2*y x - 15*D ∧ y (9*x/8) + 2*y x - 15*D ≤ 26 := by
  have a := h.third (3*x) (by omega) (by omega)
  have b := h.third (9*x) (by omega) hm
  have c := h.half (9*x) (by omega) hm
  have d := h.half (9*x/2) (by omega) (by omega)
  have e := h.half (9*x/4) (by omega) (by omega)
  rw [show 3*x/3 = x by omega] at a
  rw [show 9*x/3 = 3*x by omega] at b
  rw [show 9*x/2/2 = 9*x/4 by omega] at d
  rw [show 9*x/4/2 = 9*x/8 by omega] at e
  omega

theorem Laws.bounded (h : Laws y K M D) (hm : 18*K ≤ M) :
    ∀ n, K ≤ n → n ≤ M → -56 ≤ y n ∧ y n ≤ 56 := by
  have hd := delta h (by omega)
  obtain ⟨x,hx,hu,hs⟩ := peak y (show K ≤ M by omega)
  have hmax : -56 ≤ y x ∧ y x ≤ 56 := by
    by_cases he : 2*K ≤ x
    · have := hs (x/2) (by omega) (by omega)
      have := h.half x hx hu
      omega
    have := hs (9*x/8) (by omega) (by omega)
    have := cycle h x hx (by omega)
    omega
  intro n hl ht
  have := hs n hl ht
  omega

theorem Laws.two (h : Laws y K M D) (hm : 18*K ≤ M) :
    ∀ n, 729*K ≤ n → n ≤ M → -2 ≤ y n ∧ y n ≤ 2 := by
  intro n hl hu
  have h₀ := h.third n (by omega) hu
  have h₁ := h.third (n/3) (by omega) (by omega)
  have h₂ := h.third (n/9) (by omega) (by omega)
  have h₃ := h.third (n/27) (by omega) (by omega)
  have h₄ := h.third (n/81) (by omega) (by omega)
  have h₅ := h.third (n/243) (by omega) (by omega)
  have h₆ := h.bounded hm (n/729) (by omega) (by omega)
  rw [show n/3/3 = n/9 by omega] at h₁
  rw [show n/9/3 = n/27 by omega] at h₂
  rw [show n/27/3 = n/81 by omega] at h₃
  rw [show n/81/3 = n/243 by omega] at h₄
  rw [show n/243/3 = n/729 by omega] at h₅
  omega

end IMark.Long.Rank.Phase.Linear
