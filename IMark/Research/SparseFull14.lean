import IMark.Research.SparseFull
import IMark.Research.SparseFacts14

/-!
# The last full-value discrepancy for the first game

The final outcome discrepancy is at m. A difference between zero and
one at m becomes a difference between one and two at m+4, then between
three and one at m+8. The next four values agree.
-/

namespace IMark.Long.Sparse

open Facts IMark.Long.Tracks

variable {a m n : Nat} {f : Nat → Nat}

set_option maxHeartbeats 1000000 in
private theorem at_end (h : Flip14 a n) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Around14 m) (hf : Follows 1 4 a f) :
    f m = if f (a+3) = 0 then 1 else 0 := by
  have := h.valid
  by_cases hs : f (a+3) = 0
  · rw [ite_eq_left hs]
    have hist (i : Nat) (hi : i < 8) :
        f (a+(n-8+i)) = 0 ↔ (41 : Nat).testBit i = true := by
      rw [← h.history f hf i hi]
      change (recentBits 1 73 (decide (f (a+3) = 0))).testBit i = true ↔ _
      rw [hs]
      rfl
    have h₇ : f (m-7) = 0 := by
      rw [show m-7 = a+(n-8+0) by omega,hist 0 (by decide)]
      decide
    have h₆ : f (m-6) ≠ 0 := by
      rw [ne_eq,show m-6 = a+(n-8+1) by omega,hist 1 (by decide)]
      decide
    have h₅ : f (m-5) ≠ 0 := by
      rw [ne_eq,show m-5 = a+(n-8+2) by omega,hist 2 (by decide)]
      decide
    have h₄ : f (m-4) = 0 := by
      rw [show m-4 = a+(n-8+3) by omega,hist 3 (by decide)]
      decide
    have hr : Reads 1 4 (a+(n-17)) 20 172041 := h.right
    have no₅ : 0 ∉ divValues 1 4 (m-5) :=
      gate_bit (z := false) (i := 11) hr (by decide) (by decide) (by omega)
    have no₁₀ : 0 ∉ divValues 1 4 (m-10) :=
      gate_bit (z := false) (i := 6) hr (by decide) (by decide) (by omega)
    have h₉ : f (m-9) = 0 := by
      apply Classical.byContradiction
      intro ne
      exact h₅ ((zero_iff hf (by omega)).mpr ⟨ne,h₆,no₅⟩)
    have h₁₀ : f (m-10) ≠ 0 := ((zero_iff hf (by omega)).mp h₉).2.1
    have h₁₁ : f (m-11) ≠ 0 := ((zero_iff hf (by omega)).mp h₇).1
    have h₁₄ : f (m-14) = 0 := by
      apply Classical.byContradiction
      intro ne
      exact h₁₀ ((zero_iff hf (by omega)).mpr ⟨ne,h₁₁,no₁₀⟩)
    have e₁₁ := not_first hf (m := m-11) (by omega) (.inr (.inr d.earlier))
    have e₁₀ : f (m-10) = 1 := (first hf (by omega)).mpr
      ⟨h₁₀,by rw [show m-10-4 = m-14 by omega,h₁₄]; decide,e₁₁,d.ten⟩
    have e₆ := not_first hf (m := m-6) (by omega) (.inl e₁₀)
    have e₅ : f (m-5) = 1 := (first hf (by omega)).mpr
      ⟨h₅,by rw [show m-5-4 = m-9 by omega,h₉]; decide,e₆,d.five⟩
    have e₁ := not_first hf (m := m-1) (by omega) (.inl e₅)
    have h₀ : f m ≠ 0 := by
      rw [he,ne_eq,h.inverse f hf]
      exact fun p => p hs
    exact (first hf (by omega)).mpr
      ⟨h₀,by rw [h₄]; decide,e₁,by rw [no_div (Or.inl hm)]; simp⟩
  · rw [ite_eq_right hs,he]
    exact (h.inverse _ hf).mpr hs

set_option maxHeartbeats 1000000 in
private theorem finish14 (h : Flip14 a n) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Around14 m) (hf : Follows 1 4 a f) :
    f (m+8) = (if f (a+3) = 0 then 1 else 3) ∧
    f (m+9) = 2 ∧ f (m+10) = 0 ∧
    f (m+11) = mex (2 :: 0 :: divValues 1 4 (m+11)) ∧ f (m+12) = 0 := by
  have := h.valid
  have h₀ := at_end h he hm d hf
  have h₁ : f (m+1) ≠ 0 := by
    rw [show m+1 = a+n+0 by omega,ne_eq,← h.suffix f hf 0 (by decide)]
    decide
  have h₂ : f (m+2) ≠ 1 := not_first hf (by omega) (.inr (.inr d.plus2))
  have h₃ : f (m+3) = 0 := by
    rw [show m+3 = a+n+2 by omega,← h.suffix f hf 2 (by decide)]
    decide
  have h₄ : f (m+4) = if f (a+3) = 0 then 2 else 1 := by
    rw [hf _ (by omega),Nat.add_sub_cancel,show m+4-1 = m+3 by omega,h₀,h₃,no_div (by omega)]
    split <;> decide
  have h₅ : f (m+5) = 0 := by
    rw [zero_iff hf (by omega),show m+5-4 = m+1 by omega,show m+5-1 = m+4 by omega]
    exact ⟨h₁,by rw [h₄]; split <;> decide,d.plus5⟩
  have h₆ : f (m+6) = 1 := by
    rw [first hf (by omega),show m+6-4 = m+2 by omega,show m+6-1 = m+5 by omega]
    exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+6-1 = m+5 by omega,h₅]; simp,
      h₂,by rw [h₅]; decide,by rw [no_div (by omega)]; simp⟩
  have h₇ : f (m+7) = 2 := by
    rw [hf _ (by omega),show m+7-4 = m+3 by omega,show m+7-1 = m+6 by omega,
      h₃,h₆,singleton d.plus7 (by omega)]
    decide
  have h₈ : f (m+8) = (if f (a+3) = 0 then 1 else 3) := by
    rw [hf _ (by omega),show m+8-4 = m+4 by omega,show m+8-1 = m+7 by omega,
      h₄,h₇,singleton d.plus8 (by omega)]
    split <;> decide
  have h₉ : f (m+9) = 2 := by
    rw [hf _ (by omega),show m+9-4 = m+5 by omega,show m+9-1 = m+8 by omega,
      h₅,h₈,singleton d.plus9 (by omega)]
    split <;> decide
  have h₁₀ : f (m+10) = 0 := by
    rw [hf _ (by omega),show m+10-4 = m+6 by omega,show m+10-1 = m+9 by omega,
      h₆,h₉,no_div (by omega)]
    decide
  have h₁₁ : f (m+11) = mex (2 :: 0 :: divValues 1 4 (m+11)) := by
    rw [hf _ (by omega),show m+11-4 = m+7 by omega,show m+11-1 = m+10 by omega,h₇,h₁₀]
  refine ⟨h₈,h₉,h₁₀,h₁₁,?_⟩
  rw [zero_iff hf (by omega),show m+12-4 = m+8 by omega,show m+12-1 = m+11 by omega,
    h₈,h₁₁,no_div (m := m+12) (by omega)]
  split <;> simp [mex_eq_zero_iff]

theorem Flip14.full (h : Flip14 a n) (hm : (a+(n-1))%6 = 1) (d : Around14 (a+(n-1))) :
    Numerical 1 4 a (n+8) 1 3 := by
  have := h.valid
  have result {t : Nat → Nat} (hf : Follows 1 4 a t) := finish14 h rfl hm d hf
  refine ⟨⟨by decide, by decide, by omega, by omega, by decide⟩,?_,?_⟩
  · intro f hf
    rw [show a+(n+8-1) = a+(n-1)+8 by omega]
    exact (result hf).1
  intro f g hf hg
  obtain ⟨_,f₉,f₁₀,f₁₁,f₁₂⟩ := result hf
  obtain ⟨_,g₉,g₁₀,g₁₁,g₁₂⟩ := result hg
  apply complete (by decide) (by decide) hf hg
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · rw [show a+(n+8)+0 = a+(n-1)+9 by omega,f₉,g₉]
  · rw [show a+(n+8)+1 = a+(n-1)+10 by omega,f₁₀,g₁₀]
  · rw [show a+(n+8)+2 = a+(n-1)+11 by omega,f₁₁,g₁₁]
  · rw [show a+(n+8)+3 = a+(n-1)+12 by omega,f₁₂,g₁₂]

theorem ray_numerical14 : Numerical 1 4 rayStart14 3694354 1 3 :=
  ray14.full (by decide +kernel) ray_digits14

theorem ray_exact_full14 (c : Nat) : FullBound 1 4 rayStart14 c ↔ 3694354 ≤ c :=
  ray_numerical14.exact c

theorem ray_strong_lower14 : ∀ c, PaperBound 1 4 c → 3694354 ≤ c :=
  ray_numerical14.lower

end IMark.Long.Sparse
