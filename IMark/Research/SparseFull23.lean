import IMark.Research.SparseFull
import IMark.Research.SparseFacts23

/-!
# Exact numerical convergence at the mixed centre and its triple

Write m for the last discrepancy in the zero indicator. Tracing a
small number of moves backwards from m determines whether the value at
m+3 is one. This information propagates to m+6 and m+8. The next
three numerical values agree, so no later discrepancy is possible.
The unscaled case below has a shorter two-step numerical delay.
-/

namespace IMark.Long.Sparse

open Facts IMark.Long.Tracks

variable {a m n : Nat} {f : Nat → Nat}

/- In the branch with a nonzero final seed, the eight recent zero
indicators and ten certified division facts suffice. -/
set_option maxHeartbeats 1500000 in
private theorem backward23 (h : Flip23 a n 515) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Around23 m) (hf : Follows 2 3 a f) (hs : f (a+2) ≠ 0) :
    f (m-2) = 1 := by
  have := h.valid
  have hist (i : Nat) (hi : i < 8) :
      f (a+(n-8+i)) = 0 ↔ (198 : Nat).testBit i = true := by
    rw [← h.history f hf i hi]
    change (recentBits 2 515 (decide (f (a+2) = 0))).testBit i = true ↔ _
    rw [decide_eq_false hs]
    rfl
  have h₇ : f (m-7) ≠ 0 := by
    rw [ne_eq,show m-7 = a+(n-8+0) by omega,hist 0 (by decide)]
    decide
  have h₆ : f (m-6) = 0 := by
    rw [show m-6 = a+(n-8+1) by omega,hist 1 (by decide)]
    decide
  have h₅ : f (m-5) = 0 := by
    rw [show m-5 = a+(n-8+2) by omega,hist 2 (by decide)]
    decide
  have h₀ : f m = 0 := by rw [he]; exact (h.inverse f hf).mpr hs
  have h₂ : f (m-2) ≠ 0 := ((zero_iff hf (by omega)).mp h₀).2.1
  have h₉ : f (m-9) ≠ 0 := ((zero_iff hf (by omega)).mp h₆).1
  have h₁₀ : f (m-10) = 0 := by
    apply Classical.byContradiction
    intro ne
    exact h₇ ((zero_iff hf (by omega)).mpr ⟨ne,h₉,d.seven⟩)
  have h₁₂ : f (m-12) ≠ 0 := ((zero_iff hf (by omega)).mp h₁₀).2.1
  have h₁₇ : f (m-17) ≠ 0 := by
    intro hz
    have ne₁₅ : f (m-15) ≠ 0 := fun heq =>
      ((zero_iff hf (by omega)).mp heq).2.1 hz
    have ne₁₄ : f (m-14) ≠ 0 := fun heq =>
      ((zero_iff hf (by omega)).mp heq).1 hz
    exact h₁₂ ((zero_iff hf (by omega)).mpr
      ⟨ne₁₅,ne₁₄,by rw [no_div (by omega)]; simp⟩)
  have h₁₆ : f (m-16) ≠ 0 := fun heq =>
    ((zero_iff hf (by omega)).mp heq).2.2 d.sixteen
  have h₁₄ : f (m-14) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₁₇,h₁₆,by rw [no_div (by omega)]; simp⟩
  have h₁₉ : f (m-19) ≠ 0 := fun heq =>
    ((zero_iff hf (by omega)).mp heq).2.2 d.nineteen
  have h₂₀ : f (m-20) = 0 := by
    apply Classical.byContradiction
    intro ne
    exact h₁₇ ((zero_iff hf (by omega)).mpr ⟨ne,h₁₉,d.seventeen⟩)
  have h₁₈ : f (m-18) ≠ 0 := fun heq =>
    ((zero_iff hf (by omega)).mp heq).2.1 h₂₀
  have h₁₅ : f (m-15) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₁₈,h₁₇,d.fifteen⟩
  have e₁₂ : f (m-12) = 1 := by
    rw [hf _ (by omega),show m-12-3 = m-15 by omega,show m-12-2 = m-14 by omega,
      h₁₅,h₁₄,no_div (by omega)]
    decide
  have e₉ := not_first hf (m := m-9) (by omega) (.inl e₁₂)
  have e₇ : f (m-7) = 1 := (first hf (by omega)).mpr
    ⟨h₇,by rw [show m-7-3 = m-10 by omega,h₁₀]; decide,e₉,d.sevenOne⟩
  have e₄ := not_first hf (m := m-4) (by omega) (.inl e₇)
  exact (first hf (by omega)).mpr ⟨h₂,by rw [show m-2-3 = m-5 by omega,h₅]; decide,
    e₄,by rw [no_div (by omega)]; simp⟩

set_option maxHeartbeats 1000000 in
private theorem third23 (h : Flip23 a n 515) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Around23 m) (hf : Follows 2 3 a f) :
    f (m+3) = 1 ↔ f (a+2) ≠ 0 := by
  have := h.valid
  by_cases hs : f (a+2) = 0
  · have hist (i : Nat) (hi : i < 8) :
        f (a+(n-8+i)) = 0 ↔ (49 : Nat).testBit i = true := by
      rw [← h.history f hf i hi]
      change (recentBits 2 515 (decide (f (a+2) = 0))).testBit i = true ↔ _
      rw [hs]
      rfl
    have h₃ : f (m-3) = 0 := by
      rw [show m-3 = a+(n-8+4) by omega,hist 4 (by decide)]
      decide
    have h₂ : f (m-2) = 0 := by
      rw [show m-2 = a+(n-8+5) by omega,hist 5 (by decide)]
      decide
    have e₀ : f m = 1 := by
      rw [hf _ (by omega),h₃,h₂,no_div (by omega)]
      decide
    have e₃ : f (m+3) ≠ 1 := not_first hf (by omega)
      (.inl (by rw [Nat.add_sub_cancel,e₀]))
    simp [e₃,hs]
  have h₀ : f m = 0 := by rw [he]; exact (h.inverse f hf).mpr hs
  have h₁ : f (m-1) = 0 := by
    rw [show m-1 = a+(n-8+6) by omega,← h.history f hf 6 (by decide)]
    change (recentBits 2 515 (decide (f (a+2) = 0))).testBit 6 = true
    rw [decide_eq_false hs]
    decide
  have hr : Reads 2 3 (a+n) 3 7 := h.right
  have g₁ : 0 ∈ divValues 2 3 (m+1) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) (by omega)
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) (by omega)
  have e₁ : f (m+1) = 2 := by
    rw [hf _ (by omega),show m+1-3 = m-2 by omega,show m+1-2 = m-1 by omega,
      backward23 h he hm d hf hs,h₁,singleton g₁ (by omega)]
    decide
  have e₃ : f (m+3) = 1 := by
    rw [hf _ (by omega),Nat.add_sub_cancel,show m+3-2 = m+1 by omega,
      h₀,e₁,singleton g₃ (by omega)]
    decide
  exact iff_of_true e₃ hs

set_option maxHeartbeats 1000000 in
private theorem finish23 (h : Flip23 a n 515) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Around23 m) (hf : Follows 2 3 a f) :
    f (m+8) = (if f (a+2) = 0 then 2 else 3) ∧
    f (m+9) = 0 ∧ f (m+10) = 0 ∧ f (m+11) = 1 := by
  have := h.valid
  have e₃ := third23 h he hm d hf
  have h₁ : f (m+1) ≠ 0 := by
    rw [show m+1 = a+n+0 by omega]
    exact h.clear _ hf 0 (by decide)
  have h₂ : f (m+2) ≠ 0 := by
    rw [show m+2 = a+n+1 by omega]
    exact h.clear _ hf 1 (by decide)
  have h₃ : f (m+3) ≠ 0 := by
    rw [show m+3 = a+n+2 by omega]
    exact h.clear _ hf 2 (by decide)
  have h₄ : f (m+4) = 0 := by
    rw [zero_iff hf (by omega),show m+4-3 = m+1 by omega,show m+4-2 = m+2 by omega]
    exact ⟨h₁,h₂,by rw [no_div (by omega)]; simp⟩
  have h₅ : f (m+5) = 0 := by
    rw [zero_iff hf (by omega),show m+5-3 = m+2 by omega,show m+5-2 = m+3 by omega]
    exact ⟨h₂,h₃,d.plus5⟩
  have h₆ : f (m+6) = if f (a+2) = 0 then 1 else 2 := by
    split
    next hs =>
      rw [first hf (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega]
      exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+6-2 = m+4 by omega,h₄]; simp,
        fun h₃ => e₃.mp h₃ hs,by rw [h₄]; decide,by rw [no_div (by omega)]; simp⟩
    next hs =>
      rw [hf _ (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega,
        e₃.mpr hs,h₄,no_div (by omega)]
      decide
  have h₇ : f (m+7) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+7-3 = m+4 by omega,h₄]
    simp
  have h₈ : f (m+8) = (if f (a+2) = 0 then 2 else 3) := by
    rw [hf _ (by omega),show m+8-3 = m+5 by omega,show m+8-2 = m+6 by omega,
      h₅,h₆,singleton d.plus8 (by omega)]
    split <;> decide
  have h₉ : f (m+9) = 0 := by
    rw [zero_iff hf (by omega),show m+9-3 = m+6 by omega,show m+9-2 = m+7 by omega]
    exact ⟨by rw [h₆]; split <;> decide,h₇,d.plus9⟩
  have h₁₀ : f (m+10) = 0 := by
    rw [zero_iff hf (by omega),show m+10-3 = m+7 by omega,show m+10-2 = m+8 by omega]
    exact ⟨h₇,by rw [h₈]; split <;> decide,by rw [no_div (by omega)]; simp⟩
  refine ⟨h₈,h₉,h₁₀,?_⟩
  rw [first hf (by omega),show m+11-3 = m+8 by omega,show m+11-2 = m+9 by omega]
  exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+11-2 = m+9 by omega,h₉]; simp,
    by rw [h₈]; split <;> decide,by rw [h₉]; decide,d.plus11⟩

theorem Flip23.full (h : Flip23 a n 515) (hm : (a+(n-1))%6 = 1) (d : Around23 (a+(n-1))) :
    Numerical 2 3 a (n+8) 2 3 := by
  have := h.valid
  have result {t : Nat → Nat} (hf : Follows 2 3 a t) := finish23 h rfl hm d hf
  refine ⟨⟨by decide, by decide, by omega, by omega, by decide⟩,?_,?_⟩
  · intro f hf
    rw [show a+(n+8-1) = a+(n-1)+8 by omega]
    exact (result hf).1
  intro f g hf hg
  obtain ⟨_,f₉,f₁₀,f₁₁⟩ := result hf
  obtain ⟨_,g₉,g₁₀,g₁₁⟩ := result hg
  apply complete (by decide) (by decide) hf hg
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [show a+(n+8)+0 = a+(n-1)+9 by omega,f₉,g₉]
  · rw [show a+(n+8)+1 = a+(n-1)+10 by omega,f₁₀,g₁₀]
  · rw [show a+(n+8)+2 = a+(n-1)+11 by omega,f₁₁,g₁₁]

theorem triple_numerical_full23 : Numerical 2 3 tripleStart 3926109 2 3 :=
  triple23.full (by decide +kernel) triple_digits23

theorem triple_exact_full23 (c : Nat) : FullBound 2 3 tripleStart c ↔ 3926109 ≤ c :=
  triple_numerical_full23.exact c

theorem triple_strong_lower23 : ∀ c, PaperBound 2 3 c → 3926109 ≤ c :=
  triple_numerical_full23.lower

/- At the unscaled centre, the last digit passes through a different
chain. A zero at m-13 would force one at m-8, contrary to the history
of the nonzero-seed branch. -/
set_option maxHeartbeats 1500000 in
private theorem mixed_near23 (h : Flip23 a n 1601) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Mixed23 m) (hf : Follows 2 3 a f) :
    f (m-2) = 1 ∧ (f (m-1) = 1 ↔ f (a+2) = 0) ∧
    f m = (if f (a+2) = 0 then 2 else 0) := by
  have := h.valid
  by_cases hs : f (a+2) = 0
  · have hist (i : Nat) (hi : i < 8) :
        f (a+(n-8+i)) = 0 ↔ (24 : Nat).testBit i = true := by
      rw [← h.history f hf i hi]
      change (recentBits 2 1601 (decide (f (a+2) = 0))).testBit i = true ↔ _
      rw [hs]
      rfl
    have h₄ : f (m-4) = 0 := by
      rw [show m-4 = a+(n-8+3) by omega,hist 3 (by decide)]
      decide
    have h₃ : f (m-3) = 0 := by
      rw [show m-3 = a+(n-8+4) by omega,hist 4 (by decide)]
      decide
    have h₂ : f (m-2) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.1 h₄
    have h₁ : f (m-1) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 h₄
    have e₅ := not_first hf (m := m-5) (by omega) (.inr (.inr d.five))
    have e₂ : f (m-2) = 1 := (first hf (by omega)).mpr
      ⟨h₂,e₅,by rw [show m-2-2 = m-4 by omega,h₄]; decide,
        by rw [no_div (by omega)]; simp⟩
    have e₁ : f (m-1) = 1 := (first hf (by omega)).mpr
      ⟨h₁,by rw [show m-1-3 = m-4 by omega,h₄]; decide,
        by rw [show m-1-2 = m-3 by omega,h₃]; decide,d.one⟩
    refine ⟨e₂,iff_of_true e₁ hs,?_⟩
    rw [ite_eq_left hs,hf _ (by omega),h₃,e₂,no_div (by omega)]
    decide
  have hist (i : Nat) (hi : i < 8) :
      f (a+(n-8+i)) = 0 ↔ (134 : Nat).testBit i = true := by
    rw [← h.history f hf i hi]
    change (recentBits 2 1601 (decide (f (a+2) = 0))).testBit i = true ↔ _
    rw [decide_eq_false hs]
    rfl
  have h₇ : f (m-7) ≠ 0 := by
    rw [ne_eq,show m-7 = a+(n-8+0) by omega,hist 0 (by decide)]
    decide
  have h₆ : f (m-6) = 0 := by
    rw [show m-6 = a+(n-8+1) by omega,hist 1 (by decide)]
    decide
  have h₅ : f (m-5) = 0 := by
    rw [show m-5 = a+(n-8+2) by omega,hist 2 (by decide)]
    decide
  have h₀ : f m = 0 := by rw [he]; exact (h.inverse f hf).mpr hs
  have h₃ : f (m-3) ≠ 0 := ((zero_iff hf (by omega)).mp h₀).1
  have h₂ : f (m-2) ≠ 0 := ((zero_iff hf (by omega)).mp h₀).2.1
  have h₈ : f (m-8) ≠ 0 := ((zero_iff hf (by omega)).mp h₆).2.1
  have h₁₆ : f (m-16) ≠ 0 := fun hz =>
    ((zero_iff hf (by omega)).mp hz).2.2 d.sixteen
  have h₁₃ : f (m-13) ≠ 0 := by
    intro hz
    have ne₁₁ : f (m-11) ≠ 0 := fun heq =>
      ((zero_iff hf (by omega)).mp heq).2.1 hz
    have ne₁₀ : f (m-10) ≠ 0 := fun heq =>
      ((zero_iff hf (by omega)).mp heq).1 hz
    exact h₈ ((zero_iff hf (by omega)).mpr
      ⟨ne₁₁,ne₁₀,by rw [no_div (by omega)]; simp⟩)
  have h₁₅ : f (m-15) = 0 := by
    apply Classical.byContradiction
    intro ne
    exact h₁₃ ((zero_iff hf (by omega)).mpr ⟨h₁₆,ne,d.thirteen⟩)
  have h₁₇ : f (m-17) ≠ 0 := ((zero_iff hf (by omega)).mp h₁₅).2.1
  have h₁₄ : f (m-14) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₁₇,h₁₆,by rw [no_div (by omega)]; simp⟩
  have e₁₂ : f (m-12) = 1 := by
    rw [hf _ (by omega),show m-12-3 = m-15 by omega,show m-12-2 = m-14 by omega,
      h₁₅,h₁₄,no_div (by omega)]
    decide
  have e₁₀ := not_first hf (m := m-10) (by omega) (.inr (.inr d.ten))
  have e₉ := not_first hf (m := m-9) (by omega) (.inl e₁₂)
  have e₇ : f (m-7) = 1 := (first hf (by omega)).mpr ⟨h₇,e₁₀,e₉,d.seven⟩
  have e₄ := not_first hf (m := m-4) (by omega) (.inl e₇)
  have e₃ : f (m-3) = 1 := (first hf (by omega)).mpr
    ⟨h₃,by rw [show m-3-3 = m-6 by omega,h₆]; decide,
      by rw [show m-3-2 = m-5 by omega,h₅]; decide,d.three⟩
  have e₁ := not_first hf (m := m-1) (by omega) (.inr (.inl e₃))
  rw [ite_eq_right hs]
  exact ⟨(first hf (by omega)).mpr ⟨h₂,by rw [show m-2-3 = m-5 by omega,h₅]; decide,
    e₄,by rw [no_div (by omega)]; simp⟩,iff_of_false e₁ hs,h₀⟩

set_option maxHeartbeats 1000000 in
private theorem finishMixed23 (h : Flip23 a n 1601) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Mixed23 m) (hf : Follows 2 3 a f) :
    f (m+2) = (if f (a+2) = 0 then 3 else 1) ∧
    f (m+3) = 1 ∧ f (m+4) = 0 ∧ f (m+5) = 0 := by
  have := h.valid
  obtain ⟨e₂,e₁,h₀⟩ := mixed_near23 h he hm d hf
  have hr : Reads 2 3 (a+n) 3 7 := h.right
  have g₂ : 0 ∈ divValues 2 3 (m+2) :=
    gate_bit (z := true) (i := 1) hr (by decide) (by decide) (by omega)
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) (by omega)
  have h₁ : f (m+1) ≠ 0 := by
    rw [show m+1 = a+n+0 by omega]
    exact h.clear _ hf 0 (by decide)
  have h₂ : f (m+2) ≠ 0 := by
    rw [show m+2 = a+n+1 by omega]
    exact h.clear _ hf 1 (by decide)
  have h₃ : f (m+3) ≠ 0 := by
    rw [show m+3 = a+n+2 by omega]
    exact h.clear _ hf 2 (by decide)
  have t₁ : f (m+1) ≠ 1 :=
    not_first hf (by omega) (.inl (by rw [show m+1-3 = m-2 by omega,e₂]))
  have t₂ : f (m+2) = (if f (a+2) = 0 then 3 else 1) := by
    split
    next hs =>
      rw [hf _ (by omega),show m+2-3 = m-1 by omega,Nat.add_sub_cancel,
        e₁.mpr hs,h₀,ite_eq_left hs,singleton g₂ (by omega)]
      decide
    next hs =>
      rw [first hf (by omega),show m+2-3 = m-1 by omega,Nat.add_sub_cancel]
      exact ⟨h₂,fun heq => hs (e₁.mp heq),by rw [h₀,ite_eq_right hs]; decide,
        by rw [singleton g₂ (by omega)]; decide⟩
  have t₃ : f (m+3) = 1 := by
    rw [first hf (by omega),Nat.add_sub_cancel,show m+3-2 = m+1 by omega]
    exact ⟨h₃,by rw [h₀]; split <;> decide,t₁,by rw [singleton g₃ (by omega)]; decide⟩
  have t₄ : f (m+4) = 0 := by
    rw [zero_iff hf (by omega),show m+4-3 = m+1 by omega,show m+4-2 = m+2 by omega]
    exact ⟨h₁,h₂,by rw [no_div (by omega)]; simp⟩
  refine ⟨t₂,t₃,t₄,?_⟩
  rw [zero_iff hf (by omega),show m+5-3 = m+2 by omega,show m+5-2 = m+3 by omega]
  exact ⟨h₂,h₃,d.plus5⟩

theorem Flip23.mixedFull (h : Flip23 a n 1601) (hm : (a+(n-1))%6 = 1)
    (d : Mixed23 (a+(n-1))) : Numerical 2 3 a (n+2) 3 1 := by
  have := h.valid
  have result {t : Nat → Nat} (hf : Follows 2 3 a t) := finishMixed23 h rfl hm d hf
  refine ⟨⟨by decide, by decide, by omega, by omega, by decide⟩,?_,?_⟩
  · intro f hf
    rw [show a+(n+2-1) = a+(n-1)+2 by omega]
    exact (result hf).1
  intro f g hf hg
  obtain ⟨_,f₃,f₄,f₅⟩ := result hf
  obtain ⟨_,g₃,g₄,g₅⟩ := result hg
  apply complete (by decide) (by decide) hf hg
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [show a+(n+2)+0 = a+(n-1)+3 by omega,f₃,g₃]
  · rw [show a+(n+2)+1 = a+(n-1)+4 by omega,f₄,g₄]
  · rw [show a+(n+2)+2 = a+(n-1)+5 by omega,f₅,g₅]

theorem ray_numerical_full23 : Numerical 2 3 rayStart 3149508 3 1 :=
  ray23.mixedFull (by decide +kernel) ray_digits23

theorem ray_exact_full23 (c : Nat) : FullBound 2 3 rayStart c ↔ 3149508 ≤ c :=
  ray_numerical_full23.exact c

theorem ray_strong_lower23 : ∀ c, PaperBound 2 3 c → 3149508 ≤ c :=
  ray_numerical_full23.lower

end IMark.Long.Sparse
