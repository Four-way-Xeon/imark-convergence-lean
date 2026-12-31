import IMark.Research.SparseFlip

/-!
# Numerical discrepancies surviving the final outcome error

Write m for the last heap where zero indicators can differ. The three
observations here have m congruent to 1 modulo 6. Near this residue,
single division gates determine complete option lists at a few heaps.
These lists force additional numerical errors even though the zero
indicators already agree.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a n m b k w i : Nat} {f g : Nat → Nat}

private theorem empty (hm : m%6 = 1 ∨ m%6 = 5) : divValues u v m = [] := by
  simp [divValues,divisions,show ¬2 ∣ m by omega,show ¬3 ∣ m by omega]

private theorem single (hr : Reads u v b k w) (hi : i < k) (hz : w.testBit i = true)
    (he : m = b+i) (hm : m%6 = 2 ∨ m%6 = 3 ∨ m%6 = 4) :
    divValues u v m = [0] := by
  have hb : 0 ∈ divValues u v m := by
    rw [he]
    exact of_decide_eq_true ((hr _ hi).trans hz)
  by_cases h : 2 ∣ m
  · simp [divValues,divisions,h,show ¬3 ∣ m by omega,show 0 < m by omega] at hb ⊢
    exact hb.symm
  · simp [divValues,divisions,h,show 3 ∣ m by omega,show 0 < m by omega] at hb ⊢
    exact hb.symm

private theorem one_or_two (x : Nat) : mex [0,x] = 1 ∨ mex [0,x] = 2 := by
  have hn : mex [0,x] ≠ 0 := by simp [mex_eq_zero_iff]
  by_cases he : 2 < mex [0,x]
  · have h₁ := mem_of_lt_mex (by omega : 1 < mex [0,x])
    have h₂ := mem_of_lt_mex he
    simp at h₁ h₂
    omega
  omega

private theorem below_three (x : Nat) : mex [x,0,0] ≠ 3 := by
  intro he
  have h₁ := mem_of_lt_mex (by omega : 1 < mex [x,0,0])
  have h₂ := mem_of_lt_mex (by omega : 2 < mex [x,0,0])
  simp at h₁ h₂
  omega

/-- For the first row, either the next values differ or a difference
is still present at the fourth subsequent heap. -/
theorem Flip14.numerical (h : Flip14 a n) (he : m = a+(n-1)) (hm : m%6 = 1)
    (hf : Follows 1 4 a f) (hg : Follows 1 4 a g)
    (hs : f (a+3) = 0) (ht : g (a+3) ≠ 0) :
    f (m+1) ≠ g (m+1) ∨ f (m+4) ≠ g (m+4) := by
  have hv := h.valid
  have hr : Reads 1 4 (a+(n-17)) 20 172041 := h.right
  have hb := single (i := 13) (m := m-3) hr (by decide) (by decide) (by omega) (by omega)
  have hb' := single (i := 17) (m := m+1) hr (by decide) (by decide) (by omega) (by omega)
  have seed (i : Nat) (hi : i < 8) (hx : (41 : Nat).testBit i = true) :
      f (a+(n-8+i)) = 0 := by
    apply (h.history f hf i hi).mp
    change (recentBits 1 73 (decide (f (a+3) = 0))).testBit i = true
    rw [hs]
    exact hx
  have hf₇ : f (m-7) = 0 := by
    rw [show m-7 = a+(n-8+0) by omega]
    exact seed 0 (by decide) (by decide)
  have hf₄ : f (m-4) = 0 := by
    rw [show m-4 = a+(n-8+3) by omega]
    exact seed 3 (by decide) (by decide)
  have hf₃ : f (m-3) = 1 := by
    rw [hf (m-3) (by omega),show m-3-4 = m-7 by omega,
      show m-3-1 = m-4 by omega,hf₇,hf₄,hb]
    decide
  have hg₀ : g m = 0 := by rw [he]; exact (h.inverse g hg).mpr ht
  have hf₀ : f m = 1 ∨ f m = 2 := by
    rw [hf m (by omega),hf₄,empty (Or.inl hm)]
    exact one_or_two _
  rcases hf₀ with hn|hn
  · right
    have after (p : Nat → Nat) (hp : Follows 1 4 a p) : p (m+3) = 0 := by
      rw [show m+3 = a+n+2 by omega]
      exact (h.suffix p hp 2 (by decide)).mp (by decide)
    rw [hf (m+4) (by omega),hg (m+4) (by omega),Nat.add_sub_cancel,
      show m+4-1 = m+3 by omega,hn,hg₀,after f hf,after g hg,empty (by omega)]
    decide
  · left
    rw [hf (m+1) (by omega),hg (m+1) (by omega),Nat.add_sub_cancel,
      show m+1-4 = m-3 by omega,hn,hg₀,hf₃,hb']
    exact Ne.symm (below_three _)

/-- For the second row at the tripled anchor, the nonzero-seed branch
has value one two heaps after the final outcome discrepancy. The
zero-seed branch has value one at that discrepancy itself, so it
cannot have value one again two heaps later. -/
theorem Flip23.numerical (h : Flip23 a n 515) (he : m = a+(n-1)) (hm : m%6 = 1)
    (hf : Follows 2 3 a f) (hg : Follows 2 3 a g)
    (hs : f (a+2) = 0) (ht : g (a+2) ≠ 0) :
    f m = 1 ∧ g (m+2) = 1 ∧ f (m+2) ≠ 1 := by
  have hv := h.valid
  have hr : Reads 2 3 (a+n) 3 7 := h.right
  have hb := single (i := 1) (m := m+2) hr (by decide) (by decide) (by omega) (by omega)
  have seed (i : Nat) (hi : i < 8) (hx : (49 : Nat).testBit i = true) :
      f (a+(n-8+i)) = 0 := by
    apply (h.history f hf i hi).mp
    change (recentBits 2 515 (decide (f (a+2) = 0))).testBit i = true
    rw [hs]
    exact hx
  have hf₃ : f (m-3) = 0 := by
    rw [show m-3 = a+(n-8+4) by omega]
    exact seed 4 (by decide) (by decide)
  have hf₂ : f (m-2) = 0 := by
    rw [show m-2 = a+(n-8+5) by omega]
    exact seed 5 (by decide) (by decide)
  have hf₀ : f m = 1 := by
    rw [hf _ (by omega),hf₃,hf₂,empty (Or.inl hm)]
    decide
  have hg₁ : g (m-1) = 0 := by
    rw [show m-1 = a+(n-8+6) by omega]
    apply (h.history g hg 6 (by decide)).mp
    change (recentBits 2 515 (decide (g (a+2) = 0))).testBit 6 = true
    rw [decide_eq_false ht]
    decide
  have hg₀ : g m = 0 := by rw [he]; exact (h.inverse g hg).mpr ht
  refine ⟨hf₀,?_,?_⟩
  · rw [hg _ (by omega),Nat.add_sub_cancel,show m+2-3 = m-1 by omega,hg₀,hg₁,hb]
    decide
  · rw [hf _ (by omega),Nat.add_sub_cancel,hf₀]
    intro h₁
    exact mex_not_mem _ (by rw [h₁]; simp)

theorem Flip14.full_lower (h : Flip14 a n) (hm : (a+(n-1))%6 = 1)
    (c : Nat) (hc : PaperBound 1 4 c) : n+1 ≤ c := by
  have hv := h.valid
  have hz := guess_zero_legal h.game a
  have ho := guess_legal (by decide : 0 < 1) (by decide : 1 < 4)
    (by omega : 4 ≤ a) (Nat.le_refl 1)
  have ne := h.numerical rfl hm hz.1 ho.1 (by rw [guess,ite_eq_right (by omega)])
    (by rw [guess,ite_eq_right (by omega)]; decide)
  by_cases he : n+1 ≤ c
  · exact he
  rcases ne with ne|ne <;> exact False.elim
    (ne (hc.tail (by decide) (by decide) hz ho (by omega)))

theorem Flip23.full_lower (h : Flip23 a n 515) (hm : (a+(n-1))%6 = 1)
    (c : Nat) (hc : PaperBound 2 3 c) : n+2 ≤ c := by
  have hv := h.valid
  have hz := guess_zero_legal h.game a
  have ho := guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
    (by omega : 3 ≤ a) (Nat.le_refl 1)
  obtain ⟨_,he,hn⟩ := h.numerical rfl hm hz.1 ho.1 (by rw [guess,ite_eq_right (by omega)])
    (by rw [guess,ite_eq_right (by omega)]; decide)
  by_cases hl : n+2 ≤ c
  · exact hl
  exact False.elim (hn ((hc.tail (by decide) (by decide) hz ho (by omega)).trans he))

end IMark.Long.Sparse
