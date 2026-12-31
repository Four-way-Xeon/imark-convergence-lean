import IMark.Research.SparseRange
import IMark.Research.SparseFull14

/-!
# All starts with the same absolute numerical deadline for {1,4}

The twenty-letter terminal word begins at b+4. Including its first
letter forces the value there to be nonzero. Starting at b+1 allows
a zero there, and that change survives until b+29.
-/

namespace IMark.Long.Sparse

open Facts IMark.Long.Tracks

variable {b w : Nat} {f : Nat → Nat}

private theorem branches14 (hr : Reads 1 4 (b+4) 20 172041)
    (hw : w ≤ 1) (hf : Follows 1 4 (b+w) f) :
    f (b+21) ≠ 0 ∧
    (f (b+4) ≠ 0 → f (b+23) = 0) ∧
    (f (b+4) = 0 → f (b+16) = 0 ∧ f (b+22) = 0) := by
  have step (i : Nat) (hi : 0 < i ∧ i < 20) :
      f (b+(i+4)) = 0 ↔ f (b+i) ≠ 0 ∧ f (b+(i+3)) ≠ 0 ∧
        (172041 : Nat).testBit i = false := by
    have h := hr i hi.2
    rw [show b+4+i = b+(i+4) by omega] at h
    rw [zero_iff hf (by omega),show b+(i+4)-4 = b+i by omega,
      show b+(i+4)-1 = b+(i+3) by omega,← h]
    simp [gates,Rank.block]
  have h₇ : f (b+7) ≠ 0 := fun e => Bool.noConfusion ((step 3 (by decide)).mp e).2.2
  have h₁₇ : f (b+17) ≠ 0 := fun e => Bool.noConfusion ((step 13 (by decide)).mp e).2.2
  have h₂₁ : f (b+21) ≠ 0 := fun e => Bool.noConfusion ((step 17 (by decide)).mp e).2.2
  refine ⟨h₂₁,?_,?_⟩
  · intro h₄
    have h₈ := (step 4 (by decide)).mpr ⟨h₄,h₇,by decide⟩
    have h₉ : f (b+9) ≠ 0 := fun e => ((step 5 (by decide)).mp e).2.1 h₈
    have h₁₂ : f (b+12) ≠ 0 := fun e => ((step 8 (by decide)).mp e).1 h₈
    have h₁₃ := (step 9 (by decide)).mpr ⟨h₉,h₁₂,by decide⟩
    have h₁₄ : f (b+14) ≠ 0 := fun e => ((step 10 (by decide)).mp e).2.1 h₁₃
    have h₁₈ := (step 14 (by decide)).mpr ⟨h₁₄,h₁₇,by decide⟩
    have h₁₉ : f (b+19) ≠ 0 := fun e => ((step 15 (by decide)).mp e).2.1 h₁₈
    have h₂₂ : f (b+22) ≠ 0 := fun e => ((step 18 (by decide)).mp e).1 h₁₈
    exact (step 19 (by decide)).mpr ⟨h₁₉,h₂₂,by decide⟩
  intro h₄
  have h₅ : f (b+5) ≠ 0 := fun e => ((step 1 (by decide)).mp e).2.1 h₄
  have h₈ : f (b+8) ≠ 0 := fun e => ((step 4 (by decide)).mp e).1 h₄
  have h₉ := (step 5 (by decide)).mpr ⟨h₅,h₈,by decide⟩
  have h₁₀ : f (b+10) ≠ 0 := fun e => ((step 6 (by decide)).mp e).2.1 h₉
  have h₁₁ := (step 7 (by decide)).mpr ⟨h₇,h₁₀,by decide⟩
  have h₁₂ : f (b+12) ≠ 0 := fun e => ((step 8 (by decide)).mp e).2.1 h₁₁
  have h₁₃ : f (b+13) ≠ 0 := fun e => ((step 9 (by decide)).mp e).1 h₉
  have h₁₄ := (step 10 (by decide)).mpr ⟨h₁₀,h₁₃,by decide⟩
  have h₁₅ : f (b+15) ≠ 0 := fun e => ((step 11 (by decide)).mp e).1 h₁₁
  have h₁₈ : f (b+18) ≠ 0 := fun e => ((step 14 (by decide)).mp e).1 h₁₄
  exact ⟨(step 12 (by decide)).mpr ⟨h₁₂,h₁₅,by decide⟩,
    (step 18 (by decide)).mpr ⟨h₁₈,h₂₁,by decide⟩⟩

private theorem two_of_ne (x : Nat) (hx : x ≠ 2) : mex [0,x,1] = 2 := by
  have h := mex_not_mem [0,x,1]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  by_cases e : 2 < mex [0,x,1]
  · have he := mem_of_lt_mex e
    simp [Ne.symm hx] at he
  omega

set_option maxHeartbeats 900000 in
private theorem window14 (hr : Reads 1 4 (b+4) 20 172041) (hm : (b+20)%6 = 1)
    (d : Around14 (b+20)) (hf : Follows 1 4 b f) :
    f (b+29) = 2 ∧ f (b+30) = 0 ∧
    f (b+31) = mex (2 :: 0 :: divValues 1 4 (b+31)) ∧ f (b+32) = 0 := by
  have g₄ : 0 ∈ divValues 1 4 (b+4) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have h₄ : f (b+4) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₄
  obtain ⟨h₂₁,yes,_⟩ := branches14 hr (w := 0) (by decide) hf
  have h₂₃ : f (b+23) = 0 := yes h₄
  have h₂₄ : f (b+24) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show b+24-1 = b+23 by omega,h₂₃]
    simp
  have h₂₅ : f (b+25) = 0 := by
    rw [zero_iff hf (by omega),show b+25-4 = b+21 by omega,show b+25-1 = b+24 by omega]
    exact ⟨h₂₁,h₂₄,d.plus5⟩
  have h₂₆ : f (b+26) = 1 := by
    rw [first hf (by omega),show b+26-4 = b+22 by omega,show b+26-1 = b+25 by omega]
    exact ⟨by rw [ne_eq,zero_iff hf (by omega),show b+26-1 = b+25 by omega,h₂₅]; simp,
      not_first hf (by omega) (.inr (.inr d.plus2)),by rw [h₂₅]; decide,
      by rw [no_div (by omega)]; simp⟩
  have h₂₇ : f (b+27) = 2 := by
    rw [hf _ (by omega),show b+27-4 = b+23 by omega,show b+27-1 = b+26 by omega,
      h₂₃,h₂₆,show divValues 1 4 (b+27) = [0] from singleton d.plus7 (by omega)]
    decide
  have h₂₈ : f (b+28) ≠ 0 := fun e =>
    ((zero_iff hf (by omega)).mp e).2.2 d.plus8
  have e₂₈ : f (b+28) ≠ 2 := by
    intro e
    rw [hf _ (by omega),show b+28-1 = b+27 by omega,h₂₇] at e
    have h := mex_not_mem [f (b+28-4),2,0]
    rw [show divValues 1 4 (b+28) = [0] from singleton d.plus8 (by omega)] at e
    rw [e] at h
    simp at h
  have h₂₉ : f (b+29) = 2 := by
    rw [hf _ (by omega),show b+29-4 = b+25 by omega,show b+29-1 = b+28 by omega,
      h₂₅,show divValues 1 4 (b+29) = [1] from singleton d.plus9 (by omega)]
    exact two_of_ne _ e₂₈
  have h₃₀ : f (b+30) = 0 := by
    rw [hf _ (by omega),show b+30-4 = b+26 by omega,show b+30-1 = b+29 by omega,
      h₂₆,h₂₉,no_div (by omega)]
    decide
  have h₃₁ : f (b+31) = mex (2 :: 0 :: divValues 1 4 (b+31)) := by
    rw [hf _ (by omega),show b+31-4 = b+27 by omega,show b+31-1 = b+30 by omega,h₂₇,h₃₀]
  refine ⟨h₂₉,h₃₀,h₃₁,?_⟩
  rw [zero_iff hf (by omega),show b+32-4 = b+28 by omega,show b+32-1 = b+31 by omega,
    h₃₁,no_div (m := b+32) (by omega)]
  simp [h₂₈,mex_eq_zero_iff]

private theorem miss14 (hr : Reads 1 4 (b+4) 20 172041) (hm : (b+20)%6 = 1)
    (d : Around14 (b+20)) (hf : Follows 1 4 (b+1) f) (hs : f (b+4) = 0) :
    f (b+29) = 0 := by
  obtain ⟨_,_,no⟩ := branches14 hr (by decide) hf
  obtain ⟨h₁₆,h₂₂⟩ := no hs
  have h₂₀ : f (b+20) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show b+20-4 = b+16 by omega,h₁₆]
    simp
  have h₂₃ : f (b+23) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show b+23-1 = b+22 by omega,h₂₂]
    simp
  have h₂₄ : f (b+24) = 0 := by
    rw [zero_iff hf (by omega),show b+24-4 = b+20 by omega,show b+24-1 = b+23 by omega]
    exact ⟨h₂₀,h₂₃,by rw [no_div (by omega)]; simp⟩
  have h₂₅ : f (b+25) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show b+25-1 = b+24 by omega,h₂₄]
    simp
  have h₂₈ : f (b+28) ≠ 0 := fun e =>
    ((zero_iff hf (by omega)).mp e).2.2 d.plus8
  rw [zero_iff hf (by omega),show b+29-4 = b+25 by omega,show b+29-1 = b+28 by omega]
  exact ⟨h₂₅,h₂₈,by
    rw [show divValues 1 4 (b+29) = [1] from singleton d.plus9 (by omega)]
    decide⟩

theorem edge14 (hb : 4 ≤ b) (hr : Reads 1 4 (b+4) 20 172041) (hm : (b+20)%6 = 1)
    (d : Around14 (b+20)) : Edge 1 4 b 29 := by
  apply Edge.ofWindow (by decide) (by decide) hb (by decide) 2
  · exact fun _ hf => (window14 hr hm d hf).1
  · intro f g hf hg i hi
    obtain ⟨f₀,f₁,f₂,f₃⟩ := window14 hr hm d hf
    obtain ⟨g₀,g₁,g₂,g₃⟩ := window14 hr hm d hg
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact f₀.trans g₀.symm
    · exact f₁.trans g₁.symm
    · exact f₂.trans g₂.symm
    · exact f₃.trans g₃.symm
  have hf := (guess_legal (by decide : 0 < 1) (by decide : 1 < 4)
    (show 4 ≤ b+1 by omega) (by decide : 0 ≤ 1)).1
  rw [miss14 hr hm d hf (by rw [guess,ite_eq_right (by omega)])]
  decide

/-- Exactly 3,694,326 starts have this first absolute full agreement. -/
theorem ray_full_range14 (b : Nat) :
    AtHeap 1 4 b (rayStart14+3694354) ↔
      rayStart14 ≤ b ∧ b ≤ rayStart14+3694325 := by
  apply ray14.range ray_numerical14 (by decide) _ b
  exact edge14 (by omega) ray14.right (by decide +kernel) ray_digits14

theorem ray_full_interval14 (k : Nat) (hk : k ≤ 3694325) (c : Nat) :
    FullBound 1 4 (rayStart14+k) c ↔ 3694354-k ≤ c := by
  rw [((ray_full_range14 _).mpr ⟨by omega,by omega⟩) c]
  omega

private theorem zeroEdge14 (hb : 4 ≤ b) (hr : Reads 1 4 (b+4) 20 172041) :
    LocalBound 1 4 b 21 ∧ ¬LocalBound 1 4 (b+1) 20 := by
  have g₄ : 0 ∈ divValues 1 4 (b+4) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have safe {f : Nat → Nat} (hf : Follows 1 4 b f) :
      f (b+21) ≠ 0 ∧ f (b+22) ≠ 0 ∧ f (b+23) = 0 ∧ f (b+24) ≠ 0 := by
    have h₄ : f (b+4) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₄
    obtain ⟨h₂₁,yes,_⟩ := branches14 hr (w := 0) (by decide) hf
    have h₂₃ := yes h₄
    refine ⟨h₂₁,?_,h₂₃,?_⟩
    · rw [show b+22 = b+23-1 by omega]
      exact ((zero_iff hf (by omega)).mp h₂₃).2.1
    rw [ne_eq,zero_iff hf (by omega),show b+24-1 = b+23 by omega,h₂₃]
    simp
  constructor
  · intro f g hf hg
    obtain ⟨f₁,f₂,f₃,f₄⟩ := safe hf.1
    obtain ⟨g₁,g₂,g₃,g₄⟩ := safe hg.1
    apply propagate (by decide) (by decide) hf.1 hg.1
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · exact iff_of_false f₁ g₁
    · exact iff_of_false f₂ g₂
    · exact iff_of_true f₃ g₃
    · exact iff_of_false f₄ g₄
  intro h
  have hz := guess_legal (by decide : 0 < 1) (by decide : 1 < 4)
    (show 4 ≤ b+1 by omega) (by decide : 0 ≤ 1)
  have ht := guess_legal (by decide : 0 < 1) (by decide : 1 < 4) hb (by decide : 0 ≤ 1)
  have he := h _ _ hz (legal_later (by decide) (by decide) ht 1) (b+22) (by omega)
  have hs : guess 1 4 (b+1) 0 (b+4) = 0 := by rw [guess,ite_eq_right (by omega)]
  exact (safe ht.1).2.1 (he.mp (((branches14 hr (by decide) hz.1).2.2 hs).2))

theorem Flip14.outcome_range {a n : Nat} (h : Flip14 a n) (b : Nat) :
    OutcomeAtHeap 1 4 b (a+n) ↔ a ≤ b ∧ b ≤ a+(n-21) := by
  have := h.valid
  have hr : Reads 1 4 (a+(n-21)+4) 20 172041 := by
    rw [show a+(n-21)+4 = a+(n-17) by omega]
    exact h.right
  have e := zeroEdge14 (by omega) hr
  apply h.zero_range (by omega) _ _ b
  · rw [show n-(n-21) = 21 by omega]
    exact e.1
  · rw [show n-(n-21) = 21 by omega]
    exact e.2

theorem ray_zero_range14 (b : Nat) :
    OutcomeAtHeap 1 4 b (rayStart14+3694346) ↔
      rayStart14 ≤ b ∧ b ≤ rayStart14+3694325 :=
  ray14.outcome_range b

theorem ray_coincide14 (b : Nat) :
    OutcomeAtHeap 1 4 b (rayStart14+3694346) ↔ AtHeap 1 4 b (rayStart14+3694354) :=
  (ray_zero_range14 b).trans (ray_full_range14 b).symm

end IMark.Long.Sparse
