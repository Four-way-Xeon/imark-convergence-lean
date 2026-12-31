import IMark.Research.SparseRange
import IMark.Research.SparseFull23

/-!
# Sharp full-value intervals at the two mixed powers

The two terminal words are both 111. At the triple centre the latest
possible restart includes the whole word. At the unscaled centre one
needs seventeen additional letters on its left. This separates full
numerical synchronization from the zero-only dictionary.
-/

namespace IMark.Long.Sparse

open Facts IMark.Long.Tracks

variable {b m : Nat} {f : Nat → Nat}

private theorem common23 (hr : Reads 2 3 (m+1) 3 7) (hm : m%6 = 1)
    (d₅ : 0 ∉ divValues 2 3 (m+5)) (hf : Follows 2 3 b f) (hb : b+3 ≤ m+1) :
    f (m+1) ≠ 0 ∧ f (m+2) ≠ 0 ∧ f (m+3) ≠ 0 ∧ f (m+4) = 0 ∧ f (m+5) = 0 := by
  have g₁ : 0 ∈ divValues 2 3 (m+1) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have g₂ : 0 ∈ divValues 2 3 (m+2) :=
    gate_bit (z := true) (i := 1) hr (by decide) (by decide) rfl
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
  have h₁ : f (m+1) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₁
  have h₂ : f (m+2) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₂
  have h₃ : f (m+3) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₃
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · rw [zero_iff hf (by omega),show m+4-3 = m+1 by omega,show m+4-2 = m+2 by omega]
    exact ⟨h₁,h₂,by rw [no_div (by omega)]; simp⟩
  rw [zero_iff hf (by omega),show m+5-3 = m+2 by omega,show m+5-2 = m+3 by omega]
  exact ⟨h₂,h₃,d₅⟩

private theorem tripleWindow (hr : Reads 2 3 (m+1) 3 7) (hm : m%6 = 1)
    (d : Around23 m) (hf : Follows 2 3 b f) (hb : m = b+2) :
    f (b+11) = 0 ∧ f (b+12) = 0 ∧ f (b+13) = 1 := by
  obtain ⟨_,_,_,h₄,h₅⟩ := common23 hr hm d.plus5 hf (by omega)
  have h₆ : f (m+6) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+6-2 = m+4 by omega,h₄]
    simp
  have h₇ : f (m+7) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+7-3 = m+4 by omega,h₄]
    simp
  have h₈ : f (m+8) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+8-3 = m+5 by omega,h₅]
    simp
  have e₈ := not_first hf (m := m+8) (by omega) (.inr (.inr d.plus8))
  have h₉ : f (m+9) = 0 := by
    rw [zero_iff hf (by omega),show m+9-3 = m+6 by omega,show m+9-2 = m+7 by omega]
    exact ⟨h₆,h₇,d.plus9⟩
  rw [show b+11 = m+9 by omega,show b+12 = m+10 by omega,show b+13 = m+11 by omega]
  refine ⟨h₉,?_,?_⟩
  · rw [zero_iff hf (by omega),show m+10-3 = m+7 by omega,show m+10-2 = m+8 by omega]
    exact ⟨h₇,h₈,by rw [no_div (by omega)]; simp⟩
  rw [first hf (by omega),show m+11-3 = m+8 by omega,show m+11-2 = m+9 by omega]
  exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+11-2 = m+9 by omega,h₉]; simp,
    e₈,by rw [h₉]; decide,d.plus11⟩

private theorem tripleMiss (hr : Reads 2 3 (m+1) 3 7) (hm : m%6 = 1)
    (hf : Follows 2 3 (b+1) f) (hb : m = b+2) (hs : f (m+1) = 0) :
    f (b+11) ≠ 0 := by
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
  have h₃ : f (m+3) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₃
  have h₄ : f (m+4) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+4-3 = m+1 by omega,hs]
    simp
  have h₆ : f (m+6) = 0 := by
    rw [zero_iff hf (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega]
    exact ⟨h₃,h₄,by rw [no_div (by omega)]; simp⟩
  rw [ne_eq,zero_iff hf (by omega),show b+11-3 = m+6 by omega,h₆]
  simp

theorem triple_edge23 (hb : 3 ≤ b) (hr : Reads 2 3 (b+3) 3 7) (hm : (b+2)%6 = 1)
    (d : Around23 (b+2)) : Edge 2 3 b 11 := by
  have good {t : Nat → Nat} (hf : Follows 2 3 b t) := tripleWindow hr hm d hf rfl
  apply Edge.ofWindow (by decide) (by decide) hb (by decide) 0
  · exact fun _ hf => (good hf).1
  · intro f g hf hg i hi
    obtain ⟨f₀,f₁,f₂⟩ := good hf
    obtain ⟨g₀,g₁,g₂⟩ := good hg
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact f₀.trans g₀.symm
    · exact f₁.trans g₁.symm
    · exact f₂.trans g₂.symm
  have hf := (guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
    (show 3 ≤ b+1 by omega) (by decide : 0 ≤ 1)).1
  exact tripleMiss hr hm hf rfl (by rw [guess,ite_eq_right (by omega)])

/-- The maximal interval has exactly 3,926,099 starts. -/
theorem triple_full_range23 (b : Nat) :
    AtHeap 2 3 b (tripleStart+3926109) ↔
      tripleStart ≤ b ∧ b ≤ tripleStart+3926098 := by
  apply triple23.range triple_numerical_full23 (by decide) _ b
  exact triple_edge23 (by omega) triple23.right (by decide +kernel) triple_digits23

theorem triple_full_interval23 (k : Nat) (hk : k ≤ 3926098) (c : Nat) :
    FullBound 2 3 (tripleStart+k) c ↔ 3926109-k ≤ c := by
  rw [((triple_full_range23 _).mpr ⟨by omega,by omega⟩) c]
  omega

/-- Three consecutive zero indicators from a certified half-size slice.
Only the type of the source window is inspected, never its generated name. -/
private def halfSlice (x : Nat) : Lean.MetaM Lean.Expr := do
  let n := Lean.mkRawNatLit
  for (name,info) in (← Lean.getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Known 3 do continue
    unless ty.getAppArgs[0]!.rawNatLit? == some 2 &&
      ty.getAppArgs[1]!.rawNatLit? == some 3 do continue
    let w := ty.appArg!
    unless w.isAppOfArity ``Window.mk 3 do continue
    let some b := w.getAppArgs[0]!.rawNatLit? | continue
    let some size := w.getAppArgs[1]!.rawNatLit? | continue
    unless b ≤ x && x+3 ≤ b+size do continue
    let yes := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ .zero])
      (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
    return Lean.mkAppN (Lean.mkConst ``Facts.cut)
      #[n 2,n 3,n x,n 3,n 6,w,Lean.mkConst name,yes]
  throwError "no certified slice at half-size position {x}"

open Lean.Elab.Term in
elab "terminalHalf% " x:num : term => halfSlice x.getNat

set_option maxHeartbeats 10000000 in
private theorem lastHalf :
    Known 2 3 ⟨(rayStart+3149505-11)/2,3,6⟩ := by
  rw [ray_start_eq]
  exact terminalHalf% 1811278240033217420143871443999788530888336553377995147255952830

structure Side23 (m : Nat) : Prop where
  eleven : 0 ∉ divValues 2 3 (m-11)
  nine : 0 ∈ divValues 2 3 (m-9)
  seven : 0 ∈ divValues 2 3 (m-7)
  four : 0 ∉ divValues 2 3 (m-4)
  fourOne : 1 ∉ divValues 2 3 (m-4)

private theorem side23 {a n : Nat} (h : Flip23 a n 1601) (he : m = a+(n-1))
    (hm : m%6 = 1) (d : Mixed23 m)
    (half : Known 2 3 ⟨(m-11)/2,3,6⟩) : Side23 m := by
  have := h.valid
  change ∀ i, i < 3 → ((6 : Nat).testBit i = true ↔ value 2 3 ((m-11)/2+i) = 0) at half
  have e₁₁ : value 2 3 ((m-11)/2) ≠ 0 := by
    have t := half 0 (by decide)
    change ((6 : Nat).testBit 0 = true ↔ value 2 3 ((m-11)/2+0) = 0) at t
    simpa using (show ¬ (6 : Nat).testBit 0 = true by decide) ∘ t.mpr
  have e₉ : value 2 3 ((m-9)/2) = 0 := by
    rw [show (m-9)/2 = (m-11)/2+1 by omega]
    exact (half 1 (by decide)).mp (by decide)
  have e₇ : value 2 3 ((m-7)/2) = 0 := by
    rw [show (m-7)/2 = (m-11)/2+2 by omega]
    exact (half 2 (by decide)).mp (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [divValues,divisions,show ¬3 ∣ m-11 by omega,show 2 ∣ m-11 by omega,
      show 0 < m-11 by omega,Ne.symm e₁₁]
  · exact openGate 2 3 (m-9) 0 2 (by apply decide_eq_true; omega) e₉
  · exact openGate 2 3 (m-7) 0 2 (by apply decide_eq_true; omega) e₇
  · have hf := (guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
      (show 3 ≤ a by omega) (by decide : 0 ≤ 1)).1
    have hz : guess 2 3 a 0 (m-4) = 0 := by
      rw [show m-4 = a+(n-8+3) by omega,← h.history _ hf 3 (by decide)]
      change (recentBits 2 1601 (decide (guess 2 3 a 0 (a+2) = 0))).testBit 3 = true
      rw [guess,ite_eq_right (by omega)]
      decide
    exact ((zero_iff hf (by omega)).mp hz).2.2
  · have e₁₀ : value 2 3 ((m-10)/3) = 1 := by
      simpa [divValues,divisions,show ¬2 ∣ m-10 by omega,
        show 3 ∣ m-10 by omega,show 0 < m-10 by omega,eq_comm] using d.ten
    have e₄ : value 2 3 ((m-4)/3) ≠ 1 :=
      not_first (real_follows (by decide : 0 < 2) (by decide : 2 < 3) 0) (by omega)
        (.inr (.inl (by rw [show (m-4)/3-2 = (m-10)/3 by omega,e₁₀])))
    simp [divValues,divisions,show ¬2 ∣ m-4 by omega,
      show 3 ∣ m-4 by omega,show 0 < m-4 by omega,Ne.symm e₄]

theorem ray_side23 : Side23 (rayStart+3149505) :=
  side23 ray23 rfl (by decide +kernel) ray_digits23 lastHalf

/- With the first update at m-16, the value at m-2 is necessarily one.
If m-8 is zero, then m-4 is zero. Otherwise m-5 is zero and the
one at m-12 propagates an exclusion through m-9, m-7 and m-4. -/
set_option maxHeartbeats 1000000 in
private theorem mixedOne (hm : m%6 = 1) (d : Mixed23 m) (e : Side23 m)
    (hf : Follows 2 3 b f) (hb : m = b+19) : f (m-2) = 1 := by
  have h₇ : f (m-7) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.2 e.seven
  have e₅ := not_first hf (m := m-5) (by omega) (.inr (.inr d.five))
  have use (h₂ : f (m-2) ≠ 0) (e₄ : f (m-4) ≠ 1) : f (m-2) = 1 :=
    (first hf (by omega)).mpr ⟨h₂,e₅,e₄,by rw [no_div (by omega)]; simp⟩
  by_cases h₈ : f (m-8) = 0
  · have h₆ : f (m-6) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.1 h₈
    have h₄ : f (m-4) = 0 := (zero_iff hf (by omega)).mpr ⟨h₇,h₆,e.four⟩
    exact use (fun hz => ((zero_iff hf (by omega)).mp hz).2.1 h₄) (by omega)
  have h₅ : f (m-5) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₈,h₇,by rw [singleton d.five (by omega)]; decide⟩
  have h₁₆ : f (m-16) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.2 d.sixteen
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
  exact use (fun hz => ((zero_iff hf (by omega)).mp hz).1 h₅)
    (not_first hf (by omega) (.inl e₇))

private theorem mixedWindow (hr : Reads 2 3 (m+1) 3 7) (hm : m%6 = 1)
    (d : Mixed23 m) (e : Side23 m) (hf : Follows 2 3 b f) (hb : m = b+19) :
    f (b+22) = 1 ∧ f (b+23) = 0 ∧ f (b+24) = 0 := by
  obtain ⟨_,_,h₃,h₄,h₅⟩ := common23 hr hm d.plus5 hf (by omega)
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
  have e₂ := mixedOne hm d e hf hb
  have e₀ := not_first hf (m := m) (by omega) (.inr (.inl e₂))
  have e₁ := not_first hf (m := m+1) (by omega)
    (.inl (by rw [show m+1-3 = m-2 by omega,e₂]))
  rw [show b+22 = m+3 by omega,show b+23 = m+4 by omega,show b+24 = m+5 by omega]
  refine ⟨?_,h₄,h₅⟩
  rw [first hf (by omega),Nat.add_sub_cancel,show m+3-2 = m+1 by omega]
  exact ⟨h₃,e₀,e₁,by rw [singleton g₃ (by omega)]; decide⟩

set_option maxHeartbeats 1000000 in
private theorem mixedMiss (hr : Reads 2 3 (m+1) 3 7) (hm : m%6 = 1)
    (d : Mixed23 m) (e : Side23 m) (hf : Follows 2 3 (b+1) f) (hb : m = b+19)
    (z₁₈ : f (m-18) = 0) (z₁₆ : f (m-16) = 0) : f (b+22) ≠ 1 := by
  have h₁₅ : f (m-15) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 z₁₈
  have h₁₄ : f (m-14) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.1 z₁₆
  have h₁₃ : f (m-13) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 z₁₆
  have h₁₂ : f (m-12) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₁₅,h₁₄,by rw [no_div (by omega)]; simp⟩
  have h₁₁ : f (m-11) = 0 := (zero_iff hf (by omega)).mpr ⟨h₁₄,h₁₃,e.eleven⟩
  have h₉ : f (m-9) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 h₁₂
  have h₈ : f (m-8) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 h₁₁
  have h₇ : f (m-7) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.2 e.seven
  have h₆ : f (m-6) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₉,h₈,by rw [no_div (by omega)]; simp⟩
  have h₅ : f (m-5) = 0 := (zero_iff hf (by omega)).mpr
    ⟨h₈,h₇,by rw [singleton d.five (by omega)]; decide⟩
  have h₄ : f (m-4) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.1 h₆
  have h₃ : f (m-3) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).1 h₆
  have e₉ : f (m-9) = 1 := by
    rw [hf _ (by omega),show m-9-3 = m-12 by omega,show m-9-2 = m-11 by omega,
      h₁₂,h₁₁,singleton e.nine (by omega)]
    decide
  have e₇ := not_first hf (m := m-7) (by omega) (.inr (.inl e₉))
  have e₄ : f (m-4) = 1 := (first hf (by omega)).mpr
    ⟨h₄,e₇,by rw [show m-4-2 = m-6 by omega,h₆]; decide,e.fourOne⟩
  have e₃ : f (m-3) = 1 := (first hf (by omega)).mpr
    ⟨h₃,by rw [show m-3-3 = m-6 by omega,h₆]; decide,
      by rw [show m-3-2 = m-5 by omega,h₅]; decide,d.three⟩
  have e₂ := not_first hf (m := m-2) (by omega) (.inr (.inl e₄))
  have e₁ := not_first hf (m := m-1) (by omega) (.inr (.inl e₃))
  have g₁ : 0 ∈ divValues 2 3 (m+1) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have t₁ : f (m+1) = 1 := by
    rw [first hf (by omega),show m+1-3 = m-2 by omega,show m+1-2 = m-1 by omega]
    exact ⟨fun hz => ((zero_iff hf (by omega)).mp hz).2.2 g₁,e₂,e₁,
      by rw [singleton g₁ (by omega)]; decide⟩
  exact not_first hf (by omega) (.inr (.inl (by rw [show b+22-2 = m+1 by omega,t₁])))

theorem ray_edge23 (hb : 3 ≤ b) (hr : Reads 2 3 (b+20) 3 7) (hm : (b+19)%6 = 1)
    (d : Mixed23 (b+19)) (e : Side23 (b+19)) : Edge 2 3 b 22 := by
  have good {t : Nat → Nat} (hf : Follows 2 3 b t) := mixedWindow hr hm d e hf rfl
  apply Edge.ofWindow (by decide) (by decide) hb (by decide) 1
  · exact fun _ hf => (good hf).1
  · intro f g hf hg i hi
    obtain ⟨f₀,f₁,f₂⟩ := good hf
    obtain ⟨g₀,g₁,g₂⟩ := good hg
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact f₀.trans g₀.symm
    · exact f₁.trans g₁.symm
    · exact f₂.trans g₂.symm
  have hf := (guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
    (show 3 ≤ b+1 by omega) (by decide : 0 ≤ 1)).1
  exact mixedMiss hr hm d e hf rfl (by rw [guess,ite_eq_right (by omega)])
    (by rw [guess,ite_eq_right (by omega)])

/-- Exactly 3,149,487 starts. This is 17 fewer than the distance
between the consecutive zero-dictionary entries in this example. -/
theorem ray_full_range23 (b : Nat) :
    AtHeap 2 3 b (rayStart+3149508) ↔ rayStart ≤ b ∧ b ≤ rayStart+3149486 := by
  apply ray23.range ray_numerical_full23 (by decide) _ b
  exact ray_edge23 (by omega) ray23.right (by decide +kernel) ray_digits23 ray_side23

theorem ray_full_interval23 (k : Nat) (hk : k ≤ 3149486) (c : Nat) :
    FullBound 2 3 (rayStart+k) c ↔ 3149508-k ≤ c := by
  rw [((ray_full_range23 _).mpr ⟨by omega,by omega⟩) c]
  omega

private theorem zeroEdge23 (hr : Reads 2 3 (b+3) 3 7) : LocalBound 2 3 b 3 := by
  intro f g hf hg
  apply propagate (by decide) (by decide) hf.1 hg.1
  intro i hi
  have hz : (7 : Nat).testBit i = true := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  have gate : 0 ∈ divValues 2 3 (b+(3+i)) :=
    gate_bit (z := true) hr hi hz (by omega)
  exact iff_of_false (fun e => ((zero_iff hf.1 (by omega)).mp e).2.2 gate)
    (fun e => ((zero_iff hg.1 (by omega)).mp e).2.2 gate)

theorem Flip23.outcome_range {a n k : Nat} (h : Flip23 a n k) (b : Nat) :
    OutcomeAtHeap 2 3 b (a+n) ↔ a ≤ b ∧ b ≤ a+(n-3) := by
  have := h.valid
  apply h.zero_range (by omega) _ _ b
  · rw [show n-(n-3) = 3 by omega]
    apply zeroEdge23
    rw [show a+(n-3)+3 = a+n by omega]
    exact h.right
  exact LocalBound.seed (by decide) (by decide) (by omega) (by omega)

theorem triple_zero_range23 (b : Nat) :
    OutcomeAtHeap 2 3 b (tripleStart+3926101) ↔
      tripleStart ≤ b ∧ b ≤ tripleStart+3926098 :=
  triple23.outcome_range b

theorem ray_zero_range23 (b : Nat) :
    OutcomeAtHeap 2 3 b (rayStart+3149506) ↔
      rayStart ≤ b ∧ b ≤ rayStart+3149503 :=
  ray23.outcome_range b

theorem triple_coincide23 (b : Nat) :
    OutcomeAtHeap 2 3 b (tripleStart+3926101) ↔ AtHeap 2 3 b (tripleStart+3926109) :=
  (triple_zero_range23 b).trans (triple_full_range23 b).symm

/-- Exactly seventeen restarts retain the original outcome deadline
while losing the original full numerical deadline. -/
theorem ray_mismatch23 (b : Nat) :
    OutcomeAtHeap 2 3 b (rayStart+3149506) ∧ ¬AtHeap 2 3 b (rayStart+3149508) ↔
      rayStart+3149487 ≤ b ∧ b ≤ rayStart+3149503 := by
  rw [ray_zero_range23,ray_full_range23]
  omega

/-- On all seventeen exceptional restarts even the original full
deadline is too early. -/
theorem ray_later23 (k : Nat) (lo : 3149487 ≤ k) (hi : k ≤ 3149503) :
    Exact 2 3 (rayStart+k) (3149506-k) ∧
    ¬ FullBound 2 3 (rayStart+k) (3149508-k) := by
  have hz := (ray_zero_range23 (rayStart+k)).mpr ⟨by omega,by omega⟩
  refine ⟨fun c => (hz c).trans (by omega),?_⟩
  intro hc
  have edge := ray_edge23 (b := rayStart+3149486) (by omega) ray23.right
    (by decide +kernel) ray_digits23 ray_side23
  exact edge.bad (hc.pull (by decide) (by decide) (by omega) (by omega))

end IMark.Long.Sparse
