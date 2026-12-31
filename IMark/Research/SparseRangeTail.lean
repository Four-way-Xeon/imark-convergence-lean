import IMark.Research.SparseRange23

/-!
# The remaining seventeen starts at the unscaled centre

The zero indicators agree from m+1. Among the starts sharing this
deadline, the last seventeen have a second complete numerical deadline
m+9 instead of m+3. A value of one at m+3 is equivalent to a value
of three at m+8, so the extra delay is forced.
-/

namespace IMark.Long.Sparse

open Facts IMark.Long.Tracks

variable {a b m n : Nat} {f g : Nat → Nat}

/- Reuse a one-digit certificate from the search for the mixed
boundary data. The expression is selected by its full proposition. -/
open Lean Elab.Term in
elab "previousOne% " x:num : term => do
  let ty := mkAppN (mkConst ``Fact)
    #[mkRawNatLit 2,mkRawNatLit 3,mkRawNatLit x.getNat,mkRawNatLit 1,mkConst ``Bool.true]
  for (name,info) in (← getEnv).constants.toList do
    if info.type == ty then return mkConst name
  throwError "no certified one at {x.getNat}"

set_option maxHeartbeats 10000000 in
private theorem thirdFive : value 2 3 ((rayStart+3149505+5)/3) = 1 := by
  rw [ray_start_eq]
  exact previousOne% 1207518826688811613429247629333192353925557702251996764837301892

structure Tail23 (m : Nat) : Prop where
  plus5 : 0 ∉ divValues 2 3 (m+5)
  plus8 : 1 ∈ divValues 2 3 (m+8)
  plus9 : 0 ∉ divValues 2 3 (m+9)
  plus11 : 1 ∉ divValues 2 3 (m+11)

set_option maxHeartbeats 900000 in
theorem tail23 (hm : m%36 = 31) (hr : Reads 2 3 (m+1) 3 7)
    (d : Mixed23 m) (e : value 2 3 ((m+5)/3) = 1) : Tail23 m := by
  have ht := real_follows (u := 2) (v := 3) (by decide) (by decide) 0
  have g₁ : 0 ∈ divValues 2 3 (m+1) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have g₂ : 0 ∈ divValues 2 3 (m+2) :=
    gate_bit (z := true) (i := 1) hr (by decide) (by decide) rfl
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
  have h₁ : value 2 3 ((m+1)/2) = 0 := by
    simpa [divValues,divisions,show ¬3 ∣ m+1 by omega,
      show 2 ∣ m+1 by omega,eq_comm] using g₁
  have h₂ : value 2 3 ((m+2)/3) = 0 := by
    simpa [divValues,divisions,show ¬2 ∣ m+2 by omega,
      show 3 ∣ m+2 by omega,eq_comm] using g₂
  have h₃ : value 2 3 ((m+3)/2) = 0 := by
    simpa [divValues,divisions,show ¬3 ∣ m+3 by omega,
      show 2 ∣ m+3 by omega,eq_comm] using g₃
  have e₇ : value 2 3 ((m+7)/2) = 1 := by
    rw [ht _ (by omega),show (m+7)/2-3 = (m+1)/2 by omega,
      show (m+7)/2-2 = (m+3)/2 by omega,h₁,h₃,no_div (by omega)]
    decide
  have e₈ : value 2 3 ((m+8)/3) = 1 := by
    have hm₁ : value 2 3 ((m-1)/3) ≠ 1 := by
      intro hh
      exact d.one (openGate 2 3 (m-1) 1 3 (by apply decide_eq_true; omega) hh)
    rw [first ht (by omega),show (m+8)/3-3 = (m-1)/3 by omega,
      show (m+8)/3-2 = (m+2)/3 by omega]
    exact ⟨by rw [ne_eq,zero_iff ht (by omega),show (m+8)/3-2 = (m+2)/3 by omega,h₂]; simp,
      hm₁,by rw [h₂]; decide,by rw [no_div (by omega)]; simp⟩
  have e₉ : value 2 3 ((m+9)/2) ≠ 0 := by
    rw [ne_eq,zero_iff ht (by omega),show (m+9)/2-3 = (m+3)/2 by omega,h₃]
    simp
  have ea : value 2 3 ((m+11)/2) ≠ 1 := not_first ht (by omega)
    (.inr (.inl (by rw [show (m+11)/2-2 = (m+7)/2 by omega,e₇])))
  have eb : value 2 3 ((m+11)/3) ≠ 1 := not_first ht (by omega)
    (.inr (.inl (by rw [show (m+11)/3-2 = (m+5)/3 by omega,e])))
  refine ⟨d.plus5,openGate 2 3 (m+8) 1 3 (by apply decide_eq_true; omega) e₈,?_,?_⟩
  · exact closed 2 3 (m+9) 0 (away 2 3 (m+9) 0 2 e₉)
      (skip 2 3 (m+9) 0 3 (by apply decide_eq_true; omega))
  exact closed 2 3 (m+11) 1 (away 2 3 (m+11) 1 2 ea) (away 2 3 (m+11) 1 3 eb)

theorem ray_tail23 : Tail23 (rayStart+3149505) :=
  tail23 (by decide +kernel) ray23.right ray_digits23 thirdFive

/- A single numerical bit at m+3 determines the two possible values
at m+8. The next three digits are fixed for every earlier restart. -/
set_option maxHeartbeats 1200000 in
theorem Tail23.transfer (d : Tail23 m) (hm : m%6 = 1) (hr : Reads 2 3 (m+1) 3 7)
    (hb : b+3 ≤ m+1) (hf : Follows 2 3 b f) :
    f (m+4) = 0 ∧ f (m+5) = 0 ∧
    f (m+8) = (if f (m+3) = 1 then 3 else 2) ∧
    f (m+9) = 0 ∧ f (m+10) = 0 ∧ f (m+11) = 1 := by
  have g₁ : 0 ∈ divValues 2 3 (m+1) :=
    gate_bit (z := true) (i := 0) hr (by decide) (by decide) rfl
  have g₂ : 0 ∈ divValues 2 3 (m+2) :=
    gate_bit (z := true) (i := 1) hr (by decide) (by decide) rfl
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
  have h₁ : f (m+1) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₁
  have h₂ : f (m+2) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₂
  have h₃ : f (m+3) ≠ 0 := fun e => ((zero_iff hf (by omega)).mp e).2.2 g₃
  have h₄ : f (m+4) = 0 := by
    rw [zero_iff hf (by omega),show m+4-3 = m+1 by omega,show m+4-2 = m+2 by omega]
    exact ⟨h₁,h₂,by rw [no_div (by omega)]; simp⟩
  have h₅ : f (m+5) = 0 := by
    rw [zero_iff hf (by omega),show m+5-3 = m+2 by omega,show m+5-2 = m+3 by omega]
    exact ⟨h₂,h₃,d.plus5⟩
  have h₆ : f (m+6) = if f (m+3) = 1 then 2 else 1 := by
    split
    next hs =>
      rw [hf _ (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega,
        hs,h₄,no_div (by omega)]
      decide
    next hs =>
      rw [first hf (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega]
      exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+6-2 = m+4 by omega,h₄]; simp,
        hs,by rw [h₄]; decide,by rw [no_div (by omega)]; simp⟩
  have h₇ : f (m+7) ≠ 0 := by
    rw [ne_eq,zero_iff hf (by omega),show m+7-3 = m+4 by omega,h₄]
    simp
  have h₈ : f (m+8) = (if f (m+3) = 1 then 3 else 2) := by
    rw [hf _ (by omega),show m+8-3 = m+5 by omega,show m+8-2 = m+6 by omega,
      h₅,h₆,singleton d.plus8 (by omega)]
    split <;> decide
  have h₉ : f (m+9) = 0 := by
    rw [zero_iff hf (by omega),show m+9-3 = m+6 by omega,show m+9-2 = m+7 by omega]
    exact ⟨by rw [h₆]; split <;> decide,h₇,d.plus9⟩
  have h₁₀ : f (m+10) = 0 := by
    rw [zero_iff hf (by omega),show m+10-3 = m+7 by omega,show m+10-2 = m+8 by omega]
    exact ⟨h₇,by rw [h₈]; split <;> decide,by rw [no_div (by omega)]; simp⟩
  refine ⟨h₄,h₅,h₈,h₉,h₁₀,?_⟩
  rw [first hf (by omega),show m+11-3 = m+8 by omega,show m+11-2 = m+9 by omega]
  exact ⟨by rw [ne_eq,zero_iff hf (by omega),show m+11-2 = m+9 by omega,h₉]; simp,
    by rw [h₈]; split <;> decide,by rw [h₉]; decide,d.plus11⟩

private theorem firstThree (h : Flip23 a n 1601) (he : m = a+(n-1)) (hm : m%6 = 1)
    (d : Mixed23 m) : guess 2 3 a 0 (m+3) = 1 := by
  have := h.valid
  let f := guess 2 3 a 0
  have hf : Follows 2 3 a f := (Rank.guess_zero_legal h.game a).1
  have hs : f (a+2) = 0 := by unfold f; rw [guess,ite_eq_right (by omega)]
  have h₄ : f (m-4) = 0 := by
    rw [show m-4 = a+(n-8+3) by omega,← h.history f hf 3 (by decide)]
    change (recentBits 2 1601 (decide (f (a+2) = 0))).testBit 3 = true
    rw [hs]
    decide
  have h₂ : f (m-2) ≠ 0 := fun hz => ((zero_iff hf (by omega)).mp hz).2.1 h₄
  have e₅ := not_first hf (m := m-5) (by omega) (.inr (.inr d.five))
  have e₂ : f (m-2) = 1 := (first hf (by omega)).mpr
    ⟨h₂,e₅,by rw [show m-2-2 = m-4 by omega,h₄]; decide,
      by rw [no_div (by omega)]; simp⟩
  have e₀ := not_first hf (m := m) (by omega) (.inr (.inl e₂))
  have e₁ := not_first hf (m := m+1) (by omega)
    (.inl (by rw [show m+1-3 = m-2 by omega,e₂]))
  have hr : Reads 2 3 (a+n) 3 7 := h.right
  have g₃ : 0 ∈ divValues 2 3 (m+3) :=
    gate_bit (z := true) (i := 2) hr (by decide) (by decide) (by omega)
  change f (m+3) = 1
  rw [first hf (by omega),Nat.add_sub_cancel,show m+3-2 = m+1 by omega]
  exact ⟨fun hz => ((zero_iff hf (by omega)).mp hz).2.2 g₃,
    e₀,e₁,by rw [singleton g₃ (by omega)]; decide⟩

private theorem earlierTail (d : Tail23 m) (hm : m%6 = 1) (hr : Reads 2 3 (m+1) 3 7)
    (hb : b+3 ≤ m+1) (hf : Legal 2 3 b f) (hf₃ : f (m+3) = 1)
    {c : Nat} (hc : FullBound 2 3 b c) (he : b+c ≤ m+8) :
    FullBound 2 3 b (m+3-b) := by
  have one (t : Nat → Nat) (ht : Legal 2 3 b t) : t (m+3) = 1 := by
    have eq := hc t f ht hf (m+8) he
    rw [(d.transfer hm hr hb ht.1).2.2.1,(d.transfer hm hr hb hf.1).2.2.1,
      ite_eq_left hf₃] at eq
    split at eq
    · assumption
    omega
  intro p q hp hq
  obtain ⟨p₄,p₅,_⟩ := d.transfer hm hr hb hp.1
  obtain ⟨q₄,q₅,_⟩ := d.transfer hm hr hb hq.1
  apply complete (by decide) (by decide) hp.1 hq.1
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rw [Nat.add_sub_of_le (show b ≤ m+3 by omega)]
  rcases this with rfl|rfl|rfl
  · exact (one _ hp).trans (one _ hq).symm
  · exact p₄.trans q₄.symm
  · exact p₅.trans q₅.symm

/-- A complete numerical deadline splits in two. If a restart at a
settles from m+3, the next one does not, and one legal trajectory has
value one there, then all starts a+1 through m-2 first settle at m+9. -/
theorem Tail23.second (d : Tail23 m) (hm : m%6 = 1) (hr : Reads 2 3 (m+1) 3 7)
    (ha : 3 ≤ a) (ha' : a+3 ≤ m) (edge : Edge 2 3 a (m+3-a))
    (hf : Legal 2 3 a f) (hf₃ : f (m+3) = 1) (b : Nat) :
    AtHeap 2 3 b (m+9) ↔ a+1 ≤ b ∧ b ≤ m-2 := by
  constructor
  · intro ht
    constructor
    · by_cases hb : a+1 ≤ b
      · exact hb
      have old := edge.good.pull (by decide) (by decide) (b := b) (c := m+3-b)
        (by omega) (by omega)
      have := (ht _).mp old
      omega
    by_cases hb : b ≤ m-2
    · exact hb
    have hl := (ht (m+9-b)).mpr (by omega)
    by_cases he : b ≤ m+9
    · have later := hl.pull (by decide) (by decide) (b := m-1) (c := 10)
        (by omega) (by omega)
      have hz := guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
        (show 3 ≤ m-1 by omega) (by decide : 0 ≤ 1)
      have hz₁ : guess 2 3 (m-1) 0 (m+1) = 0 := by rw [guess,ite_eq_right (by omega)]
      have g₃ : 0 ∈ divValues 2 3 (m+3) :=
        gate_bit (z := true) (i := 2) hr (by decide) (by decide) rfl
      have hz₃ : guess 2 3 (m-1) 0 (m+3) ≠ 0 := fun e =>
        ((zero_iff hz.1 (by omega)).mp e).2.2 g₃
      have hz₄ : guess 2 3 (m-1) 0 (m+4) ≠ 0 := by
        rw [ne_eq,zero_iff hz.1 (by omega),show m+4-3 = m+1 by omega,hz₁]
        simp
      have hz₆ : guess 2 3 (m-1) 0 (m+6) = 0 := by
        rw [zero_iff hz.1 (by omega),show m+6-3 = m+3 by omega,show m+6-2 = m+4 by omega]
        exact ⟨hz₃,hz₄,by rw [no_div (by omega)]; simp⟩
      have hft : Legal 2 3 (m-1) f := by
        have t := legal_later (by decide) (by decide) hf (m-1-a)
        rwa [Nat.add_sub_of_le (show a ≤ m-1 by omega)] at t
      have hz₉ := later _ _ hz hft (m+9) (by omega)
      rw [(d.transfer hm hr (by omega) hf.1).2.2.2.1,zero_iff hz.1 (by omega),
        show m+9-3 = m+6 by omega,hz₆] at hz₉
      simp at hz₉
    exact False.elim (LocalBound.seed (by decide : 0 < 2) (by decide : 2 < 3)
      (show 3 ≤ b by omega) (show m+9-b < 3 by omega)
      (fun _ _ hp hq _ hi => by rw [hl _ _ hp hq _ hi]))
  rintro ⟨lo,hi⟩ c
  constructor
  · intro hc
    by_cases ht : m+9 ≤ b+c
    · exact ht
    have ht : Legal 2 3 b f := by
      have t := legal_later (by decide) (by decide) hf (b-a)
      rwa [Nat.add_sub_of_le (show a ≤ b by omega)] at t
    have early := earlierTail d hm hr (by omega) ht hf₃ hc (by omega)
    exact False.elim (edge.bad (early.pull (by decide) (by decide) lo (by omega)))
  intro h p q hp hq i hi'
  obtain ⟨_,_,_,p₉,p₁₀,p₁₁⟩ := d.transfer hm hr (by omega) hp.1
  obtain ⟨_,_,_,q₉,q₁₀,q₁₁⟩ := d.transfer hm hr (by omega) hq.1
  apply complete (n := m+9-b) (by decide) (by decide) hp.1 hq.1 _ i (by omega)
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rw [Nat.add_sub_of_le (show b ≤ m+9 by omega)]
  rcases this with rfl|rfl|rfl
  · exact p₉.trans q₉.symm
  · exact p₁₀.trans q₁₀.symm
  · exact p₁₁.trans q₁₁.symm

/-- The second numerical deadline is attained at exactly seventeen starts. -/
theorem ray_second_range23 (b : Nat) :
    AtHeap 2 3 b (rayStart+3149514) ↔
      rayStart+3149487 ≤ b ∧ b ≤ rayStart+3149503 := by
  have hf := legal_later (by decide : 0 < 2) (by decide : 2 < 3)
    (Rank.guess_zero_legal ray23.game rayStart) 3149486
  have h₃ := firstThree ray23 rfl (by decide +kernel) ray_digits23
  have edge := ray_edge23 (b := rayStart+3149486) (by omega) ray23.right
    (by decide +kernel) ray_digits23 ray_side23
  have e := ray_tail23.second (by decide +kernel) ray23.right
    (a := rayStart+3149486) (by omega) (by omega)
    (by rw [show rayStart+3149505+3-(rayStart+3149486) = 22 by decide +kernel]; exact edge)
    hf h₃ b
  rw [show rayStart+3149505-2 = rayStart+3149503 by decide +kernel] at e
  exact e

/-- All starts giving one absolute outcome deadline decompose into
two intervals giving different full numerical deadlines. -/
theorem ray_two_deadlines23 (b : Nat) :
    OutcomeAtHeap 2 3 b (rayStart+3149506) ↔
      AtHeap 2 3 b (rayStart+3149508) ∨ AtHeap 2 3 b (rayStart+3149514) := by
  rw [ray_zero_range23,ray_full_range23,ray_second_range23]
  omega

/-- Exact local waiting times on the entire 3,149,504-start interval. -/
theorem ray_offsets23 (k : Nat) (hk : k ≤ 3149503) (c : Nat) :
    (LocalBound 2 3 (rayStart+k) c ↔ 3149506-k ≤ c) ∧
    (FullBound 2 3 (rayStart+k) c ↔
      3149506-k + (if k ≤ 3149486 then 2 else 8) ≤ c) := by
  have hz := (ray_zero_range23 (rayStart+k)).mpr ⟨by omega,by omega⟩
  refine ⟨(hz c).trans (by omega),?_⟩
  split
  next lo =>
    rw [ray_full_interval23 k lo c]
    omega
  next lo =>
    have ht := (ray_second_range23 (rayStart+k)).mpr ⟨by omega,by omega⟩
    rw [ht c]
    omega

end IMark.Long.Sparse
