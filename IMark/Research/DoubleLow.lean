import IMark.Research.DoubleRows

/-! # Realizing both low layers in the finite disagreement machines -/
namespace IMark.Long.Double

variable {k s t d a : Nat} {p q B : Nat → Bool}

def main (k s : Nat) (p : Nat → Bool) (t : Nat) := age k p (s+k*t)
def gap (k s : Nat) (p q : Nat → Bool) (t : Nat) := hole (main k s p t) (main k s q t)

private theorem progress (ha : a+2*k ≤ s) (hp : Rank.Tracks k (2*k) a B p)
    (hq : Rank.Tracks k (2*k) a B q) (hn : main k s p (t+1) ≠ main k s q (t+1)) :
    main k s p t ≠ main k s q t ∧ keep (gap k s p q t) (B (s+k*t)) = true ∧
    gap k s p q (t+1) = nextHole (gap k s p q t) (B (s+k*t)) := by
  unfold gap main at *
  rw [Nat.mul_succ, ← Nat.add_assoc, age_add, age_add,
    track_hit hp (by omega), track_hit hq (by omega)] at hn ⊢
  exact hole_step _ _ (age_lt _ _ _) (age_lt _ _ _) _ hn

private theorem gap_lt (hn : main k s p t ≠ main k s q t) : gap k s p q t < 3 := by
  have hp : main k s p t < 3 := age_lt _ _ _
  have hq : main k s q t < 3 := age_lt _ _ _
  unfold gap hole
  omega

private theorem Aligned.pulse_zero (h : Aligned k s) (hd : d ∣ 6) (t : Nat) :
    pulse k s 0 d t = slot d t (hit (reg k s 0 d t)
      (pulse k s 0 (2*d) t || pulse k s 0 (3*d) t)) := by
  by_cases he : d ∣ t
  · rw [← h.gate_at hd he]
    unfold pulse reg
    rw [truth_hit h.positive (h.lower hd t), block_zero]
  simp [slot, pulse, he]

private theorem Aligned.six (h : Aligned k s) (t : Nat) :
    let b := gate k 0 (pos k s 6 t)
    slot 6 t (hit (reg k s 0 6 t) (slot 12 t b || slot 18 t b)) = pulse k s 0 6 t := by
  dsimp only
  by_cases he : 6 ∣ t
  · rw [h.gate_at (by decide : 6 ∣ 6) he, h.pulse_zero (by decide : 6 ∣ 6) t]
    unfold pulse slot
    by_cases h₁ : 12 ∣ t <;> by_cases h₂ : 18 ∣ t <;>
      simp [h₁, h₂, Nat.reduceMul]
  simp [slot, pulse, he]

private theorem Aligned.top_gate (h : Aligned k s) (t j : Nat) :
    gate k j (s+k*t) = (pulse k s j 2 t || pulse k s j 3 t) := by
  simpa only [pos_one, Nat.mul_one] using h.gate_at (by decide : 1 ∣ 6) (Nat.one_dvd t) j

private def state0 (k s : Nat) (p q : Nat → Bool) (t : Nat) : State0 :=
  (gap k s p q t, reg k s 0 2 t, reg k s 0 3 t, reg k s 0 6 t)

private theorem bool_mem (x : Bool) : x ∈ [false,true] := by cases x <;> decide

private theorem Aligned.in_zero (h : Aligned k s) (ha : a+2*k ≤ s)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) 0) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) 0) q) (t : Nat)
    (hn : main k s p t ≠ main k s q t) :
    state0 k s p q t ∈ reachable choices0 all0 t := by
  induction t with
  | zero =>
    simp only [reachable, all0, state0, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, gap_lt hn, _, age_lt _ _ _, _, age_lt _ _ _, _, age_lt _ _ _, rfl⟩
  | succ t ih =>
    obtain ⟨hne, hs, ht⟩ := progress ha hp hq hn
    rw [block_zero, h.top_gate] at hs ht
    rw [reachable, List.mem_eraseDups]
    refine List.mem_flatMap.mpr ⟨_, ih hne, ?_⟩
    unfold choices0 state0
    refine List.mem_flatMap.mpr ⟨_, bool_mem (truth k 0 (pos k s 4 t)), ?_⟩
    refine List.mem_flatMap.mpr ⟨_, bool_mem (gate k 0 (pos k s 6 t)), ?_⟩
    refine List.mem_flatMap.mpr ⟨_, bool_mem (truth k 0 (pos k s 9 t)), ?_⟩
    have h₂ := h.pulse_zero (by decide : 2 ∣ 6) t
    have h₃ := h.pulse_zero (by decide : 3 ∣ 6) t
    simp only [Nat.reduceMul] at h₂ h₃
    have e₄ : slot 4 t (truth k 0 (pos k s 4 t)) = pulse k s 0 4 t := rfl
    have e₉ : slot 9 t (truth k 0 (pos k s 9 t)) = pulse k s 0 9 t := rfl
    simp only [e₄, e₉, h.six t, ← h₂, ← h₃, hs, ht, ↓reduceIte,
      reg_step k s 0 t (by decide : 2 = 1 ∨ 2 = 2 ∨ 2 = 3 ∨ 2 = 6),
      reg_step k s 0 t (by decide : 3 = 1 ∨ 3 = 2 ∨ 3 = 3 ∨ 3 = 6),
      reg_step k s 0 t (by decide : 6 = 1 ∨ 6 = 2 ∨ 6 = 3 ∨ 6 = 6)]
    exact List.mem_singleton.mpr rfl

theorem Aligned.zero (h : Aligned k s) (ha : a+2*k ≤ s)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) 0) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) 0) q) :
    main k s p 40 = main k s q 40 := by
  apply Classical.byContradiction
  intro hn
  have he := h.in_zero ha hp hq 40 hn
  rw [empty0] at he
  contradiction

private def received (k s d t : Nat) :=
  signal d t (reg k s 0 d t) (reg k s 1 d t)
    (gate k 0 (pos k s d t)) (gate k 1 (pos k s d t))

private theorem Aligned.received_eq (h : Aligned k s) (hd : d ∣ 6) (t : Nat) :
    ((received k s d t == 0) = pulse k s 0 d t) ∧
    ((received k s d t == 1) = pulse k s 1 d t) := by
  by_cases he : d ∣ t
  · have hfree (j : Nat) :
        (decide (2*d ∣ t ∨ 3*d ∣ t) && gate k j (pos k s d t)) =
          gate k j (pos k s d t) := by
      by_cases hf : 2*d ∣ t ∨ 3*d ∣ t
      · simp [hf]
      have hh : ¬ 2*d ∣ t := fun hx => hf (Or.inl hx)
      have ht : ¬ 3*d ∣ t := fun hx => hf (Or.inr hx)
      rw [h.gate_at hd he]
      simp [pulse, slot, hh, ht]
    simp only [received, signal, he, ↓reduceIte, hfree, pulse, slot,
      decide_true, Bool.true_and, symbol, reg]
    have h₀ := truth_hit h.positive (h.lower hd t) 0
    have h₁ := truth_hit h.positive (h.lower hd t) 1
    rw [block_zero] at h₀
    rw [block_one] at h₁
    rw [← h₀]
    by_cases hz : truth k 0 (pos k s d t) = true
    · simp [hz, hit] at h₁
      simp [hz, h₁]
    · simp only [Bool.not_eq_true] at hz
      rw [hz, Bool.false_or] at h₁
      rw [hz, ← h₁]
      cases truth k 1 (pos k s d t) <;> decide
  simp [received, signal, pulse, slot, he]

private theorem Aligned.top_zero (h : Aligned k s) (t : Nat) :
    hit (reg k s 0 1 t) (pulse k s 0 2 t || pulse k s 0 3 t) = truth k 0 (s+k*t) := by
  have hb := h.big
  rw [← h.top_gate, ← block_zero, reg, pos_one]
  exact (truth_hit h.positive (by omega) _).symm

private def state1 (k s : Nat) (p q : Nat → Bool) (t : Nat) : State1 :=
  (gap k s p q t, reg k s 0 1 t, reg k s 0 2 t, reg k s 1 2 t,
    reg k s 0 3 t, reg k s 1 3 t)

private theorem Aligned.in_one (h : Aligned k s) (ha : a+2*k ≤ s)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) 1) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) 1) q) (t : Nat)
    (hn : main k s p t ≠ main k s q t) :
    state1 k s p q t ∈ reachable choices1 all1 t := by
  induction t with
  | zero =>
    simp only [reachable, all1, state1, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨_, gap_lt hn, _, age_lt _ _ _, _, age_lt _ _ _, _, age_lt _ _ _,
      _, age_lt _ _ _, _, age_lt _ _ _, rfl⟩
  | succ t ih =>
    obtain ⟨hne, hs, ht⟩ := progress ha hp hq hn
    rw [block_one, h.top_gate, ← Bool.or_assoc] at hs ht
    rw [reachable, List.mem_eraseDups]
    refine List.mem_flatMap.mpr ⟨_, ih hne, ?_⟩
    unfold choices1 state1
    refine List.mem_flatMap.mpr ⟨received k s 2 t, signal_mem _ _ _ _ _ _, ?_⟩
    refine List.mem_flatMap.mpr ⟨received k s 3 t, signal_mem _ _ _ _ _ _, ?_⟩
    have h₂ := h.received_eq (by decide : 2 ∣ 6) t
    have h₃ := h.received_eq (by decide : 3 ∣ 6) t
    have h₀ : reg k s 0 1 (t+1) = ageStep (reg k s 0 1 t) (truth k 0 (s+k*t)) := by
      rw [reg_step k s 0 t (d := 1) (Or.inl rfl)]
      simp [refresh, pulse, slot, pos_one]
    simp only [h₂.1, h₂.2, h₃.1, h₃.2, h.top_zero, hs, ht, ↓reduceIte, h₀,
      reg_step k s 0 t (by decide : 2 = 1 ∨ 2 = 2 ∨ 2 = 3 ∨ 2 = 6),
      reg_step k s 1 t (by decide : 2 = 1 ∨ 2 = 2 ∨ 2 = 3 ∨ 2 = 6),
      reg_step k s 0 t (by decide : 3 = 1 ∨ 3 = 2 ∨ 3 = 3 ∨ 3 = 6),
      reg_step k s 1 t (by decide : 3 = 1 ∨ 3 = 2 ∨ 3 = 3 ∨ 3 = 6)]
    exact List.mem_singleton.mpr rfl

theorem Aligned.one (h : Aligned k s) (ha : a+2*k ≤ s)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) 1) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) 1) q) :
    main k s p 77 = main k s q 77 := by
  apply Classical.byContradiction
  intro hn
  have he := h.in_one ha hp hq 77 hn
  rw [empty1] at he
  contradiction

end IMark.Long.Double
