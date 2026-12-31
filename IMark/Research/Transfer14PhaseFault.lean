import IMark.Research.Transfer14PhaseCells

/-!
# Interpreting the counterexample clauses

The chosen mode and the two distances are single actual integers.
This file checks each of the clauses that refers to them, including
the two different row offsets before a nonmultiple and a multiple.
-/

namespace IMark.Long.Rank.Phase14

namespace Fault

variable {n s g h : Nat}

theorem bounds (b : Fault n s g h) : s < 9 ∧ 1 ≤ g ∧ g ≤ 20 ∧ 1 ≤ h ∧ h ≤ 20 := by
  cases b with
  | gap => decide
  | jump hg _ _ => exact ⟨by decide, hg.pos, hg.le, by decide⟩
  | link hs hg hh _ _ => exact ⟨by omega, hg.pos, hg.le, hh.pos, hh.le⟩
  | isolated => decide
  | side hs _ _ => omega

theorem gap_info (b : Fault n s g h) (hs : s = 0) :
    ∀ i, 1 ≤ i → i ≤ 20 → ¬ Pair (n-i) := by
  cases b with
  | gap h => exact h
  | _ => omega

theorem age (b : Fault n s g h) (hs : 1 ≤ s ∧ s ≤ 5) : Recent n g := by
  cases b with
  | jump h _ _ => exact h
  | link _ h _ _ _ => exact h
  | _ => omega

theorem second (b : Fault n s g h) (hs : 2 ≤ s ∧ s ≤ 5) :
    Recent ((n-1)/base s+1) h ∧
    (if topStep s then Pair n else base s ∣ n ∧ Pair (n/base s)) ∧
    ¬ small (old s (n%base s) g h + change s g h) := by
  cases b with
  | link _ _ hh he hb => exact ⟨hh,he,hb⟩
  | _ => omega

theorem now (b : Fault n s g h) (hs : 1 ≤ s ∧ s ≤ 5) :
    if topStep s then Pair n else base s ∣ n ∧ Pair (n/base s) := by
  by_cases h : s = 1
  · cases b with
    | jump _ he _ => exact he
    | _ => omega
  exact (b.second (by omega)).2.1

theorem leap (b : Fault n s g h) (hs : s = 1) : ¬ jumpOK g := by
  cases b with
  | jump _ _ he => exact he
  | _ => omega

theorem alone (b : Fault n s g h) (hs : s = 6) :
    zeroAt (value 1 4) n = true ∧
      ∀ i, i ≤ 70 → i%5 = 0 → ¬ Pair (n-35+i) ∧ ¬ Pair (n-35+i+2) := by
  cases b with
  | isolated hz hh => exact ⟨hz,hh⟩
  | _ => omega

theorem halfplane (b : Fault n s g h) (hs : s = 7 ∨ s = 8) :
    6 ∣ n ∧ ∀ r, rootRow r → ∀ i, i ≤ 84 → Pair (n/den r+i-42) → zone s i := by
  cases b with
  | side _ hd he => exact ⟨hd,he⟩
  | _ => omega

end Fault

namespace Local.Witness

open Transfer.Check
variable (x : Witness) {r i j t k s e : Nat}

private theorem choose {f : Nat → Nat} (hi : i < k) (he : x.env (f i) = true) :
    Holds x.env (disj f k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [disj, holds_union, holds_pos]
    by_cases eq : k = i
    · exact Or.inl (eq ▸ he)
    exact Or.inr (ih (by omega))

private theorem root : x.center 24 = x.n := by simp [center, show den 24 = 1 by decide]

private theorem par (s : Nat) : x.center (parent s) = x.n / base s := by
  unfold center parent base Lift.base
  split <;> rfl

private theorem high : 100 ≤ x.n := by have := x.large; omega

private theorem true_pair (hr : r < 25) (ht : t < 128) (ht' : 1 < t)
    (hp : Pair (x.heap r t)) :
    x.env (p r t) = true ∧ x.env (p r (t-2)) = true := by
  have hh := x.height hr
  rw [x.val_p (by omega) ht, x.val_p (by omega) (by omega), trueBit, trueBit,
    show x.heap r (t-2) = x.heap r t - 2 by unfold heap; omega]
  exact hp

private theorem false_pair (hr : r < 25) (ht : t < 128) (ht' : 1 < t)
    (hp : ¬ Pair (x.heap r t)) :
    x.env (p r t) = false ∨ x.env (p r (t-2)) = false := by
  have hh := x.height hr
  rw [x.val_p (by omega) ht, x.val_p (by omega) (by omega), trueBit, trueBit,
    show x.heap r (t-2) = x.heap r t - 2 by unfold heap; omega]
  unfold Pair at hp
  grind

private theorem last_ok (hr : r < 25) (ht : 58 ≤ t ∧ t ≤ 59)
    (h : Recent (x.heap r t) i) (j : Nat) :
    Holds x.env (lastPair r t i j) := by
  have hh := x.height hr
  have hi := h.le
  unfold lastPair
  split
  · have pair := x.true_pair (t := t-i) hr (by omega) (by omega)
      (by rw [show x.heap r (t-i) = x.heap r t - i by unfold heap; omega]; exact h.hit)
    rw [holds_pos]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact pair.1
    · exact pair.2
  split
  · have none := x.false_pair (t := t-(j-2)) hr (by omega) (by omega) (by
      rw [show x.heap r (t-(j-2)) = x.heap r t - (j-2) by unfold heap; omega]
      exact h.clear _ (by omega) (by omega))
    rw [holds_union, holds_neg, holds_neg, show t-2-(j-2) = t-(j-2)-2 by omega]
    exact none
  · exact holds_top

private theorem start_pair (hs : 1 ≤ s ∧ s ≤ 5) (hm : x.s = s) (hj : 4 ≤ j ∧ j ≤ 5) :
    x.env (p (if topStep s then 24 else parent s) (58-2*(j-4))) = true := by
  have h := x.bad.now (by omega)
  rw [hm] at h
  split at h
  · rename_i h'
    have pair := x.true_pair (r := 24) (t := 58) (by decide) (by decide) (by decide)
      (by simpa only [heap, x.root, Nat.add_sub_cancel] using h)
    rw [ite_eq_left h']
    rcases (show j = 4 ∨ j = 5 by omega) with rfl | rfl
    · exact pair.1
    · exact pair.2
  · rename_i h'
    have pair := x.true_pair (r := parent s) (t := 58)
      (by unfold parent; split <;> decide) (by decide) (by decide)
      (by simpa only [heap, x.par, Nat.add_sub_cancel] using h.2)
    rw [ite_eq_right h']
    rcases (show j = 4 ∨ j = 5 by omega) with rfl | rfl
    · exact pair.1
    · exact pair.2

private theorem choose_ok (i j : Nat) : Holds x.env (pick i j) := by
  have bound := x.bad.bounds
  have hn := x.high
  unfold pick
  split
  · exact x.choose (i := x.s) (by omega) (by rw [x.val_mode (by omega)]; simp)
  split
  · exact x.choose (i := x.g-1) (by omega)
      (by rw [Nat.sub_add_cancel (by omega), x.val_g (by omega)]; simp)
  split
  · exact x.choose (i := x.h-1) (by omega)
      (by rw [Nat.sub_add_cancel (by omega), x.val_h (by omega)]; simp)
  split
  · rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg, x.val_mode (by decide)]
    by_cases hm : x.s = 0
    · have hh := x.false_pair (r := 24) (t := 58-i) (by decide) (by omega) (by omega) (by
        rw [heap, x.root, show x.n+(58-i)-58 = x.n-i by omega]
        exact x.bad.gap_info hm _ (by omega) (by omega))
      rw [show 56-i = 58-i-2 by omega]
      exact or_assoc.mpr (Or.inr hh)
    · exact Or.inl (Or.inl (by simp [hm]))
  split
  · rw [holds_union, holds_neg, holds_pos, x.val_mode (by omega)]
    by_cases hm : x.s = i
    · exact Or.inr (x.start_pair (by omega) hm (by omega))
    · exact Or.inl (by simp [hm])
  split
  · rw [holds_union, holds_neg, holds_pos, x.val_mode (by omega),
      x.val_clk (by decide) (by unfold base Lift.base; split <;> simp) (by unfold base Lift.base; split <;> decide),
      x.root]
    by_cases hm : x.s = i
    · have hi := x.bad.now (by omega)
      rw [hm] at hi
      have hs : topStep i = false := by
        rcases (show i = 3 ∨ i = 5 by omega) with rfl | rfl <;> rfl
      rw [ite_eq_right (by simp [hs])] at hi
      exact Or.inr (decide_eq_true (Nat.mod_eq_zero_of_dvd hi.1))
    · exact Or.inl (by simp [hm])
  split
  · rename_i a
    rw [holds_union, holds_neg, holds_neg, x.val_mode (by decide), x.val_g (by omega)]
    have h := a.2.2.2
    by_cases hm : x.s = 1
    · have hn := x.bad.leap hm
      exact Or.inr (by simp; intro he; exact hn (he.symm ▸ h))
    · exact Or.inl (by simp [hm])
  split
  · rw [holds_union, holds_neg, holds_pos, x.val_mode (by decide),
      x.val_p (by decide) (by decide), trueBit, heap, x.root, Nat.add_sub_cancel]
    by_cases hm : x.s = 6
    · exact Or.inr (x.bad.alone hm).1
    · exact Or.inl (by simp [hm])
  split
  · rename_i h
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg, x.val_mode (by decide)]
    by_cases hm : x.s = 6
    · have ht := (x.bad.alone hm).2 i h.2.1 h.2.2
      rcases h.1 with rfl | rfl
      · have hh := x.false_pair (r := 24) (t := 23+i) (by decide) (by omega) (by omega) (by
          rw [heap, x.root, show x.n+(23+i)-58 = x.n-35+i by omega]
          exact ht.1)
        rw [show 21+i+4*(9-9) = 23+i-2 by omega]
        exact or_assoc.mpr (Or.inr hh)
      · have hh := x.false_pair (r := 24) (t := 25+i) (by decide) (by omega) (by omega) (by
          rw [heap, x.root, show x.n+(25+i)-58 = x.n-35+i+2 by omega]
          exact ht.2)
        rw [show 21+i+4*(10-9) = 25+i by omega, show 23+i = 25+i-2 by omega]
        exact or_assoc.mpr (Or.inr hh.symm)
    · exact Or.inl (Or.inl (by simp [hm]))
  split
  · rw [holds_union, holds_neg, holds_pos, x.val_mode (by omega),
      x.val_clk (by decide) (by omega) (by omega), x.root]
    by_cases hm : x.s = i
    · have hd := (x.bad.halfplane (by omega)).1
      right
      apply decide_eq_true
      rcases (show j = 11 ∨ j = 12 by omega) with rfl | rfl <;> omega
    · exact Or.inl (by simp [hm])
  · exact holds_top

private theorem recent_ok (hs : 1 ≤ s ∧ s ≤ 5) (i j : Nat) :
    Holds x.env (recent s i j) := by
  unfold recent
  split
  · rw [holds_union, holds_union, holds_neg, holds_neg,
      x.val_mode (by omega), x.val_g (by omega)]
    by_cases hm : x.s = s
    · by_cases ha : x.g = i
      · right
        apply x.last_ok (by decide) (by decide)
        rw [heap, x.root, Nat.add_sub_cancel, ← ha]
        exact x.bad.age (by omega)
      · exact Or.inl (Or.inr (by simp [ha]))
    · exact Or.inl (Or.inl (by simp [hm]))
  · exact holds_top

private theorem earlier_ok (hs : 2 ≤ s ∧ s ≤ 5) (e i j : Nat) :
    Holds x.env (earlier s e i j) := by
  unfold earlier
  split
  · rename_i hyp
    have hd : base s = 2 ∨ base s = 3 := by unfold base Lift.base; split <;> simp
    rw [holds_union, holds_union, holds_union, holds_neg, holds_neg, holds_neg,
      x.val_mode (by omega), x.val_clk (by decide) hd hyp.1, x.root, x.val_h (by omega)]
    by_cases hm : x.s = s
    · by_cases he : x.n % base s = e
      · by_cases hh : x.h = i
        · right
          apply x.last_ok (by unfold parent; split <;> decide) (by unfold off Lift.off; split <;> decide)
          have hn := x.high
          have ho : x.n/base s + (58+off e) - 58 = (x.n-1)/base s + 1 := by
            unfold off Lift.off
            rcases hd with hd | hd <;> rw [hd] at he ⊢ <;> split <;> omega
          rw [heap, x.par, ho, ← hh, ← hm]
          exact (x.bad.second (by omega)).1
        · exact Or.inl (Or.inr (by simp [hh]))
      · exact Or.inl (Or.inl (Or.inr (by simp [he])))
    · exact Or.inl (Or.inl (Or.inl (by simp [hm])))
  · exact holds_top

private theorem motion_ok (hs : 2 ≤ s ∧ s ≤ 5) (e i j : Nat) :
    Holds x.env (motion s e i j) := by
  unfold motion
  split
  · rename_i h
    have hd : base s = 2 ∨ base s = 3 := by unfold base Lift.base; split <;> simp
    rw [holds_union, holds_union, holds_union, holds_neg, holds_neg, holds_neg, holds_neg,
      x.val_mode (by omega), x.val_clk (by decide) hd h.1, x.root, x.val_g (by omega), x.val_h (by omega)]
    by_cases hm : x.s = s
    · have hb := (x.bad.second (by omega)).2.2
      have ha := h.2.2.2.2.2
      simp only [hm] at hb
      grind
    · exact Or.inl (Or.inl (Or.inl (by simp [hm])))
  · exact holds_top

private theorem side_ok (hs : s = 7 ∨ s = 8) (i r : Nat) :
    Holds x.env (side s i r) := by
  unfold side
  split
  · rename_i h
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg, x.val_mode (by omega)]
    by_cases hm : x.s = s
    · have hr : r < 25 := by have := h.2.1; unfold rootRow at this; omega
      have bad := (x.bad.halfplane (by omega)).2 r h.2.1 i h.1
      rw [hm] at bad
      have hh := x.false_pair (r := r) (t := i+16) hr (by omega) (by omega) (by
        rw [heap, center, show x.n/den r + (i+16) - 58 = x.n/den r + i - 42 by omega]
        exact fun pair => h.2.2 (bad pair))
      rw [show i+14 = i+16-2 by omega]
      exact or_assoc.mpr (Or.inr hh)
    · exact Or.inl (Or.inl (by simp [hm]))
  · exact holds_top

theorem part_ok (k i j : Nat) : Holds x.env (part k i j) := by
  unfold part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · exact x.choose_ok _ _
  split
  · exact x.recent_ok (by omega) _ _
  split
  · exact x.earlier_ok (by omega) _ _ _
  split
  · exact x.motion_ok (by omega) _ _ _
  split
  · exact x.side_ok (by omega) _ _
  · exact holds_top

theorem models (i : Nat) : Holds x.env (input i) := x.part_ok _ _ _

end Local.Witness
end IMark.Long.Rank.Phase14
