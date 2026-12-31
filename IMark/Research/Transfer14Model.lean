import IMark.Research.Transfer14Clause

/-!
# Soundness of the local Boolean encoding

The finite diagram is expressed here as ordinary recurrences on Boolean
streams. Every diagram satisfying them induces an assignment satisfying
every encoded input clause of the proof book.
-/

namespace IMark.Long.Rank.Transfer.Local

open Check

structure Model where
  /-- The two low bits, indexed by divisor, value and position. -/
  val : Nat → Nat → Nat → Bool
  /-- Another one track. -/
  one : Nat → Bool
  /-- Three zero tracks. -/
  zero : Nat → Nat → Bool
  /-- The active phase of each remaining divisor. -/
  active : Nat → Nat → Bool

namespace Model

variable (x : Model)

def different (i : Nat) : Bool := x.one (i+4) != x.val 1 1 (i+4)

def blocked (d b i : Nat) : Bool :=
  (if d = 4 then x.val 8 b (i+4) else (i%2 == 0 && x.val (2*d) b (i/2+4))) ||
  (if d = 9 then x.val 27 b (i+4) else (i%3 == 0 && x.val (3*d) b (i/3+4)))

structure Laws : Prop where
  actual : ∀ d, internal d → ∀ b, b < 2 → ∀ i, i*d < 143 →
    x.val d b (i+4) = !((b == 1 && x.val d 0 (i+4)) ||
      x.val d b (i+3) || x.val d b i || x.blocked d b i)
  other : ∀ i, i < 143 → x.one (i+4) =
      !(x.val 1 0 (i+4) || x.one (i+3) || x.one i || x.blocked 1 1 i)
  different_in : ∀ i, 3 ≤ i → i < 143 →
      (x.different i || x.different (i-1) || x.different (i-2) ||
       x.different (i-3)) = true
  separated : ∀ i, i < 11 → ¬(x.val 12 0 (i+4) = true ∧ x.val 12 0 (i+5) = true)
  enabled : ∀ d e, ((d = 4 ∧ e = 2) ∨ (d = 9 ∧ e = 3)) →
      ∀ i, i*d < 143 → ∀ b, b < 2 →
      x.val (d*e) b (i+4) = true → x.active d (i%e) = true
  unique : ∀ d e, ((d = 4 ∧ e = 2) ∨ (d = 9 ∧ e = 3)) →
      ∀ i j, i < j → j < e → ¬(x.active d i = true ∧ x.active d j = true)
  initial : ∀ s, s < 3 → ∀ i, i < 4 → x.zero s i = (seed s).testBit (3-i)
  update : ∀ s, s < 3 → ∀ i, 4 ≤ i → i < 75 →
      x.zero s i = !(x.zero s (i-1) || x.zero s (i-4) || x.blocked 1 0 (32+i))
  merged : ∀ s, s < 3 → ∀ i, 71 ≤ i → i < 75 → x.zero s i = x.val 1 0 (36+i)

-- Inverse of the numerical allocation in Transfer14Clause.
private def cell (t i : Nat) : Bool :=
  match t with
  | 0 => x.val 1 0 i
  | 1 => x.val 1 1 i
  | 2 => x.one i
  | 3 => x.different i
  | 4 => x.val 2 0 i
  | 5 => x.val 2 1 i
  | 6 => x.zero 0 i
  | 7 => x.zero 1 i
  | 8 => x.zero 2 i
  | 9 => x.val 3 0 i
  | 10 => x.val 3 1 i
  | 11 => x.val 4 0 i
  | 12 => x.val 4 1 i
  | 13 => x.val 6 0 i
  | 14 => x.val 6 1 i
  | 15 => x.val 9 0 i
  | 16 => x.val 9 1 i
  | 17 => x.val 8 0 i
  | 18 => x.val 8 1 i
  | 19 => x.val 12 0 i
  | 20 => x.val 12 1 i
  | 21 => x.val 18 0 i
  | 22 => x.val 18 1 i
  | 23 => x.val 27 0 i
  | 24 => x.val 27 1 i
  | 25 => x.active 4 i
  | _ => x.active 9 i

def env (k : Nat) : Bool :=
  if k < 593 then x.cell ((k-1)/148) ((k-1)%148)
  else if k < 973 then x.cell (4+(k-593)/76) ((k-593)%76)
  else if k < 1805 then x.cell (9+(k-973)/52) ((k-973)%52)
  else x.cell (25+(k-1805)/3) ((k-1805)%3)

private def size (t : Nat) :=
  if t < 4 then 148 else if t < 9 then 76 else if t < 25 then 52 else 3

variable {t i d e b s : Nat}

private theorem cell_eq {p q : Nat} (hp : p = t) (hq : q = i) :
    x.cell p q = x.cell t i := by rw [hp, hq]

private theorem env_addr (hi : i < size t) : x.env (addr t i) = x.cell t i := by
  unfold addr env
  unfold size at hi
  split at hi
  · rename_i h
    simp only [ite_eq_left h]
    split
    · exact cell_eq x (by omega) (by omega)
    · omega
  · rename_i h
    simp only [ite_eq_right h]
    split at hi
    · rename_i h'
      simp only [ite_eq_left h']
      split
      · omega
      split
      · exact cell_eq x (by omega) (by omega)
      · omega
    · rename_i h'
      simp only [ite_eq_right h']
      split at hi
      · rename_i h''
        simp only [ite_eq_left h'']
        split
        · omega
        split
        · omega
        split
        · exact cell_eq x (by omega) (by omega)
        · omega
      · rename_i h''
        simp only [ite_eq_right h'']
        split
        · omega
        split
        · omega
        split
        · omega
        · exact cell_eq x (by omega) (by omega)

private def capacity (d : Nat) := if d = 1 then 148 else if d = 2 then 76 else 52

private theorem env_src (hd : internal d ∨ d = 8 ∨ d = 12 ∨ d = 18 ∨ d = 27)
    (hb : b < 2) (hi : i < capacity d) : x.env (src d b i) = x.val d b i := by
  unfold src
  have bb : b = 0 ∨ b = 1 := by omega
  unfold internal at hd
  rcases hd with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl <;>
    rcases bb with rfl|rfl <;> rw [env_addr x hi] <;> rfl

private theorem env_alt (hi : i < 148) : x.env (alt i) = x.one i := by
  unfold alt
  rw [env_addr x hi]
  rfl

private theorem env_diff (hi : i < 148) : x.env (diff i) = x.different i := by
  unfold diff
  rw [env_addr x hi]
  rfl

private theorem env_cand (hs : s < 3) (hi : i < 76) :
    x.env (cand s i) = x.zero s i := by
  unfold cand
  have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rw [env_addr x hi] <;> rfl

private theorem env_phase (hd : d = 4 ∨ d = 9) (hi : i < 3) :
    x.env (phase d i) = x.active d i := by
  unfold phase
  rcases hd with rfl|rfl <;> rw [env_addr x hi] <;> rfl

private theorem enough (hd : internal d) (hi : i*d < 143) :
    i + 4 < capacity d := by
  unfold internal at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [capacity] <;> omega

private theorem divs_eq (hd : internal d) (hb : b < 2) (hi : i*d < 143) :
    (divs d b i).any x.env = x.blocked d b i := by
  simp only [divs, List.any_append, blocked]
  congr 1
  · by_cases h : d = 4
    · subst d
      simp [x.env_src (d := 8) (by simp) hb (i := i+4) (by simp [capacity]; omega)]
    · simp only [ite_eq_right h]
      split
      · rename_i he
        simp only [List.any_cons, List.any_nil, Bool.or_false, he, beq_self_eq_true,
          Bool.true_and]
        refine env_src x ?_ hb ?_
        · unfold internal at hd
          rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · unfold internal at hd
          rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [capacity] <;> omega
      · rename_i he
        simp [he]
  · by_cases h : d = 9
    · subst d
      simp [x.env_src (d := 27) (by simp) hb (i := i+4) (by simp [capacity]; omega)]
    · simp only [ite_eq_right h]
      split
      · rename_i he
        simp only [List.any_cons, List.any_nil, Bool.or_false, he, beq_self_eq_true,
          Bool.true_and]
        refine env_src x ?_ hb ?_
        · unfold internal at hd
          rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · unfold internal at hd
          rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [capacity] <;> omega
      · rename_i he
        simp [he]

theorem disj_ok {f : Env} (xs : List Nat) : Holds f (disj xs) ↔ xs.any f = true := by
  induction xs with
  | nil => simp [disj]
  | cons a xs ih => simp [disj, ih]

theorem nor_ok {f : Env} {y : Nat} {xs : List Nat}
    (h : f y = !(xs.any f)) (j : Nat) : Holds f (norClause y xs j) := by
  unfold norClause
  split
  · rw [holds_union, holds_pos, disj_ok, h]
    cases xs.any f <;> decide
  split
  · exact holds_top
  · rename_i t e
    have hmem : t ∈ xs := List.mem_of_getElem? e
    by_cases ht : f t = true
    · have h' : xs.any f = true := List.any_eq_true.mpr ⟨t,hmem,ht⟩
      simp [h,h']
    · simp [Bool.eq_false_iff.mpr ht]

variable {x} (h : x.Laws)
include h

private theorem truth_ok (d b i j : Nat) (hb : b < 2) : Holds x.env (truth d b i j) := by
  unfold truth
  split
  · rename_i hh
    obtain ⟨hd,hi⟩ := hh
    have hv := enough hd hi
    have hr := h.actual d hd b hb i hi
    apply nor_ok
    have hv' {i : Nat} (h' : i < capacity d) := x.env_src (Or.inl hd) hb h'
    rw [hv' hv]
    by_cases e : b = 0
    · subst b
      simp only [↓reduceIte, List.any_cons, x.divs_eq hd hb hi,
        hv' (i := i+3) (by omega), hv' (i := i) (by omega)]
      simpa only [Bool.or_assoc, Bool.false_and, Bool.false_or, show (0 == 1) = false by rfl]
        using hr
    · have e1 : b = 1 := by omega
      simp only [ite_eq_right e, List.any_cons, x.divs_eq hd hb hi,
        hv' (i := i+3) (by omega), hv' (i := i) (by omega),
        x.env_src (Or.inl hd) (b := 0) (by omega) hv]
      simpa only [e1, beq_self_eq_true, Bool.true_and, Bool.or_assoc] using hr
  · exact holds_top

private theorem alternative_ok (i j : Nat) : Holds x.env (alternative i j) := by
  unfold alternative
  split
  · rename_i hi
    apply nor_ok
    have hd : internal 1 := Or.inl rfl
    rw [x.env_alt (by omega)]
    simp only [List.any_cons, x.divs_eq hd (b := 1) (by decide) (i := i) (by omega),
      x.env_alt (i := i+3) (by omega), x.env_alt (i := i) (by omega),
      x.env_src (Or.inl hd) (b := 0) (by omega) (i := i+4) (by change i+4 < 148; omega)]
    simpa only [Bool.or_assoc] using h.other i hi
  · exact holds_top

private theorem discrepancy_ok (i j : Nat) : Holds x.env (discrepancy i j) := by
  unfold discrepancy
  by_cases hi : i < 143
  · rw [ite_eq_left hi]
    have hx := x.env_alt (i := i+4) (by omega)
    have hy := x.env_src (Or.inl (show internal 1 from Or.inl rfl)) (b := 1) (by omega)
      (i := i+4) (by change i+4 < 148; omega)
    have hd := x.env_diff (i := i) (by omega)
    split
    · simp only [holds_union, holds_neg, holds_pos, hx, hy, hd, different]
      cases x.one (i+4) <;> cases x.val 1 1 (i+4) <;> decide
    split
    · simp only [holds_union, holds_neg, hx, hy, hd, different]
      cases x.one (i+4) <;> cases x.val 1 1 (i+4) <;> decide
    split
    · rename_i lo
      simp only [holds_union, holds_pos, hd, x.env_diff (i := i-1) (by omega),
        x.env_diff (i := i-2) (by omega), x.env_diff (i := i-3) (by omega)]
      simpa only [Bool.or_eq_true] using h.different_in i lo hi
    · exact holds_top
  · rw [ite_eq_right hi]
    exact holds_top

private theorem apart_ok (i : Nat) : Holds x.env (apart i) := by
  unfold apart
  split
  · rename_i hi
    have he {i : Nat} (h' : i < capacity 12) := x.env_src (d := 12) (by simp) (b := 0) (by omega) h'
    rw [holds_union, holds_neg, holds_neg, he (by change i+4 < 52; omega),
      he (by change i+5 < 52; omega)]
    have := h.separated i hi
    grind
  · exact holds_top

private theorem timing_ok (d e i j : Nat) (hd : (d = 4 ∧ e = 2) ∨ (d = 9 ∧ e = 3)) :
    Holds x.env (timing d e i j) := by
  have he : d = 4 ∨ d = 9 := by omega
  unfold timing
  split
  · rename_i hj
    split
    · rename_i hi
      have hsrc : internal (d*e) ∨ d*e = 8 ∨ d*e = 12 ∨ d*e = 18 ∨ d*e = 27 := by
        rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
      have hcap : i+4 < capacity (d*e) := by
        rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [capacity] <;> omega
      have hmod : i % e < 3 := by rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      rw [holds_union, holds_neg, holds_pos, x.env_src hsrc hj hcap, x.env_phase he hmod]
      have := h.enabled d e hd i hi j hj
      grind
    · exact holds_top
  · split
    · rename_i he'
      rw [holds_union, holds_neg, holds_neg, x.env_phase he (by omega),
          x.env_phase he (by omega)]
      have := h.unique d e hd i (j-2) he'.1 he'.2
      grind
    · exact holds_top

private theorem trial_ok (s i j : Nat) (hs : s < 3) : Holds x.env (trial s i j) := by
  unfold trial
  split
  · rename_i hi
    split
    · rename_i hbit
      rw [holds_pos, x.env_cand hs (by omega), h.initial s hs i hi, hbit]
    · rename_i hbit
      rw [holds_neg, x.env_cand hs (by omega), h.initial s hs i hi]
      exact Bool.eq_false_iff.mpr hbit
  rename_i lo
  split
  · rename_i hi
    have hd : internal 1 := Or.inl rfl
    have hz := x.env_cand hs (i := i) (by omega)
    split
    · apply nor_ok
      rw [hz, h.update s hs i (by omega) hi]
      simp only [List.any_cons, x.env_cand hs (i := i-1) (by omega),
        x.env_cand hs (i := i-4) (by omega), Bool.or_assoc,
        x.divs_eq hd (b := 0) (by omega) (i := 32+i) (by omega)]
    split
    · rename_i hmin
      have ha := x.env_src (Or.inl hd) (b := 0) (by omega)
        (i := 36+i) (by change 36+i < 148; omega)
      split <;> simp [hz, ha, h.merged s hs i hmin hi] <;> grind
    · exact holds_top
  · exact holds_top

theorem satisfies (u : Nat) : Holds x.env (input u) := by
  simp only [input]
  split
  · exact truth_ok h _ _ _ _ (by omega)
  split
  · exact alternative_ok h _ _
  split
  · exact discrepancy_ok h _ _
  split
  · exact apart_ok h _
  split
  · exact timing_ok h _ _ _ _ (Or.inl ⟨rfl, rfl⟩)
  split
  · exact timing_ok h _ _ _ _ (Or.inr ⟨rfl, rfl⟩)
  split
  · exact trial_ok h _ _ _ (by omega)
  · exact holds_top

end Model
end IMark.Long.Rank.Transfer.Local
