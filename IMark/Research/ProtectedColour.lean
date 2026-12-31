import IMark.Research.TwoColour

/-!
# Permanent separation in bipartite subtraction games

Some subtraction predecessor protects one colour by avoiding every
division. For the other colour it suffices to avoid all division
targets of the first colour. The two possibilities for true play
then give discrepancies arbitrarily far out. There is a common fixed
choice of seeds at all sufficiently late starts.
-/

namespace IMark.Driven.Rules

variable {R : Rules} {χ : Nat → Bool} {a n b : Nat}

def Shield (R : Rules) (χ : Nat → Bool) (side : Bool) (a : Nat) : Prop :=
  ∀ n, a+R.w ≤ n → χ n ≠ side →
    ∃ s ∈ R.S, 0 ∉ R.inputs (n-s)

theorem Shield.pattern {side : Bool} (sh : R.Shield χ side a)
    (sw : R.Switch χ) (hn : a ≤ n) :
    (χ n ≠ side → R.extreme χ a side n ≠ 0) ∧
    (χ n = side → 0 ∉ R.inputs n → R.extreme χ a side n = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < a+R.w
    · rw [extreme,R.raw_seed _ small]
      split <;> simp_all
    have rule : R.Follows a (R.extreme χ a side) := R.raw_follows _ _
    constructor
    · intro other eq
      obtain ⟨s,hs,free⟩ := sh n (by omega) other
      obtain ⟨_,_⟩ := R.steps_le _ hs
      have col : χ (n-s) = side := by
        rw [sw n (by omega) s hs]
        cases eq : χ n <;> cases side <;> simp_all
      have hit := (ih (n-s) (by omega) (by omega)).2 col free
      rw [rule n (by omega), mex_eq_zero_iff] at eq
      exact eq (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,hit⟩))
    · intro col free
      rw [rule n (by omega),mex_eq_zero_iff]
      intro bad
      rcases List.mem_append.mp bad with h|h
      · obtain ⟨s,hs,hit⟩ := List.mem_map.mp h
        obtain ⟨_,_⟩ := R.steps_le _ hs
        apply (ih (n-s) (by omega) (by omega)).1 _ hit
        rw [sw n (by omega) s hs,col]
        cases side <;> decide
      exact free h

/-- The two legal seeds disagree in zero status somewhere in every
subsequent window of length w. -/
def Separated (R : Rules) (χ : Nat → Bool) : Prop :=
  ∃ B, R.w ≤ B ∧ ∀ a, B ≤ a → ∀ t, a ≤ t → ∃ m, t ≤ m ∧ m < t+R.w ∧
    ¬ (R.extreme χ a false m = 0 ↔ R.extreme χ a true m = 0)

theorem Separated.no_bound (h : R.Separated χ) (c : Nat) : ¬ R.PaperBound c := by
  intro bd
  obtain ⟨B,large,split⟩ := h
  obtain ⟨m,lo,hi,ne⟩ := split B (by omega) (B+c) (by omega)
  exact ne (by rw [bd.2 B _ _ (extreme_legal χ large false)
    (extreme_legal χ large true) m lo hi])

private theorem separated_of_late (R : Rules) (χ : Nat → Bool) (hb : R.w ≤ b)
    (h : ∀ a, b ≤ a → ∀ t, a ≤ t → ∃ m, t ≤ m ∧
      R.extreme χ a false m = 0 ∧ R.extreme χ a true m ≠ 0) : R.Separated χ := by
  refine ⟨b,hb,?_⟩
  intro a ha t ht
  apply Classical.byContradiction
  intro no
  obtain ⟨m,hm,hit,miss⟩ := h a ha t ht
  apply miss
  apply (zero_tail (extreme_legal χ (by omega : R.w ≤ a) false).1
    (extreme_legal χ (by omega : R.w ≤ a) true).1 ht _ hm).mp hit
  intro i lo hi
  exact Classical.byContradiction fun ne => no ⟨i,lo,hi,ne⟩

/-- Arithmetic hypotheses on followers alone. The first choice of
subtraction avoids division entirely. For the second choice every
actual quotient must have colour false. -/
structure Protected (R : Rules) (χ : Nat → Bool) : Prop where
  switch : R.Switch χ
  first : ∀ n, R.w ≤ n → χ n = false →
    ∃ s ∈ R.S, ∀ d ∈ R.D, ¬ d ∣ n-s
  second : ∀ n, R.w ≤ n → χ n = true →
    ∃ s ∈ R.S, ∀ d ∈ R.D, d ∣ n-s → χ ((n-s)/d) = false

private theorem maxDiv (D : List Nat) : ∃ M, ∀ d ∈ D, d ≤ M := by
  induction D with
  | nil => exact ⟨0,by simp⟩
  | cons d ds ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨max d M,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    have := hM x hx
    omega

theorem Protected.initial (h : R.Protected χ) (a : Nat) : R.Shield χ true a := by
  intro n hn col
  obtain ⟨s,hs,avoid⟩ := h.first n (by omega) (Bool.eq_false_iff.mpr col)
  refine ⟨s,hs,?_⟩
  intro hit
  obtain ⟨m,hm,_⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,_,_,dv,_⟩ := mem_divisions.mp hm
  exact avoid d hd dv

theorem Protected.eventual (h : R.Protected χ)
    (gone : ∀ m, b ≤ m → χ m = false → R.value m ≠ 0) :
    ∃ B, R.w ≤ B ∧ ∀ a, B ≤ a → R.Shield χ false a := by
  obtain ⟨M,hM⟩ := maxDiv R.D
  refine ⟨R.w+b*M,by omega,?_⟩
  intro a ha n hn col
  obtain ⟨s,hs,avoid⟩ := h.second n (by omega) (by cases e : χ n <;> simp [e] at col ⊢)
  obtain ⟨_,_⟩ := R.steps_le _ hs
  refine ⟨s,hs,?_⟩
  intro hit
  obtain ⟨m,hm,zero⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,gt,_,dv,rfl⟩ := mem_divisions.mp hm
  have le := Nat.mul_le_mul_left b (hM d hd)
  exact gone _ ((Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega))
    (avoid d hd dv) zero

theorem Protected.separated (h : R.Protected χ) : R.Separated χ := by
  by_cases occur : ∀ N, ∃ m, N ≤ m ∧ χ m = false ∧ R.value m = 0
  · apply separated_of_late R χ (Nat.le_refl _)
    intro a ha t ht
    obtain ⟨m,hm,col,zero⟩ := occur t
    exact ⟨m,hm,(h.switch.extremal (R.true_legal a).1 false (by omega : a ≤ m)).1 col zero,
      ((h.initial a).pattern h.switch (by omega : a ≤ m)).1 (by simp [col])⟩
  obtain ⟨N,stop⟩ := Classical.not_forall.mp occur
  obtain ⟨B,large,opp⟩ := h.eventual (b := N)
    (fun m hn he hp => stop ⟨m,hn,he,hp⟩)
  apply separated_of_late R χ large
  intro a ha t ht
  have ex : ∃ y, t+R.w ≤ y ∧ χ y = true := by
    cases e : χ (t+R.w) with
    | true => exact ⟨_,Nat.le_refl _,e⟩
    | false =>
      refine ⟨t+R.w+R.w,by omega,?_⟩
      have eq := h.switch (t+R.w+R.w) (by omega) R.w R.largest
      rw [Nat.add_sub_cancel,e] at eq
      cases hc : χ (t+R.w+R.w)
      · rw [hc] at eq; contradiction
      · rfl
  obtain ⟨y,largeY,hy⟩ := ex
  obtain ⟨s,hs,free⟩ := opp a ha y (by omega) (by simp [hy])
  obtain ⟨_,_⟩ := R.steps_le _ hs
  have cs : χ (y-s) = false := by rw [h.switch y (by omega) s hs,hy]; rfl
  exact ⟨y-s,by omega,((opp a ha).pattern h.switch (by omega : a ≤ y-s)).2 cs free,
    ((h.initial a).pattern h.switch (by omega : a ≤ y-s)).1 (by simp [cs])⟩

end IMark.Driven.Rules
