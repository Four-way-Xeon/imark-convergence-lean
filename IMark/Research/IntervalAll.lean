import IMark.Research.IntervalSharp

/-!
# Single-divisor games on a full interval of subtractions

All nonempty initial intervals of positive subtraction sizes and all
divisors d ≥ 2. Pointwise convergence permits a separate deadline for
each initial heap. A paper bound must work for every initial heap.
-/

namespace IMark.Driven.IntervalSteps

variable {R : Rules} {t d : Nat}

/-- The two classifications, including every possible uniform deadline. -/
theorem all_intervals (h : Interval R t) (single : R.D=[d]) :
    (R.Pointwise ↔ t=2 ∨ d%t=1) ∧
    (∀ v, R.PaperBound v ↔ t=2 ∧ 3*d+1≤v) := by
  have gt := h.gt
  by_cases eq : t=2
  · subst t
    have c : UnitStep R d := ⟨h,single⟩
    have pw : R.Pointwise := fun a _ _ f g =>
      ⟨a+(3*d+1),fun _ => R.tail c.upper f g⟩
    exact ⟨iff_of_true pw (.inl rfl),fun v => (c.sharp v).trans (and_iff_right rfl).symm⟩
  obtain ⟨truth,never⟩ := Clock.classification h (by omega) single
  exact ⟨truth.trans (or_iff_right eq).symm,fun v =>
    iff_of_false (never v) (fun e => eq e.1)⟩

/-- A concrete list in increasing order, so clients need no list hypotheses. -/
def game (t d : Nat) (ht : 1<t) (hd : 1<d) : Rules where
  S := List.range' 1 (t-1)
  w := t-1
  D := [d]
  positive := by omega
  largest := by simp only [List.mem_range'_1];omega
  steps_le := by
    intro s e
    simp only [List.mem_range'_1] at e
    omega
  divs := by simp [hd]

theorem game_interval (ht : 1<t) (hd : 1<d) : Interval (game t d ht hd) t := by
  refine ⟨ht,?_⟩
  intro s
  simp only [game,List.mem_range'_1]
  omega

theorem single_divisor (t d : Nat) (ht : 1<t) (hd : 1<d) :
    ((game t d ht hd).Pointwise ↔ t=2 ∨ d%t=1) ∧
    (∀ v, (game t d ht hd).PaperBound v ↔ t=2 ∧ 3*d+1≤v) :=
  all_intervals (game_interval ht hd) rfl

theorem uniform (t d : Nat) (ht : 1<t) (hd : 1<d) :
    (∃ v, (game t d ht hd).PaperBound v) ↔ t=2 :=
  ⟨fun ⟨v,p⟩ => (((single_divisor t d ht hd).2 v).mp p).1,fun eq =>
    ⟨_,((single_divisor t d ht hd).2 _).mpr ⟨eq,Nat.le_refl _⟩⟩⟩

/-- Starts with a permanent discrepancy exist arbitrarily late in
precisely the remaining parameter range. -/
theorem persistent (t d : Nat) (ht : 1<t) (hd : 1<d) :
    (∃ A, ∀ a, A ≤ a → (game t d ht hd).Persistent a) ↔ 3≤t ∧ d%t≠1 := by
  rw [← Rules.failure_iff_persistent,(single_divisor t d ht hd).1]
  omega

end IMark.Driven.IntervalSteps
