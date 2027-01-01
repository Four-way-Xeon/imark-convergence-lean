import IMark.Research.ProbeWindows

/-!
# One-sided and mixed observations on a fixed periodic plan

The only pattern we need to exclude is that the first prescribed play
hits the selected digit while the second play is correct and misses it.
In particular, at each start one may separately choose either truth or
the second prescribed play for the usual one-bit comparison.

If there is no uniform bound, arbitrarily late rectangles of starts and
delays have a common counterexample to both comparisons in each window.
The counterexample may vary with the window and delay.
-/

namespace IMark.Driven.Rules.ProbeWindows

variable {R : Rules} {a T H P : Nat} {table : Nat → Nat}

/-- The left hit and correctness of the right play force a true hit. -/
def Safe (R : Rules) (table : Nat → Nat) (x T : Nat) :=
  R.leftPlay table x (x+T) = R.target table x →
  R.rightPlay table x (x+T) = R.value (x+T) →
  R.value (x+T) = R.target table x

theorem safe_of_bit {truth : Bool} (h : Bit R table truth a T) :
    Safe R table a T := by
  intro left right
  have e := h.mp left
  rwa [right,ite_self] at e

/-- The captured block starts at least H positions before the far endpoint. -/
theorem settled_of_safe (plan : R.Plan H P table)
    (safe : ∀ x, a ≤ x → x < a+2*P → Safe R table x T) :
    Settled R a (T+2*P-H) := by
  intro f g hf hg n hn
  have eq {f} (hf : R.Legal a f) : f n = R.value n := by
    obtain ⟨b,hb,size,hit⟩ := plan.capture hf (R.true_legal a) T
    have lower : b+T ≤ n := by omega
    have seed : R.frame (b+T) f = R.frame (b+T) R.value := by
      apply R.encode_eq
      intro i hi
      have hi' := Nat.lt_of_lt_of_le hi plan.large
      obtain ⟨target,both⟩ := hit i hi'
      obtain ⟨left,right⟩ := both (b+i+T) (by omega)
      have e := safe (b+i) (by omega) (by omega) (left.trans target.symm) right
      rw [show b+T+i=b+i+T by omega]
      exact target.symm.trans e.symm
    have ff := seeded_frame (hf.later (by omega : a ≤ b+T)) lower
    rw [seed] at ff
    exact ff.symm.trans (seeded_frame (R.true_legal _) lower)
  exact (eq hf).trans (eq hg).symm

theorem bound_of_safe (plan : R.Plan H P table) (h : ∀ a, Safe R table a T) :
    R.PaperBound (max R.w (T+2*P-H)) := by
  refine ⟨Nat.le_max_left _ _, fun a => settled_iff.mp ?_⟩
  exact (settled_of_safe plan (a := a) (fun x _ _ => h x)).before
    (Nat.le_refl _) (Nat.add_le_add_left (Nat.le_max_right _ _) _)

theorem uniform_iff_safe (plan : R.Plan H P table) :
    (∃ c, R.PaperBound c) ↔ ∃ T, ∀ a, Safe R table a T := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun a => safe_of_bit ((settled_iff.mpr (hc.2 a)).bit table true (Nat.le_refl _))⟩
  rintro ⟨T,h⟩
  exact ⟨_,bound_of_safe plan h⟩

/-- The Boolean choice of comparator is local to each restart. -/
theorem uniform_iff_mixed (plan : R.Plan H P table) :
    (∃ c, R.PaperBound c) ↔ ∃ T, ∀ a, ∃ truth, Bit R table truth a T := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun a => ⟨false,(settled_iff.mpr (hc.2 a)).bit table false (Nat.le_refl _)⟩⟩
  rintro ⟨T,h⟩
  exact ⟨_,bound_of_safe plan (fun a => (h a).elim fun _ e => safe_of_bit e)⟩

theorem pointwise_iff_safe (plan : R.Plan H P table) :
    Pointwise R ↔ ∀ A, ∃ a T, A ≤ a ∧ ∀ x, a ≤ x → x < a+2*P → Safe R table x T := by
  constructor
  · intro hp A
    obtain ⟨a,T,ha,h⟩ := (pointwise_iff_late plan true).mp hp A
    exact ⟨a,T,ha,fun x lo hi => safe_of_bit (h x lo hi)⟩
  intro h A
  obtain ⟨a,T,ha,safe⟩ := h A
  exact ⟨a+(T+2*P-H),(settled_of_safe plan safe).before ha (by omega)⟩

/-- An oriented witness with the right play exactly equal to truth. -/
def RejectsBoth (R : Rules) (table : Nat → Nat) (x T : Nat) :=
  R.leftPlay table x (x+T) = R.target table x ∧
  R.rightPlay table x (x+T) = R.value (x+T) ∧
  R.value (x+T) ≠ R.target table x

theorem no_uniform_iff_common (plan : R.Plan H P table) :
    (¬ ∃ c, R.PaperBound c) ↔ ∀ A N C, ∃ a, A ≤ a ∧
      ∀ b, a ≤ b → b ≤ a+N → ∀ T ≤ C,
        ∃ x, b ≤ x ∧ x < b+2*P ∧ RejectsBoth R table x T := by
  constructor
  · intro no A N C
    obtain ⟨p,hp,rect⟩ := (no_uniform_iff_rectangles plan true).mp no A 0 (N+C+2*P)
    obtain ⟨a,lo,_,bad⟩ := rect p (by omega) (by omega) (N+C+2*P) (Nat.le_refl _)
    refine ⟨a,by omega,?_⟩
    intro b hb hi T ht
    apply Classical.byContradiction
    intro miss
    have safe : ∀ x, b ≤ x → x < b+2*P → Safe R table x T := by
      intro x hx le left right
      exact Classical.byContradiction fun ne => miss ⟨x,hx,le,left,right,ne⟩
    have done := (settled_of_safe plan safe).before hb (by omega : b+(T+2*P-H) ≤ a+(N+C+2*P))
    exact bad (done.bit table true (Nat.le_refl _))
  rintro h ⟨c,hc⟩
  obtain ⟨a,_,fail⟩ := h 0 0 c
  obtain ⟨x,_,_,left,_,ne⟩ := fail a (by omega) (by omega) c (Nat.le_refl _)
  exact ne ((hc.trueBitTest table x).mp left)

end IMark.Driven.Rules.ProbeWindows
