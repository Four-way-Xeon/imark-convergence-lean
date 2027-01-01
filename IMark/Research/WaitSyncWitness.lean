import IMark.Research.WaitSyncSearch

/-!
# An executable separating seed for an infinite wait

The all-zero memory serves as a fixed reference. If a legal memory is
still different from it at the individual cutoff, the same two guesses
are different in every window, including the initial window.
-/

namespace IMark.Driven.Joint

variable {b N : Nat} (A : Source b N) (R : Rules) (hb : 1 < b)

/-- A legal memory whose trajectory never meets that of the all-zero
seed, or none if there is a finite waiting time. -/
def badSeed (a : Nat) : Option (Fin R.memories) :=
  let q := Cache.summary hb A R a (ceiling A R a)
  let v := Vector.ofFn (Sync.product A R hb q 0)
  let ref := v[(zeroSeed R).val]
  (List.finRange R.memories).find? fun x => seedOK R a x && decide (v[x.val] ≠ ref)

private theorem badSeed_eq (read : A.Reads hb R.inputs) (a : Nat) :
    badSeed A R hb a = (List.finRange R.memories).find? fun x =>
      seedOK R a x && decide (steps R.update (a+R.w) (ceiling A R a) x ≠
        steps R.update (a+R.w) (ceiling A R a) (zeroSeed R)) := by
  obtain ⟨left,right⟩ := Cache.lowDigits_spec hb a (ceiling A R a)
  unfold badSeed
  simp only [Cache.summary_eq,Sync.product_summary A R hb read,left,right,Vector.getElem_ofFn]
  rfl

theorem badSeed_none_iff (read : A.Reads hb R.inputs) (a : Nat) :
    badSeed A R hb a = none ↔ ∃ c, R.Waits a c := by
  rw [badSeed_eq A R hb read,List.find?_eq_none,← ceiling_iff A R hb read,
    waits_iff_merges,merges_iff]
  simp only [List.mem_finRange,forall_const,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨ceiling_ge A R hb a,?_⟩
    intro x y hx hy
    have same (z : Fin R.memories) (hz : seedOK R a z = true) :
        steps R.update (a+R.w) (ceiling A R a) z =
        steps R.update (a+R.w) (ceiling A R a) (zeroSeed R) :=
      Decidable.byContradiction (fun ne => h z ⟨hz,ne⟩)
    exact (same x hx).trans (same y hy).symm
  rintro ⟨_,h⟩ x ⟨hx,ne⟩
  exact ne (h x _ hx (zeroSeed_legal R a))

theorem badSeed_sound (read : A.Reads hb R.inputs) {a : Nat} {x : Fin R.memories}
    (found : badSeed A R hb a = some x) :
    seedOK R a x = true ∧ ∀ t, steps R.update (a+R.w) t x ≠
      steps R.update (a+R.w) t (zeroSeed R) := by
  rw [badSeed_eq A R hb read] at found
  have h := List.find?_some found
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun _ hit => h.2 (pair_ceiling A R hb read hit)⟩

/-- This implication uses only the rules, with no automaticity premise.
A disagreement of memories rules out a common width-w window of values.
Use the next window to cover even equality of the two initial guesses. -/
theorem apart_windows {a : Nat} {x y : Fin R.memories}
    (apart : ∀ t, steps R.update (a+R.w) t x ≠ steps R.update (a+R.w) t y)
    {f g : Nat → Nat} (hf : R.Legal a f) (hg : R.Legal a g)
    (dx : R.Matches a f x) (dy : R.Matches a g y) :
    ∀ m, a ≤ m → ∃ i, i < R.w ∧ f (m+i) ≠ g (m+i) := by
  intro m hm
  apply Classical.byContradiction
  intro no
  have same (n : Nat) (lo : m ≤ n) (hi : n < m+R.w) : f n = g n := by
    apply Decidable.byContradiction
    intro ne
    exact no ⟨n-m,by omega,by rwa [Nat.add_sub_of_le lo]⟩
  have more : f (m+R.w) = g (m+R.w) := by
    rw [hf.1 _ (by omega),hg.1 _ (by omega)]
    have e : R.S.map (fun s => f (m+R.w-s)) = R.S.map (fun s => g (m+R.w-s)) := by
      apply List.map_congr_left
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      exact same _ (by omega) (by omega)
    rw [e]
  have miss := apart (m-a+1)
  rw [R.steps_frame hf.1 (fun _ => R.digit_lt hf) dx,
      R.steps_frame hg.1 (fun _ => R.digit_lt hg) dy,Nat.add_sub_of_le hm] at miss
  apply miss
  apply R.encode_eq
  intro i hi
  by_cases last : m+1+i = m+R.w
  · change f (m+1+i) = g (m+1+i)
    rw [last,more]
  exact same _ (by omega) (by omega)

/-- The computed memory and the zero memory realize the persistent
disagreement on legal game predictions. -/
theorem badSeed_witness (read : A.Reads hb R.inputs) {a : Nat} {x : Fin R.memories}
    (found : badSeed A R hb a = some x) :
    ∃ f g, R.Legal a f ∧ R.Legal a g ∧ R.Matches a f x ∧ (∀ i < R.w, g (a+i) = 0) ∧
      ∀ m, a ≤ m → ∃ i, i < R.w ∧ f (m+i) ≠ g (m+i) := by
  obtain ⟨h,apart⟩ := badSeed_sound A R hb read found
  obtain ⟨f,hf,dx⟩ := realize_legal R h
  obtain ⟨g,hg,dy⟩ := realize_legal R (zeroSeed_legal R a)
  refine ⟨f,g,hf,hg,dx,?_,apart_windows R apart hf hg dx dy⟩
  intro i hi
  have digits : R.Matches 0 (fun _ => 0) (zeroSeed R) :=
    R.frame_matches (fun _ _ => R.radix_pos)
  exact (dy i hi).symm.trans (digits i hi)

theorem waitAt_none_iff_persistent (read : A.Reads hb R.inputs) (a : Nat) :
    waitAt A R hb a = none ↔ R.Persistent a := by
  rw [waitAt_none_iff A R hb read]
  refine ⟨?_,persistent_no_wait R⟩
  intro no
  cases e : badSeed A R hb a with
  | none => exact False.elim (no ((badSeed_none_iff A R hb read a).mp e))
  | some x =>
    obtain ⟨f,g,hf,hg,_,_,wrong⟩ := badSeed_witness A R hb read e
    exact ⟨f,g,hf,hg,wrong⟩

theorem firstFailure_persistent_iff (read : A.Reads hb R.inputs) {n : Nat}
    (found : firstFailure A R hb = some n) (a : Nat) :
    R.Persistent a ↔ n ≤ a := by
  rw [← waitAt_none_iff_persistent A R hb read,waitAt_none_iff A R hb read,
    firstFailure_spec A R hb read found]
  omega

end IMark.Driven.Joint
