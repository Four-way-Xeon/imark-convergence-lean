import IMark.Research.WaitSyncLimit

/-!
# Exact least waits and the first permanently failing start

The algorithms below do not enumerate the reader's state space. Binary
search needs a confirmed accepting endpoint. The individual cutoff and
the pointwise decision supply such endpoints in the two searches.
-/

namespace IMark.Driven.Joint

namespace DelaySearch

private def bisect (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo+1 < hi then
    let mid := (lo+hi)/2
    if f mid then bisect f lo mid else bisect f mid hi
  else hi
termination_by hi-lo
decreasing_by all_goals omega

private theorem crossing (f : Nat → Bool) (lo hi : Nat)
    (lt : lo < hi) (no : f lo = false) (yes : f hi = true) :
    f (bisect f lo hi) = true ∧ f (bisect f lo hi-1) = false := by
  rw [bisect]
  split
  · dsimp only
    split
    · next ok => exact crossing f lo _ (by omega) no ok
    next bad => exact crossing f _ hi (by omega) (Bool.eq_false_iff.mpr bad) yes
  exact ⟨yes,by rw [show hi-1=lo by omega,no]⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Exponential bracketing avoids a full bisection of a very large
cutoff when the first change occurs near zero. -/
private def bracket (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if 2*lo+1 < hi then
    if f (2*lo+1) then bisect f lo (2*lo+1) else bracket f (2*lo+1) hi
  else bisect f lo hi
termination_by hi-lo
decreasing_by omega

private theorem bracket_crossing (f : Nat → Bool) (lo hi : Nat)
    (lt : lo < hi) (no : f lo = false) (yes : f hi = true) :
    f (bracket f lo hi) = true ∧ f (bracket f lo hi-1) = false := by
  rw [bracket]
  split
  · split
    · next ok => exact crossing f lo _ (by omega) no ok
    next bad => exact bracket_crossing f _ hi (by omega) (Bool.eq_false_iff.mpr bad) yes
  exact crossing f lo hi lt no yes
termination_by hi-lo
decreasing_by omega

def locate (f : Nat → Bool) (hi : Nat) : Nat :=
  if f 0 then 0 else bracket f 0 hi

/-- No monotonicity is needed to find an adjacent change of truth
value. The application supplies monotonicity to prove minimality. -/
theorem locate_spec (f : Nat → Bool) {hi : Nat} (yes : f hi = true) :
    f (locate f hi) = true ∧ (locate f hi = 0 ∨ f (locate f hi-1) = false) := by
  rw [locate]
  split
  · next ok => exact ⟨ok,.inl rfl⟩
  next bad =>
    have lt : 0 < hi := Nat.pos_of_ne_zero (fun z => bad (z ▸ yes))
    have h := bracket_crossing f 0 hi lt (Bool.eq_false_iff.mpr bad) yes
    exact ⟨h.1,.inr h.2⟩

/-- Materialize one period before iterating it on every memory.
The original pointwise test is extensionally the same. -/
def pointAt {b N M : Nat} (T : Driver b N M) (i p : Nat) : Bool :=
  let v := Vector.ofFn (T.segment i p)
  Driver.same (Vector.ofFn (Nat.repeat (Cache.applyMap v) M))

theorem pointAt_eq {b N M : Nat} (T : Driver b N M) (i p : Nat) :
    pointAt T i p = T.pointAt i p := by
  have e : Cache.applyMap (Vector.ofFn (T.segment i p)) = T.segment i p := by
    funext x
    simp [Cache.applyMap]
  simp only [pointAt,Driver.pointAt,e]

end DelaySearch

variable {b N : Nat} (A : Source b N) (R : Rules) (hb : 1 < b)

/-- A decision at one start, also when pointwise convergence fails. -/
def finiteAt (a : Nat) : Bool :=
  checkWait A R hb a (ceiling A R a)

theorem finiteAt_iff (read : A.Reads hb R.inputs) (a : Nat) :
    finiteAt A R hb a = true ↔ ∃ c, R.Waits a c :=
  (checkWait_iff A R hb read _ _).trans (ceiling_iff A R hb read a)

/-- Compute the exact least finite wait, returning none for infinity. -/
def waitAt (a : Nat) : Option Nat :=
  let hi := ceiling A R a
  let test := checkWait A R hb a
  if test hi then some (DelaySearch.locate test hi) else none

theorem waitAt_spec (read : A.Reads hb R.inputs) (a : Nat) :
    match waitAt A R hb a with
    | none => ¬ ∃ c, R.Waits a c
    | some c => R.LeastWait a c := by
  unfold waitAt
  dsimp only
  by_cases yes : checkWait A R hb a (ceiling A R a) = true
  · rw [ite_eq_left yes]
    apply Rules.leastWait_iff.mpr
    obtain ⟨ok,prev⟩ := DelaySearch.locate_spec _ yes
    refine ⟨(checkWait_iff A R hb read _ _).mp ok,prev.imp_right ?_⟩
    exact fun f h => (Bool.eq_false_iff.mp f) ((checkWait_iff A R hb read _ _).mpr h)
  rw [ite_eq_right yes]
  exact mt (finiteAt_iff A R hb read a).mpr yes

theorem waitAt_none_iff (read : A.Reads hb R.inputs) (a : Nat) :
    waitAt A R hb a = none ↔ ¬ ∃ c, R.Waits a c := by
  have h := waitAt_spec A R hb read a
  cases e : waitAt A R hb a with
  | none => rw [e] at h; exact iff_of_true rfl h
  | some c =>
    rw [e] at h
    change R.LeastWait a c at h
    exact iff_of_false (by simp) (fun no => no ⟨c,h.1⟩)

theorem waitAt_some_iff (read : A.Reads hb R.inputs) (a c : Nat) :
    waitAt A R hb a = some c ↔ R.LeastWait a c := by
  have h := waitAt_spec A R hb read a
  cases e : waitAt A R hb a with
  | none =>
    rw [e] at h
    change ¬ ∃ c, R.Waits a c at h
    exact iff_of_false (by simp) (fun ok => h ⟨c,ok.1⟩)
  | some d =>
    rw [e] at h
    change R.LeastWait a d at h
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h,fun ok => h.unique ok⟩

/-- Permanent disagreement in every window excludes any finite wait. -/
theorem persistent_no_wait {a : Nat} (h : R.Persistent a) : ¬ ∃ c, R.Waits a c := by
  rintro ⟨c,ok⟩
  obtain ⟨f,g,hf,hg,bad⟩ := h
  obtain ⟨i,_,ne⟩ := bad (a+c) (by omega)
  exact ne (ok.tail hf hg (by omega))

private theorem earlier {a d : Nat} (h : ∃ c, R.Waits d c) (le : a ≤ d) :
    ∃ c, R.Waits a c := by
  obtain ⟨c,ok⟩ := h
  exact ⟨_,ok.earlier le⟩

/-- The first start admitting no finite deadline, or none if all do.
The factor is shared across the tests in the binary search. -/
def firstFailure : Option Nat :=
  let j := (A.driver R).meeting R.memories_pos
  if DelaySearch.pointAt (A.driver R) j j then none
  else
    let K := b^(R.memories*j)
    let fails := fun a => !checkWait A R hb a (K*(a+R.w)-(a+R.w))
    some (DelaySearch.locate fails (max R.w (b^j)))

private theorem firstFailure_eq :
    firstFailure A R hb = if A.point R then none else
      some (DelaySearch.locate (fun t => !finiteAt A R hb t)
        (max R.w (b^((A.driver R).meeting R.memories_pos)))) := by
  simp only [firstFailure,DelaySearch.pointAt_eq]
  rfl

theorem firstFailure_none_iff (read : A.Reads hb R.inputs) :
    firstFailure A R hb = none ↔ R.Pointwise := by
  rw [← A.point_iff R hb read,firstFailure_eq]
  split <;> simp_all

theorem firstFailure_spec (read : A.Reads hb R.inputs) {n : Nat}
    (found : firstFailure A R hb = some n) (a : Nat) :
    (∃ c, R.Waits a c) ↔ a < n := by
  let hi := max R.w (b^((A.driver R).meeting R.memories_pos))
  let fails := fun t => !finiteAt A R hb t
  rw [firstFailure_eq] at found
  change (if A.point R then none else some (DelaySearch.locate fails hi)) = some n at found
  split at found
  · contradiction
  next no =>
    have late := A.permanent R hb read (Bool.eq_false_iff.mpr no) (Nat.le_refl hi)
    have yes : fails hi = true := by
      rw [show fails hi = !finiteAt A R hb hi from rfl,Bool.not_eq_true',Bool.eq_false_iff]
      exact mt (finiteAt_iff A R hb read _).mp (persistent_no_wait R late)
    have e := DelaySearch.locate_spec _ yes
    rw [Option.some.inj found] at e
    obtain ⟨bad,prev⟩ := e
    have never : ¬ ∃ c, R.Waits n c := by
      rw [← finiteAt_iff A R hb read]
      intro ok
      simp [fails,ok] at bad
    constructor
    · intro ok
      exact Nat.lt_of_not_ge (fun le => never (earlier R ok le))
    intro lt
    have good := prev.resolve_left (by omega)
    have finite : finiteAt A R hb (n-1) = true := by simpa [fails] using good
    exact earlier R ((finiteAt_iff A R hb read _).mp finite) (by omega)

end IMark.Driven.Joint
