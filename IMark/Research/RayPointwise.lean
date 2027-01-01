import IMark.Research.GrowthLayers

/-!
# Pointwise convergence as eventual synchronization of finite memory

For arbitrary finite i-Mark rules, pointwise convergence is equivalent
to the existence of a resetting prefix at each positive starting index.
A nonresetting tail gives two legal restarts from every sufficiently
late position, disagreeing inside every window of one memory width.
No automaticity hypothesis is used here.
-/

namespace IMark.Driven

variable {M n t : Nat} {F : Nat → Endo M}

def Settles (F : Nat → Endo M) := ∀ n, 0 < n → ∃ t, Reset F n t

private theorem common {P : Fin M → Nat → Prop}
    (mono : ∀ i k l, k ≤ l → P i k → P i l)
    (each : ∀ i, ∃ k, P i k) : ∃ k, ∀ i, P i k := by
  have aux (s : List (Fin M)) : ∃ k, ∀ i ∈ s, P i k := by
    induction s with
    | nil => exact ⟨0,by simp⟩
    | cons a s ih =>
      obtain ⟨k,all⟩ := ih
      obtain ⟨l,first⟩ := each a
      refine ⟨k+l,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with e|mem
      · subst i; exact mono _ _ _ (by omega) first
      exact mono _ _ _ (by omega) (all i mem)
  obtain ⟨k,all⟩ := aux (List.finRange M)
  exact ⟨k,fun i => all i (List.mem_finRange _)⟩

theorem reset_of_each
    (each : ∀ x y, ∃ k, steps F n k x=steps F n k y) : ∃ k, Reset F n k := by
  have mono (x y : Fin M) (i j : Nat) (le : i ≤ j)
      (same : steps F n i x=steps F n i y) : steps F n j x=steps F n j y := by
    rw [← Nat.add_sub_of_le le,steps_add,steps_add F _ _ _ y,same]
  apply common (P := fun x k => ∀ y, steps F n k x=steps F n k y)
  · exact fun x i j le h y => mono x y i j le (h y)
  exact fun x => common (mono x) (each x)

theorem later_never (h : ∀ t, ¬ Reset F n t) {m : Nat} (le : n ≤ m) :
    ∀ t, ¬ Reset F m t := fun k e => h (m-n+k) (reset_inside e le (by omega))

namespace Rules

variable (R : Rules) {a m : Nat} {f g : Nat → Nat}

/-- Comparison at one fixed start. -/
theorem agreement (hf : R.Legal a f) (hg : R.Legal a g)
    (reset : Reset R.update (a+R.w) t) (lo : a+max R.w t ≤ m) :
    f m=g m := by
  have hw := R.positive
  let j := m-a-1
  have eq : a+j+1=m := by unfold j;omega
  have h : Reset R.update (a+R.w) (j+1) :=
    reset_inside reset (Nat.le_refl _) (by omega)
  have same := h (R.frame a f) (R.frame a g)
  rw [R.steps_frame hf.1 (fun _ => R.digit_lt hf) (R.frame_matches fun _ => R.digit_lt hf),
    R.steps_frame hg.1 (fun _ => R.digit_lt hg) (R.frame_matches fun _ => R.digit_lt hg),
    eq] at same
  have read : R.Matches m f (R.frame m f) :=
    R.frame_matches fun i hi => R.digit_lt hf (by omega)
  have other : R.Matches m g (R.frame m g) :=
    R.frame_matches fun i hi => R.digit_lt hg (by omega)
  rw [same] at read
  exact (read 0 hw).symm.trans (other 0 hw)

/-- At least one difference in every width-w window, starting with the
initial legal guesses themselves. -/
def Persistent (a : Nat) :=
  ∃ f g, R.Legal a f ∧ R.Legal a g ∧
    ∀ m, a ≤ m → ∃ i, i < R.w ∧ f (m+i) ≠ g (m+i)

theorem persistent_of_never (hn : R.w ≤ n)
    (no : ∀ t, ¬ Reset R.update n t) : R.Persistent n := by
  have pair : ∃ x y, ∀ t, steps R.update n t x ≠ steps R.update n t y := by
    apply Classical.byContradiction
    intro bad
    have all (x y) : ∃ t, steps R.update n t x=steps R.update n t y :=
      Classical.byContradiction fun e => bad ⟨x,y,fun t h => e ⟨t,h⟩⟩
    obtain ⟨t,good⟩ := reset_of_each all
    exact no t good
  obtain ⟨x,y,apart⟩ := pair
  let a := n-R.w
  have eq : a+R.w=n := Nat.sub_add_cancel hn
  obtain ⟨f,hf,bf,mf⟩ := R.realize a x
  obtain ⟨g,hg,bg,mg⟩ := R.realize a y
  have lf := R.restart hf
  have lg := R.restart hg
  rw [eq] at lf lg
  refine ⟨f,g,lf,lg,?_⟩
  intro m hm
  apply Classical.byContradiction
  intro same
  let j := m-a-1
  have start : a+j+1=m := by have := R.positive;unfold j;omega
  have miss := apart (j+1)
  rw [← eq,R.steps_frame hf bf mf,R.steps_frame hg bg mg,start] at miss
  exact miss (R.encode_eq (fun i hi => Classical.byContradiction fun e => same ⟨i,hi,e⟩))

theorem persistent_excludes (bad : R.Persistent a) : ¬ R.Pointwise := by
  rintro pw
  obtain ⟨f,g,hf,hg,wrong⟩ := bad
  obtain ⟨k,ok⟩ := pw a f g hf hg
  obtain ⟨i,_,diff⟩ := wrong (a+k) (by omega)
  exact diff (ok _ (by omega))

theorem settles_iff : Settles R.update ↔ R.Pointwise := by
  constructor
  · intro all i f g hf hg
    obtain ⟨t,h⟩ := all (i+R.w) (by have := R.positive;omega)
    exact ⟨_,fun _ => R.agreement hf hg h⟩
  intro pw n _
  apply Classical.byContradiction
  intro no
  have never : ∀ t, ¬ Reset R.update n t := fun t h => no ⟨t,h⟩
  exact R.persistent_excludes (R.persistent_of_never (n := n+R.w) (by omega)
    (later_never never (by omega))) pw

theorem failure_iff_persistent : (¬ R.Pointwise) ↔ ∃ A, ∀ n, A ≤ n → R.Persistent n := by
  constructor
  · intro no
    obtain ⟨n,bad⟩ := Classical.not_forall.mp (mt R.settles_iff.mp no)
    obtain ⟨_,none⟩ := Classical.not_imp.mp bad
    have never : ∀ t, ¬ Reset R.update n t := fun t h => none ⟨t,h⟩
    exact ⟨n+R.w,fun m hm => R.persistent_of_never (by omega) (later_never never (by omega))⟩
  rintro ⟨A,all⟩
  exact R.persistent_excludes (all A (Nat.le_refl _))

end Rules
end IMark.Driven
