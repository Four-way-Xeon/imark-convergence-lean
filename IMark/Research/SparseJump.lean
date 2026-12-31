import IMark.Research.SparseProfile

/-!
# Moving the start by one heap can sharply change the synchronization time

One more update forces the last seed bit to be false by an exact
division move to zero. All trajectories started earlier must therefore
enter the same one of the two long traces. Two short certificate rows
establish the matching lower bound for the preceding start.
-/

namespace IMark.Long.Sparse

variable {u v a r n c x y ds b : Nat} {f g : Nat → Nat}

private theorem later (hf : Follows u v b f) (hb : b ≤ a) : Follows u v a f :=
  fun m hm => hf m (by omega)

private theorem blocked (hf : Follows u v b f) (hb : b < a)
    (hh : 0 ∈ divValues u v (a+(v-1))) :
    f (a+(v-1)) ≠ 0 := by
  rw [hf _ (by omega), ne_eq, mex_eq_zero_iff]
  simp [hh]

/-- Two exact local synchronization times, at a and a−1. The split time
r is measured from a. At the earlier start the corresponding offset is r+1. -/
structure Jump (u v a n r : Nat) : Prop where
  profile : Profile u v a n
  gate : 0 ∈ divValues u v (a+(v-1))
  split : ∀ f g, Follows u v a f → Follows u v a g →
    (f (a+(v-1)) = 0 ↔ g (a+(v-1)) = 0) →
    ∀ m, a+r ≤ m → (f m = 0 ↔ g m = 0)
  delayed : ∀ c, LocalBound u v (a-1) c → r+1 ≤ c

/-- The prediction error is exactly characterized. The true value at
the target is nonzero, and every guessed zero on the last seed produces
a zero at that target. -/
theorem Jump.nonzero (h : Jump u v a n r) : value u v (a+(n-1)) ≠ 0 := by
  obtain ⟨hu,hv,ha,_⟩ := h.profile.valid
  rw [ne_eq, h.profile.echo _ (real_follows hu hv a)]
  exact blocked (real_follows hu hv 0) (by omega) h.gate

/-- Even trajectories with different earlier starts synchronize by
the indicated absolute heap. -/
theorem Jump.earlier (h : Jump u v a n r) {d : Nat}
    (hb : b < a) (hd : d < a) (hf : Follows u v b f) (hg : Follows u v d g) :
    ∀ m, a+r ≤ m → (f m = 0 ↔ g m = 0) :=
  h.split f g (later hf (by omega)) (later hg (by omega))
    (iff_of_false (blocked hf hb h.gate) (blocked hg hd h.gate))

theorem Jump.before (h : Jump u v a n r) :
    LocalBound u v (a-1) c ↔ r+1 ≤ c := by
  obtain ⟨hu,hv,ha,_⟩ := h.profile.valid
  refine ⟨h.delayed c, ?_⟩
  intro hc f g hf hg m hm
  exact h.earlier (by omega) (by omega) hf.1 hg.1 m (by omega)

private def usable (u v r ds y : Nat) :=
  !y.testBit (v-1) && runOK u v (r+v) ds y

private def extras (u v r ds : Nat) (rows : List Nat) : Bool :=
  decide (0 < r) && ds.testBit (v-1) &&
    (rows.any fun x => usable u v r ds x && x.testBit (r-1)) &&
    (rows.any fun y => usable u v r ds y && !y.testBit (r-1))

/-- Every candidate with a nonzero final seed can be realized as the
zero tests of a legal trajectory started one step earlier. -/
private theorem previous (hu : 0 < u) (hv : u < v) (ha : v < a)
    (hd : Gates u v a (r+v) ds) (hr : 0 < r)
    (hh : 0 ∈ divValues u v (a+(v-1))) (ht : usable u v r ds y = true) :
    ∃ f, Legal u v (a-1) f ∧ (y.testBit (r-1) = true ↔ f (a+(r-1)) = 0) := by
  simp only [usable, Bool.and_eq_true, Bool.not_eq_true'] at ht
  let f := trial u v (a-1) (y <<< 1)
  have hf : Legal u v (a-1) f := trial_legal hu hv (by omega) _
  refine ⟨f,hf,?_⟩
  apply run_sound (r := 0) hu hv hd ht.2 (later hf.1 (by omega)) _ (by omega) (by omega)
  intro j hj
  rw [Nat.zero_add]
  by_cases he : j = v-1
  · rw [he, ht.1]
    exact iff_of_false (by decide) (blocked hf.1 (by omega) hh)
  unfold f
  rw [trial, ite_eq_right (by omega), show a+j-(a-1) = 1+j by omega,
    Nat.testBit_shiftLeft, Nat.add_sub_cancel_left]
  simp

private theorem split_of_routes {rows : List Nat} (hu : 0 < u) (hv : u < v)
    (hd : Gates u v a (n+v) ds) (hr : r < n)
    (hrows : routeOK u v r ds (route v x y) rows = true)
    (hf : Follows u v a f) (hg : Follows u v a g)
    (hs : f (a+(v-1)) = 0 ↔ g (a+(v-1)) = 0) :
    ∀ m, a+r ≤ m → (f m = 0 ↔ g m = 0) := by
  obtain ⟨s,_,hsf,hf'⟩ := route_sound hu hv hd (by omega) hrows hf
  obtain ⟨t,_,hsg,hg'⟩ := route_sound hu hv hd (by omega) hrows hg
  have hb : s.testBit (v-1) = t.testBit (v-1) := Bool.eq_iff_iff.mpr
    ((hsf _ (by omega)).trans (hs.trans (hsg _ (by omega)).symm))
  apply propagate hu hv hf hg
  intro j hj
  rw [← hf' j hj, ← hg' j hj, route, route, hb]

private theorem jump_sound {rows : List Nat} (hu : 0 < u) (hv : u < v) (ha : v < a)
    (hd : Gates u v a (n+v) ds)
    (hok : profileOK u v n r ds x y rows = true)
    (he : extras u v r ds rows = true) : Jump u v a n r := by
  have hp := profile_sound hu hv (by omega) hd hok
  simp only [profileOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hr,hrows⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hok
  simp only [extras, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.not_eq_true'] at he
  obtain ⟨⟨⟨hr',hgate⟩,⟨x',_,hx,hx'⟩⟩,⟨y',_,hy,hy'⟩⟩ := he
  have hh := (hd (v-1) (by omega)).mp hgate
  refine ⟨hp,hh,fun _ _ hf hg => split_of_routes hu hv hd hr hrows hf hg,?_⟩
  intro c hc
  have hd' : Gates u v a (r+v) ds := fun i hi => hd i (by omega)
  obtain ⟨f,hf,ef⟩ := previous hu hv ha hd' hr' hh hx
  obtain ⟨g,hg,eg⟩ := previous hu hv ha hd' hr' hh hy
  by_cases hl : r+1 ≤ c
  · exact hl
  have heq := hc f g hf hg (a+(r-1)) (by omega)
  rw [← ef, ← eg, hx', hy'] at heq
  simp at heq

theorem certifyJump {u v a n r : Nat} (data : List Line × Nat × Nat × List Nat)
    (hu : 0 < u) (hv : u < v) (ha : v < a) (hal : 6 ≤ a)
    (h : (verify u v a n r data.1 data.2.1 data.2.2.1 data.2.2.2 &&
      extras u v r (signals (a-a%6) (n+v+a%6) (get data.1 0) (get data.1 1) >>> (a%6))
        data.2.2.2) = true) :
    Jump u v a n r := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hls,h₂⟩,h₃⟩,hok⟩,he⟩ := h
  have hg := incoming (by omega) (by omega)
    (checked_sound hu hv hls 0) (checked_sound hu hv hls 1) h₂ h₃
  refine jump_sound hu hv ha ?_ hok he
  intro i hi
  rw [Nat.testBit_shiftRight, hg _ (by omega), show a-a%6+(a%6+i) = a+i by omega]

end IMark.Long.Sparse
