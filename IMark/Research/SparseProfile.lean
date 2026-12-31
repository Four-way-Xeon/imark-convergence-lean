import IMark.Research.Sparse

/-!
# Exact local synchronization and preservation of one seed bit

Some distant windows admit an especially simple description. A short
prefix directs every possible seed to one of two traces according to
its final bit. That bit is read back at an explicitly distant heap.
The two traces then merge permanently.
-/

namespace IMark.Long.Sparse

variable {u v a n c r x y ds : Nat} {f g : Nat → Nat}

/-- Uniformity over seeds at just one starting heap, for zero tests only. -/
def LocalBound (u v a c : Nat) : Prop :=
  ∀ f g, Legal u v a f → Legal u v a g →
    ∀ m, a+c ≤ m → (f m = 0 ↔ g m = 0)

/-- The endpoint identity and the subsequent merging both quantify
over all trajectories, even those with illegal initial values. -/
structure Profile (u v a n : Nat) : Prop where
  valid : 0 < u ∧ u < v ∧ v ≤ a ∧ 0 < n
  echo : ∀ f, Follows u v a f →
    (f (a+(n-1)) = 0 ↔ f (a+(v-1)) = 0)
  tail : ∀ f g, Follows u v a f → Follows u v a g →
    ∀ m, a+n ≤ m → (f m = 0 ↔ g m = 0)

theorem Profile.exact (h : Profile u v a n) : LocalBound u v a c ↔ n ≤ c := by
  obtain ⟨hu,hv,ha,hn⟩ := h.valid
  constructor
  · intro hc
    by_cases hl : n ≤ c
    · exact hl
    have h₀ := guess_legal hu hv ha (by decide : 0 ≤ 1)
    have h₁ := guess_legal hu hv ha (by decide : 1 ≤ 1)
    have he := hc _ _ h₀ h₁ (a+(n-1)) (by omega)
    rw [h.echo _ h₀.1, h.echo _ h₁.1, guess, ite_eq_right (by omega),
      guess, ite_eq_right (by omega)] at he
    exact False.elim (Nat.one_ne_zero (he.mp rfl))
  · intro hc f g hf hg m hm
    exact h.tail f g hf.1 hg.1 m (by omega)

theorem Profile.lower (h : Profile u v a n) (c : Nat) (hc : PaperBound u v c) : n ≤ c := by
  apply h.exact.mp
  intro f g hf hg m hm
  rw [hc.tail h.valid.1 h.valid.2.1 hf hg hm]

theorem propagate (hu : 0 < u) (hv : u < v)
    (hf : Follows u v a f) (hg : Follows u v a g)
    (h : ∀ j, j < v → (f (a+(n+j)) = 0 ↔ g (a+(n+j)) = 0)) :
    ∀ m, a+n ≤ m → (f m = 0 ↔ g m = 0) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hs : m < a+n+v
    · simpa only [show a+(n+(m-(a+n))) = m by omega] using h (m-(a+n)) (by omega)
    rw [hf m (by omega), hg m (by omega), mex_eq_zero_iff, mex_eq_zero_iff]
    simp only [List.mem_cons, eq_comm (a := 0),
      ih (m-v) (by omega) (by omega), ih (m-u) (by omega) (by omega)]

def route (v x y s : Nat) : Nat := if s.testBit (v-1) then x else y

/-- The final v bits of both traces must coincide. Positions 0 through
v-1 of each short row simply encode its seed, in chronological order. -/
def profileOK (u v n r ds x y : Nat) (rows : List Nat) : Bool :=
  decide (r < n) &&
    routeOK u v r ds (route v x y) rows &&
    runOK u v (n+v) ds x && runOK u v (n+v) ds y &&
    x.testBit (n-1) && !(y.testBit (n-1)) && (x >>> n == y >>> n)

theorem profile_sound {rows : List Nat} (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hd : Gates u v a (n+v) ds) (hok : profileOK u v n r ds x y rows = true) :
    Profile u v a n := by
  simp only [profileOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hr,hrows⟩,hx⟩,hy⟩,h₀⟩,h₁⟩,heq⟩ := hok
  have classify (f : Nat → Nat) (hf : Follows u v a f) :
      ∃ s, (s.testBit (v-1) = true ↔ f (a+(v-1)) = 0) ∧
        ∀ i, r ≤ i → i < n+v → ((route v x y s).testBit i = true ↔ f (a+i) = 0) := by
    obtain ⟨s,_,hs,h⟩ := route_sound hu hv hd (by omega) hrows hf
    have hrun : runOK u v (n+v) ds (route v x y s) = true := by
      unfold route
      split
      · exact hx
      · exact hy
    exact ⟨s,hs _ (by omega),fun _ hl hi => run_sound hu hv hd hrun hf h hi hl⟩
  have final (f : Nat → Nat) (hf : Follows u v a f) (j : Nat) (hj : j < v) :
      (f (a+(n+j)) = 0 ↔ (y >>> n).testBit j = true) := by
    obtain ⟨s,_,h⟩ := classify f hf
    rw [← h (n+j) (by omega) (by omega)]
    have he : route v x y s >>> n = y >>> n := by
      unfold route
      split <;> simp [heq]
    rw [← he, Nat.testBit_shiftRight]
  refine ⟨⟨hu,hv,ha,by omega⟩,?_,?_⟩
  · intro f hf
    obtain ⟨s,hs,h⟩ := classify f hf
    rw [← h (n-1) (by omega) (by omega), ← hs, route]
    cases s.testBit (v-1) <;> simp [h₀,h₁]
  · intro f g hf hg
    apply propagate hu hv hf hg
    intro j hj
    exact (final f hf j hj).trans (final g hg j hj).symm

/-- The first two graph entries supply the two division inputs at the
target. The input is padded on the left to a multiple of six. -/
def verify (u v a n r : Nat) (ls : List Line) (x y : Nat) (rows : List Nat) : Bool :=
  let b := a-a%6
  let w := n+v+a%6
  let p := get ls 0
  let q := get ls 1
  checked u v ls && covers b w 2 p && covers b w 3 q &&
    profileOK u v n r (signals b w p q >>> (a%6)) x y rows

theorem verified {ls : List Line} {rows : List Nat} (hu : 0 < u) (hv : u < v)
    (ha : v ≤ a) (hal : 6 ≤ a) (h : verify u v a n r ls x y rows = true) :
    Profile u v a n := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hls,h₂⟩,h₃⟩,hok⟩ := h
  have hg := incoming (by omega) (by omega)
    (checked_sound hu hv hls 0) (checked_sound hu hv hls 1) h₂ h₃
  refine profile_sound hu hv ha ?_ hok
  intro i hi
  rw [Nat.testBit_shiftRight, hg _ (by omega), show a-a%6+(a%6+i) = a+i by omega]

end IMark.Long.Sparse
