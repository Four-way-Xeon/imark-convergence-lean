import IMark.Research.IntervalTruth

/-!
# Synchronizing one score at a time

The only hypothesis on initial guesses is that the mex update has
already started. Once lower scores agree, a shared occurrence of j
fixes that entire layer forever.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n m j g k a b u : Nat} {f : Nat → Nat}

def Low (R : Rules) (f : Nat → Nat) (b j : Nat) : Prop :=
  ∀ n, b ≤ n → ∀ k, k < j → (f n=k ↔ R.value n=k)

structure Layer (R : Rules) (f : Nat → Nat) (a b j : Nat) : Prop where
  run : R.Follows a f
  late : a+R.w ≤ b
  low : Low R f b j

def Hit (R : Rules) (f : Nat → Nat) (b u j : Nat) : Prop :=
  ∃ n, b ≤ n ∧ n ≤ u ∧ f n=j ∧ R.value n=j

theorem reaches (c : Clock R t d) (_h : R.Follows a f) (hm : a+R.w ≤ m) :
    k ∈ (R.S.map (fun s => f (m-s)) ++ R.inputs m) ↔
      (∃ n, n<m ∧ m<n+t ∧ f n=k) ∨ k ∈ R.inputs m := by
  have hw := c.width
  rw [List.mem_append]
  apply or_congr_left
  constructor
  · intro p
    obtain ⟨s,hs,he⟩ := List.mem_map.mp p
    have := (c.steps s).mp hs
    exact ⟨m-s,by omega,by omega,he⟩
  · rintro ⟨n,lt,gap,eq⟩
    exact List.mem_map.mpr ⟨m-n,(c.steps _).mpr ⟨by omega,by omega⟩,by
      rw [show m-(m-n)=n by omega,eq]⟩

theorem smaller_seen (c : Clock R t d) (h : R.Follows a f) (hm : a+R.w ≤ m)
    (small : k < f m) : (∃ n, n<m ∧ m<n+t ∧ f n=k) ∨ k ∈ R.inputs m :=
  (c.reaches h hm).mp (mem_of_lt_mex (by rwa [← h m hm]))

theorem avoids (c : Clock R t d) (h : R.Follows a f) (hm : a+R.w ≤ m)
    (eq : f m=k) : ¬ ((∃ n, n<m ∧ m<n+t ∧ f n=k) ∨ k ∈ R.inputs m) := by
  intro p
  rw [h m hm] at eq
  exact mex_not_mem _ (eq.symm ▸ (c.reaches h hm).mpr p)

theorem too_close (c : Clock R t d) (h : R.Follows a f) (hm : a+R.w ≤ m)
    (lt : n<m) (gap : m<n+t) (eq : f n=k) : f m ≠ k :=
  fun e => c.avoids h hm e (.inl ⟨n,lt,gap,eq⟩)

theorem at_least (h : Layer R f a b j) (high : b ≤ n) (lo : j ≤ R.value n) :
    j ≤ f n := by
  by_cases sm : f n<j
  · have := (h.low n high _ sm).mp rfl;omega
  omega

theorem retained (c : Clock R t d) (h : Layer R f a b j)
    (hn : b ≤ n) (eq : f n=j) (truth : R.value n=j) :
    Low R f n (j+1) := by
  have la := h.late
  have real := (R.true_legal a).1
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro lm l lt
    by_cases el : l<j
    · exact h.low m (by omega) l el
    rw [show l=j by omega]
    by_cases same : m=n
    · rw [same,eq,truth]
    by_cases near : m<n+t
    · exact iff_of_false (c.too_close h.run (by omega) (by omega) near eq)
        (c.too_close real (by omega) (by omega) near truth)
    constructor
    · intro em
      rcases Nat.lt_trichotomy (R.value m) j with low|yes|hi
      · have := (h.low m (by omega) _ low).mpr rfl;omega
      · exact yes
      exfalso
      apply c.avoids h.run (by omega) em
      rcases c.smaller_seen real (by omega) hi with ⟨x,lt,gap,p⟩|p
      · exact .inl ⟨x,lt,gap,(ih x lt (by omega) _ (by omega)).mpr p⟩
      exact .inr p
    intro em
    have lo := at_least h (by omega : b≤m) (by omega)
    by_cases high : j < f m
    · exfalso
      apply c.avoids real (by omega) em
      rcases c.smaller_seen h.run (by omega) high with ⟨x,lt,gap,p⟩|p
      · exact .inl ⟨x,lt,gap,(ih x lt (by omega) _ (by omega)).mp p⟩
      exact .inr p
    omega

/-- A true j forces a predicted j either there or among its t−1
immediate predecessors once the lower layers have settled. -/
theorem nearby (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ n) (truth : R.value n=j) :
    ∃ m, m ≤ n ∧ n<m+t ∧ f m=j := by
  have ht := c.size
  have late := h.late
  have lo := at_least h high (by omega)
  by_cases e : f n=j
  · exact ⟨n,by omega,by omega,e⟩
  rcases c.smaller_seen h.run (by omega : a+R.w≤n) (show j<f n by omega) with ⟨m,lt,gap,r⟩|gate
  · exact ⟨m,by omega,gap,r⟩
  exact False.elim (c.avoids (R.true_legal a).1 (by omega) truth (.inr gate))

/-- An unblocked prediction returns exactly t places later. -/
theorem advance (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ n) (eq : f n=j) (next : n+t=m)
    (truth : j ≤ R.value m) (safe : j ∉ R.inputs m) : f m=j := by
  have la := h.late
  have lo := at_least h (by omega : b≤m) truth
  by_cases lt : j<f m
  · rcases c.smaller_seen h.run (by omega) lt with ⟨x,le,gap,e⟩|gate
    · exact False.elim (c.too_close h.run (by omega) (by omega) (by omega) eq e)
    exact False.elim (safe gate)
  omega

/-- A missed zero at the expected return time gives a shared zero
one step later whenever the true score there is zero. -/
theorem after_block (c : Clock R t d) (h : Layer R f a b 0)
    (high : b ≤ n) (eq : f n=0) (next : n+t=m)
    (bad : 0 ∈ R.inputs m) (truth : R.value (m+1)=0) : f (m+1)=0 := by
  have la := h.late
  by_cases e : f (m+1)=0
  · exact e
  rcases c.smaller_seen h.run (by omega) (show 0<f (m+1) by omega) with ⟨x,lt,gap,r⟩|gate
  · by_cases endp : x=m
    · subst x; exact False.elim (c.avoids h.run (by omega) r (.inr bad))
    exact False.elim (c.too_close h.run (by omega) (by omega) (by omega) eq r)
  exact False.elim (c.avoids (R.true_legal a).1 (by omega) truth (.inr gate))

theorem advance_or_hit (c : Clock R t d) (h : Layer R f a b j)
    (high : b ≤ n) (eq : f n=j) (next : n+t=m) (le : m+1 ≤ u)
    (truth : j ≤ R.value m) (gate : j ∈ R.inputs m → j=0 ∧ R.value (m+1)=0) :
    Hit R f b u j ∨ f m=j := by
  by_cases safe : j ∈ R.inputs m
  · obtain ⟨rfl,z⟩ := gate safe
    exact .inl ⟨m+1,by omega,le,c.after_block h high eq next safe z,z⟩
  exact .inr (c.advance h high eq next truth safe)

end IMark.Driven.IntervalSteps.Clock
