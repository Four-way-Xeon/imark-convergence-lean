import IMark.Research.SparseBirth

/-!
# Exact descents, large jumps, and a possible permanent split

As long as the local zero settling time exceeds the short reset width,
moving the start one position to the right preserves the absolute time
of settling. Thus the waiting time decreases by exactly one. A large
increase can only begin immediately after a short reset.

There are two different ways uniformity could fail. Arbitrarily large
jumps at arbitrarily late starts are equivalent to pointwise convergence
without a uniform time. A single permanent jump characterizes failure
even of pointwise convergence.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a b c d m n k t : Nat}

/-- Exact zero-test synchronization time at one start. -/
def Exact (u v a n : Nat) : Prop := ∀ c, LocalBound u v a c ↔ n ≤ c

theorem LocalBound.weaken (h : LocalBound u v a c) (hcd : c ≤ d) :
    LocalBound u v a d := fun f g hf hg m hm => h f g hf hg m (by omega)

theorem Test.weaken (h : Test u v a c) (hcd : c ≤ d) :
    Test u v a d := fun m hm => h m (by omega)

/-- Whenever the start at a has no short reset, the next start can
neither introduce nor remove a delay measured in absolute heap sizes.
This also includes the case of infinite settling time. -/
theorem delayed_step (g : Star u v) (ha : v ≤ a)
    (h : ¬LocalBound u v a (width u)) :
    LocalBound u v (a+1) c ↔ LocalBound u v a (c+1) := by
  rw [local_iff g (by omega : v ≤ a+1), local_iff g ha]
  have hs : ¬Agree u v (gates u v) a (a+width u) := fun e => h ((local_iff g ha).mpr e)
  constructor
  · intro e
    exact e.extend (by omega) (by omega)
  · intro e
    have hc : width u ≤ c+1 := by
      by_cases hl : c+1 ≤ width u
      · exact False.elim (hs (e.extend (Nat.le_refl _) (by omega)))
      omega
    have := width_range g
    apply Classical.byContradiction
    intro ne
    exact splice (two_low (j := 0) g (by decide)) (by omega) (by omega) (by omega)
      hs ne (e.extend (Nat.le_refl _) (by omega))

/-- The entire descending part of a long delay is forced. -/
theorem Exact.shift (g : Star u v) (ha : v ≤ a) (h : Exact u v a n)
    (hk : k+width u ≤ n) : Exact u v (a+k) (n-k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have prev := ih (by omega)
    have hs : ¬LocalBound u v (a+k) (width u) := fun e =>
      False.elim (by have := (prev _).mp e; omega)
    intro c
    rw [Nat.add_succ, delayed_step g (by omega) hs, prev]
    omega

/-- One split, at an identifiable first start, persists forever. -/
def Persistent (u v a : Nat) : Prop :=
  Previous u v a ∧ ∀ c, ¬Test u v a c

/-- At arbitrarily late starts a short reset is immediately followed
by an arbitrarily long delay, detected by the specified pair alone. -/
def LargeJumps (u v : Nat) : Prop :=
  ∀ k, ∃ a, k < a ∧ Previous u v a ∧ ¬Test u v a k

/-- A persistent start separates exactly the starts that settle in
finite time from those that do not. -/
theorem Persistent.threshold (g : Star u v) (h : Persistent u v a) (b : Nat) :
    (∃ c, LocalBound u v b c) ↔ b < a := by
  have hv := h.1.1
  constructor
  · rintro ⟨c,hc⟩
    by_cases hb : b < a
    · exact hb
    have he := (local_iff g (by omega : v ≤ b)).mp hc
    have old := he.extend (by omega : a ≤ b) (show b+c ≤ a+(b+c) by omega)
    have lo := (local_iff g (by omega : v ≤ a)).mpr old
    exact False.elim (h.2 (b+c) (lo _ _ (probe_legal g (by omega) true)
      (probe_legal g (by omega) false)))
  · intro hb
    have old := (h.1.agree g).extend (by omega : b ≤ a-1)
      (show a+(width u-1) ≤ b+(a+width u) by omega)
    refine ⟨a+width u,?_⟩
    intro f t hf ht i hi
    have he := old _ _ (zero_tracks hf.1) (zero_tracks ht.1) i hi
    simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he

theorem Persistent.unique (g : Star u v) (h : Persistent u v a)
    (h' : Persistent u v b) : a = b := by
  have ht : ¬ b < a := fun lt => (Nat.lt_irrefl b) ((h'.threshold g b).mp
    ((h.threshold g b).mpr lt))
  have ht' : ¬ a < b := fun lt => (Nat.lt_irrefl a) ((h.threshold g a).mp
    ((h'.threshold g a).mpr lt))
  omega

/-- If the zero test fails for every waiting time at a single start,
there is a first such start, and its predecessor resets quickly. -/
private theorem first_persistent (g : Star u v) (ha : ∀ c, ¬LocalBound u v a c) :
    ∃ b, Persistent u v b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have hv : v < a := by
      by_cases h : a ≤ v
      · have hw := width_range g
        have ne : ¬Agree u v (gates u v) a (a+38) := by
          intro e
          apply ha 38
          intro f t hf ht i hi
          have he := e _ _ (zero_tracks hf.1) (zero_tracks ht.1) i hi
          simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he
        obtain ⟨b,hb,hp,_⟩ := first_failure g (by omega) (by omega) ne
        exact False.elim (by have := hp.1; omega)
      omega
    by_cases hprev : LocalBound u v (a-1) (width u)
    · have hp : Previous u v a := ⟨hv,hprev⟩
      refine ⟨a,hp,?_⟩
      intro c hc
      exact ha (c+width u) ((local_test g hp (by omega)).mpr (hc.weaken (by omega)))
    apply ih (a-1) (by omega)
    intro c hc
    have bad := (delayed_step (c := c) g (by omega : v ≤ a-1) hprev).mpr
      (hc.weaken (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at bad
    exact ha c bad

/-- Local settling times for individual zero tests already imply full
pointwise convergence in both games. -/
theorem pointwise_iff_local (g : Star u v) :
    Pointwise u v ↔ ∀ a, ∃ c, LocalBound u v a c := by
  constructor
  · intro h a
    obtain ⟨t,ht⟩ := h a
    refine ⟨t,?_⟩
    intro f p hf hp n hn
    rw [ht _ hf.1 n (by omega),ht _ hp.1 n (by omega)]
  · intro h
    apply pointwise_of_late g
    intro a
    let b := a+v
    obtain ⟨c,hc⟩ := h b
    have he := (local_iff g (by unfold b; omega : v ≤ b)).mp hc
    have h' := he.extend (Nat.le_refl _) (show b+c ≤ b+(c+width u) by omega)
    have hw := width_range g
    obtain ⟨m,hm,_,hr⟩ := (agree_iff_local (two_low (j := 0) g (by decide))
      (by omega : width u-1 < width u) (show b+width u ≤ b+(c+width u) by omega)).mp h'
    exact ⟨m,by unfold b at hm; omega,(reset_iff g).mpr hr⟩

theorem not_pointwise_iff (g : Star u v) :
    ¬Pointwise u v ↔ ∃ a, Persistent u v a := by
  rw [pointwise_iff_local g]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    exact first_persistent g (a := a) fun c hc => ha ⟨c,hc⟩
  · rintro ⟨a,h⟩ hall
    exact (Nat.lt_irrefl a) ((h.threshold g a).mp (hall a))

theorem large_iff (g : Star u v) :
    LargeJumps u v ↔ Pointwise u v ∧ ¬∃ c, PaperBound u v c := by
  constructor
  · intro h
    constructor
    · apply pointwise_of_late g
      intro k
      obtain ⟨a,ha,hp,_⟩ := h k
      have hprev := hp.2
      have := hp.1
      exact ⟨a-1,by omega,(reset_iff g).mpr ((local_iff g (by omega)).mp hprev)⟩
    · intro hb
      obtain ⟨c,hc⟩ := (bound_iff_birth g).mp hb
      obtain ⟨a,_,hp,ne⟩ := h c
      exact ne (hc a hp)
  · rintro ⟨h,hb⟩ k
    obtain ⟨b,hk,hr⟩ := ((pointwise_iff_late g).mp h) k
    have he := (reset_iff g).mp hr
    let d := b+width u+k
    have hn : ¬BirthTests u v d := fun hc => hb ((bound_iff_birth g).mpr ⟨d,hc⟩)
    unfold BirthTests at hn
    obtain ⟨a,ha⟩ := Classical.not_forall.mp hn
    obtain ⟨hp,ne⟩ := Classical.not_imp.mp ha
    refine ⟨a,?_,hp,fun ht => ne (ht.weaken (by unfold d; omega))⟩
    by_cases hs : k < a
    · exact hs
    have hv := hp.1
    have hl := (local_iff g (by omega : v ≤ a)).mpr
      (he.extend (by omega) (show b+width u ≤ a+d by unfold d; omega))
    exact False.elim (ne (hl _ _ (probe_legal g (by omega) true)
      (probe_legal g (by omega) false)))

/-- The two failure modes are mutually exclusive by the preceding equivalences. -/
theorem no_bound_iff (g : Star u v) :
    (¬∃ c, PaperBound u v c) ↔ LargeJumps u v ∨ ∃ a, Persistent u v a := by
  rw [large_iff g, ← not_pointwise_iff g]
  constructor
  · intro hb
    by_cases h : Pointwise u v
    · exact Or.inl ⟨h,hb⟩
    · exact Or.inr h
  · rintro (h|h)
    · exact h.2
    · intro hb
      apply h
      rw [pointwise_iff_local g]
      obtain ⟨c,hc⟩ := hb
      intro a
      exact ⟨c,fun f t hf ht n hn => by rw [hc.tail g.pos.1 g.pos.2 hf ht hn]⟩

end IMark.Long.Sparse
