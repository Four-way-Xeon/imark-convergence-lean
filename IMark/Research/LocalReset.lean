import IMark.Research.RankTwo

/-!
# From synchronization to the gaps between short reset windows

A length-`w` overlap has at most two distinct outgoing histories. If a
pair from the left interval still differs there, it must exhaust those
possibilities. A split on the right can therefore be continued all the
way from the left endpoint. This gives an exact local-to-global test,
including the finite-length and the one-start versions.
-/

namespace IMark.Long.Rank

variable {u v a b c d k w r n : Nat} {B : Nat → Bool} {p q : Nat → Bool}

/-- Every pair of binary traces at start a agrees from heap b onwards. -/
def Agree (u v : Nat) (B : Nat → Bool) (a b : Nat) : Prop :=
  ∀ p q, Tracks u v a B p → Tracks u v a B q → Same p q b

theorem Tracks.restrict (hp : Tracks u v a B p) (ha : a ≤ c) :
    Tracks u v c B p := fun i hi => hp _ (by omega)

theorem Agree.extend (h : Agree u v B a b) (ha : c ≤ a) (hb : b ≤ d) :
    Agree u v B c d := by
  intro p q hp hq m hm
  exact h p q (hp.restrict ha) (hq.restrict ha) m (by omega)

/-- No choice of a shared witnessing pair is needed in the hypotheses. -/
theorem splice (hw : TwoTracks u v B w) (hac : a ≤ c) (hcb : c+w ≤ b) (hbd : b ≤ d)
    (hl : ¬Agree u v B a b) (hr : ¬Agree u v B c d) : ¬Agree u v B a d := by
  intro hd
  apply hr
  unfold Agree at hl
  obtain ⟨p, hp⟩ := Classical.not_forall.mp hl
  obtain ⟨q, hq⟩ := Classical.not_forall.mp hp
  obtain ⟨h₁, h₂q⟩ := Classical.not_imp.mp hq
  obtain ⟨h₂, ne⟩ := Classical.not_imp.mp h₂q
  have all (s : Nat → Bool) (hs : Tracks u v c B s) : Same p s d := by
    rcases hw c p q s (h₁.restrict hac) (h₂.restrict hac) hs with e | e | e
    · exact False.elim (ne fun m hm => e m (by omega))
    · exact fun m hm => e m (by omega)
    · exact fun m hm => (hd _ _ h₁ h₂ m hm).trans (e m (by omega))
  intro s t hs ht m hm
  exact (all s hs m hm).symm.trans (all t ht m hm)

/-- An interval longer than w resets its input precisely if it contains a
resetting subinterval of any prescribed length strictly greater than w. -/
theorem agree_iff_local (hw : TwoTracks u v B w) (hk : w < k) (hb : a+k ≤ b) :
    Agree u v B a b ↔ ∃ c, a ≤ c ∧ c+k ≤ b ∧ Agree u v B c (c+k) := by
  constructor
  · intro h
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases h' : a+k = b
      · exact ⟨a, by omega, by omega, by rwa [h']⟩
      by_cases hl : Agree u v B a (b-1)
      · obtain ⟨c, hc, hc', e⟩ := ih (b-1) (by omega) (by omega) hl
        exact ⟨c, hc, by omega, e⟩
      have hr : Agree u v B (b-k) b := by
        apply Classical.byContradiction
        intro ne
        exact splice hw (by omega) (by omega) (by omega) hl ne h
      exact ⟨b-k, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega : k ≤ b)]⟩
  · rintro ⟨c, hc, hc', h⟩
    exact h.extend hc hc'

/-- A local reset depends only on the next k blocking bits, beginning
after the seed window. -/
def Reset (u v : Nat) (B : Nat → Bool) (a k : Nat) : Prop :=
  ∀ p q, Tracks u v a B p → Tracks u v a B q →
    frame u p (a+k) = frame u q (a+k)

theorem reset_iff (g : Star u v) : Reset u v B a k ↔ Agree u v B a (a+k) := by
  constructor
  · intro h p q hp hq
    exact same_of_frame g hp hq (by omega) (by omega) (h p q hp hq)
  · intro h p q hp hq
    have eq := h p q hp hq
    unfold frame
    rw [eq (a+k) (by omega), eq (a+k+1) (by omega), eq (a+k+2) (by omega),
      eq (a+k+3) (by omega)]

def BoundedGaps (u v : Nat) (B : Nat → Bool) (k r : Nat) : Prop :=
  ∀ a, ∃ c, a ≤ c ∧ c ≤ a+r ∧ Reset u v B c k

theorem sync_iff_gaps (g : Star u v) (hw : TwoTracks u v B w) (hk : w < k) :
    Sync u v (k+r) B ↔ BoundedGaps u v B k r := by
  constructor
  · intro h a
    obtain ⟨c, hc, hc', he⟩ := (agree_iff_local hw hk
      (show a+k ≤ a+(k+r) by omega)).mp (h a)
    exact ⟨c, hc, by omega, (reset_iff g).mpr he⟩
  · intro h a
    obtain ⟨c, hc, hc', he⟩ := h a
    exact ((reset_iff g).mp he).extend hc (by omega)

theorem gaps14 : Sync 1 4 (36+r) (block 1 4 0) ↔
    BoundedGaps 1 4 (block 1 4 0) 36 r :=
  sync_iff_gaps (Or.inl ⟨rfl,rfl⟩) twoTracks14 (by decide)

theorem gaps23 : Sync 2 3 (28+r) (block 2 3 0) ↔
    BoundedGaps 2 3 (block 2 3 0) 28 r :=
  sync_iff_gaps (Or.inr ⟨rfl,rfl⟩) twoTracks23 (by decide)

end IMark.Long.Rank
