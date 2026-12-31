import IMark.Research.Pointwise
import IMark.Research.RankRays
import IMark.Research.RankLiftLocal
import IMark.Research.RankLiftInteger

/-!
# Exact pointwise criterion for the {2,3} game

If a guess never settles in its zero bits, the two traces must differ
somewhere in every frame of three. The local certificate and the integer
lift then show that the true zeros eventually avoid multiples of five.
Conversely, that avoidance gives a legal guess with disagreements at
every point of an infinite arithmetic progression.
-/

namespace IMark.Long.Rank.Phase23

variable {a : Nat} {f : Nat → Nat}

private theorem star : Star 2 3 := Or.inr ⟨rfl,rfl⟩

private theorem separated (hf : Follows 2 3 a f)
    (he : ¬ ∃ t, ∀ i, t ≤ i → (f i = 0 ↔ value 2 3 i = 0)) : Lift.Separate a f := by
  intro n hn
  apply Classical.byContradiction
  intro h
  have same (i) (hi : i < 3) : bit 0 f (n+i) = bit 0 (value 2 3) (n+i) := by
    apply Eq.symm
    exact Classical.byContradiction fun ne => h ⟨i,hi,ne⟩
  have frames : frame 2 (bit 0 f) n = frame 2 (bit 0 (value 2 3)) n := by
    have e : bit 0 f n = bit 0 (value 2 3) n := same 0 (by decide)
    simp only [frame, Nat.reduceEqDiff, ↓reduceIte]
    rw [same 1 (by decide), same 2 (by decide), e]
  have eq := same_of_frame star (zero_tracks hf)
    (zero_tracks (real_follows (by decide) (by decide) a)) hn (Nat.le_refl n) frames
  apply he
  refine ⟨n, fun i hi => ?_⟩
  simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp (eq i hi)

theorem witness_of_failure (h : ¬ Pointwise 2 3) :
    ∃ a, Legal 2 3 a (guess 2 3 a 0) ∧ Lift.Separate a (guess 2 3 a 0) := by
  have he : ¬ EventuallyCorrect 2 3 := fun e => h ((pointwise_iff_correct star).mpr e)
  obtain ⟨a,ha⟩ := Classical.not_forall.mp he
  have hf := guess_zero_legal star a
  exact ⟨a,hf,separated hf.1 ha⟩

theorem missing (hf : Follows 2 3 a f) (hs : Lift.Separate a f) : Rays.NoFive := by
  apply (Lift.local_rules hf hs).no_five (Or.inl ⟨rfl,rfl,rfl⟩)
  intro m hm
  exact of_decide_eq_true hm.1

theorem not_pointwise_iff : ¬ Pointwise 2 3 ↔ Rays.NoFive := by
  constructor
  · intro h
    obtain ⟨a,hf,hs⟩ := witness_of_failure h
    exact missing hf.1 hs
  · intro h hp
    obtain ⟨a,ha,hg⟩ := Rays.permanent h
    obtain ⟨t,ht⟩ := hp a
    have he := ht _ ha.1 (a+2+t*5) (by omega)
    exact (hg t).2 (he.symm.trans (hg t).1)

/-- A statement solely about the real game, with no quantification over guesses. -/
theorem pointwise_iff :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ 5 ∣ m ∧ value 2 3 m = 0 := by
  constructor
  · intro h N
    apply Classical.byContradiction
    intro he
    exact not_pointwise_iff.mpr ⟨N,fun m hm hd hz => he ⟨m,hm,hd,hz⟩⟩ h
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨N,hN⟩ := not_pointwise_iff.mp ne
    obtain ⟨m,hm,hd,hz⟩ := h N
    exact hN m hm hd hz

/-- The sparse pattern classified in `RankRays` characterizes failure. -/
theorem failure_iff_rays : ¬ Pointwise 2 3 ↔ ∃ b, Rays.Law b := by
  rw [not_pointwise_iff]
  refine ⟨Rays.classify, ?_⟩
  rintro ⟨b,hb⟩
  refine ⟨5*b, ?_⟩
  rintro _ hn ⟨k,rfl⟩
  exact hb.center k (by omega)

end IMark.Long.Rank.Phase23
