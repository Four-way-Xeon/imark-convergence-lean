import IMark.Research.Transfer14PhaseBridge
import IMark.Research.RankLiftInteger
import IMark.Research.Pointwise

/-!
# Pointwise convergence and zero-valued multiples of five

Once a tail avoids zeros at all multiples of five, the same progression
has no zero division offers either. An all-zero seed ending in this
progression gives a permanent disagreement. For the converse, failure of
pointwise convergence supplies a permanently separate zero history to
which the local phase tests apply.
-/

namespace IMark.Long.Rank.Phase14

variable {a : Nat} {f : Nat → Nat}

def NoFive : Prop :=
  ∃ N, ∀ m, N ≤ m → 5 ∣ m → value 1 4 m ≠ 0

private theorem star : Star 1 4 := Or.inl ⟨rfl,rfl⟩

theorem permanent (h : NoFive) :
    ∃ a, Legal 1 4 a (guess 1 4 a 0) ∧ ∀ k,
      guess 1 4 a 0 (a+3+k*5) = 0 ∧ value 1 4 (a+3+k*5) ≠ 0 := by
  obtain ⟨N,hN⟩ := h
  let a := 5*N+7
  have hf := guess_legal (u := 1) (v := 4) (a := a) (b := 0)
    (by decide) (by decide) (by unfold a; omega) (by decide)
  refine ⟨a,hf,?_⟩
  intro k
  have hz : guess 1 4 a 0 (a+3) = 0 := by rw [guess, ite_eq_right (by omega)]
  refine ⟨?_, hN _ (by unfold a; omega) (by unfold a; omega)⟩
  apply IMark.Long.Tracks.propagate (k := k) (by decide : 0 < 1) (by decide : 1 < 4)
    hf.1 (by omega) hz
  intro j _ _ he
  rcases IMark.Long.Tracks.gate_cases he with ⟨hd,hz⟩ | ⟨hd,hz⟩
  · exact hN _ (by unfold a; omega) (by unfold a; omega) hz
  · exact hN _ (by unfold a; omega) (by unfold a; omega) hz

theorem failure_of_no_five (h : NoFive) : ¬ Pointwise 1 4 := by
  obtain ⟨a,ha,hg⟩ := permanent h
  intro hp
  obtain ⟨n,hn⟩ := hp a
  have he := hn _ ha.1 (a+3+n*5) (by omega)
  exact (hg n).2 (he.symm.trans (hg n).1)

private theorem separated (hf : Follows 1 4 a f)
    (he : ¬ ∃ t, ∀ i, t ≤ i → (f i = 0 ↔ value 1 4 i = 0)) : Separate a f := by
  intro n hn
  apply Classical.byContradiction
  intro h
  have same (i) (hi : i < 4) : bit 0 f (n+i) = bit 0 (value 1 4) (n+i) := by
    apply Eq.symm
    exact Classical.byContradiction fun ne => h ⟨i,hi,ne⟩
  have frames : frame 1 (bit 0 f) n = frame 1 (bit 0 (value 1 4)) n := by
    simp only [frame, ↓reduceIte]
    rw [same 1 (by decide), same 2 (by decide), same 3 (by decide)]
    have e : bit 0 f n = bit 0 (value 1 4) n := same 0 (by decide)
    rw [e]
  have eq := same_of_frame star (zero_tracks hf)
    (zero_tracks (real_follows (by decide) (by decide) a)) hn (Nat.le_refl n) frames
  apply he
  refine ⟨n, fun i hi => ?_⟩
  simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp (eq i hi)

theorem witness_of_failure (h : ¬ Pointwise 1 4) :
    ∃ a f, Follows 1 4 a f ∧ Separate a f := by
  have he : ¬ EventuallyCorrect 1 4 := fun e => h ((pointwise_iff_correct star).mpr e)
  obtain ⟨a,ha⟩ := Classical.not_forall.mp he
  have hf := (guess_zero_legal star a).1
  exact ⟨a,_,hf,separated hf ha⟩

theorem no_five_of_rules {N : Nat} (h : Phase.Rules Pair 1 2 (-2) N) : NoFive :=
  h.no_five (Or.inr ⟨rfl,rfl,rfl⟩) pair_zero

end IMark.Long.Rank.Phase14
