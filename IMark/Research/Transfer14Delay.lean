import IMark.Research.Transfer14
import IMark.Research.Transfer14DelayInput
import IMark.Research.Transfer14DelayBook

/-!
# An additive reduction to synchronization of the zero layer

A level-zero error late in a trace cannot be followed by a long tail of
level-one errors once the lower layer has settled. The local obstruction
is checked by resolution. It does not require a bound on the zero layer.

Together with the single-layer transfer for an early last zero error,
this turns any zero bound c into a full bound c + 493.
-/

namespace IMark.Long.Rank

variable {a c n t : Nat} {f : Nat → Nat}

namespace Transfer.Delay

private theorem last_aligned {B : Nat} (hf : Follows 1 4 a f)
    (hB : 36 ∣ B) (big : 324 ≤ B) (ha : a+4 ≤ B) (ht : B+288 ≤ t) (he : bit 0 f t ≠ bit 0 G t)
    (hs : ∀ m, t < m → bit 0 f m = bit 0 G m) (hn : t+323 ≤ n) :
    bit 1 f n = bit 1 G n := by
  apply Classical.byContradiction
  intro hne
  let M := 36*(t/36-8)
  have hb : 36 ∣ M ∧ 324 ≤ M ∧ a+4 ≤ M ∧ M+288 ≤ t ∧ t < M+324 := by
    unfold M
    omega
  let x : Witness := {
    B := M, start := a, f := f, last := t, out := n
    aligned := hb.1, size := hb.2.1, initialized := hb.2.2.1, rule := hf
    left := hb.2.2.2.1, right := hb.2.2.2.2, before := he
    after := fun m hm => hs m (by omega)
    late := by omega
    final := hne
  }
  exact impossible x.satisfies

/-- A last zero error at least 327 positions into a trace cannot be
followed by a one error 323 or more positions later. -/
theorem last_zero_late (hf : Follows 1 4 a f)
    (ht : a+327 ≤ t) (he : bit 0 f t ≠ bit 0 G t)
    (hs : ∀ m, t < m → bit 0 f m = bit 0 G m) (hn : t+323 ≤ n) :
    bit 1 f n = bit 1 G n := by
  by_cases ha : a < 320
  · exact False.elim (he (Start.small14 ha _ _ (zero_tracks hf)
      (zero_tracks (real_follows (by decide) (by decide) a)) t (by omega)))
  exact last_aligned (B := 36*((a+39)/36)) hf (by omega) (by omega)
    (by omega) (by omega) he hs hn

theorem last_zero (hf : Follows 1 4 a f)
    (ht : a+612 ≤ t) (he : bit 0 f t ≠ bit 0 G t)
    (hs : ∀ m, t < m → bit 0 f m = bit 0 G m) (hn : t+323 ≤ n) :
    bit 1 f n = bit 1 G n :=
  last_zero_late hf (by omega) he hs hn

private theorem final_error {P : Nat → Prop} {b : Nat}
    (end_at : ∀ i, b ≤ i → ¬P i) (occurs : P t) :
    ∃ j, t ≤ j ∧ P j ∧ ∀ k, j < k → ¬ P k := by
  suffices aux : ∀ r i, b ≤ i+r → P i →
      ∃ j, i ≤ j ∧ P j ∧ ∀ k, j < k → ¬ P k from aux b t (by omega) occurs
  intro r
  induction r with
  | zero =>
    intro i h hi
    exact False.elim (end_at i (by omega) hi)
  | succ r ih =>
    intro i hb hi
    by_cases h : ∃ k, i < k ∧ P k
    · obtain ⟨k,hk,hp⟩ := h
      obtain ⟨j,hj,h₁,h₂⟩ := ih k (by omega) hp
      exact ⟨j, by omega, h₁, h₂⟩
    · exact ⟨i, Nat.le_refl _, hi, fun j hj hp => h ⟨j,hj,hp⟩⟩

private theorem zero (h : Sync 1 4 c (block 1 4 0)) (hf : Follows 1 4 a f)
    (hn : a+c ≤ n) : bit 0 f n = bit 0 G n :=
  h a _ _ (zero_tracks hf)
    (zero_tracks (real_follows (by decide) (by decide) a)) n hn

/-- Uniform zero synchronization controls the one indicator of an
arbitrary full trace, including before it acquired the correct zeros. -/
theorem one_tight (h : Sync 1 4 c (block 1 4 0)) (hf : Follows 1 4 a f)
    (hn : a+c+433 ≤ n) : bit 1 f n = bit 1 G n := by
  have real := real_follows (u := 1) (v := 4) (by decide) (by decide) a
  by_cases ha : a < 320
  · have hz := Start.small14 ha _ _ (zero_tracks hf) (zero_tracks real)
    have hp := ones_after (t := a+272) hf (by omega) (fun i hi => hz i (by omega))
    have hq := ones_after (t := a+272) real (by omega) (fun _ _ => rfl)
    exact transfer14 h (a+272) _ _ hp hq n (by omega)
  let B := 36*((a+39)/36)
  have hb : 36 ∣ B ∧ 324 ≤ B ∧ a+4 ≤ B ∧ B ≤ a+39 := by unfold B; omega
  by_cases early : ∀ i, B+288 ≤ i → bit 0 f i = bit 0 G i
  · -- Start the 71-step windows exactly where the 612-step diagram
    -- would begin testing for a last zero error. No second alignment.
    have hp := ones_after (t := B+284) hf (by omega) (fun i hi => early i (by omega))
    have hc := zero_sync_lower (Or.inl ⟨rfl,rfl⟩) h
    apply Classical.byContradiction
    intro hne
    apply long_split (B := B+288) (by omega) (by omega) (by omega) hp hne
      (c/36-1) (by omega)
    intro x y hx hy i hi
    exact h _ _ _ hx hy i (by omega)
  obtain ⟨i,hi⟩ := Classical.not_forall.mp early
  obtain ⟨hl,he⟩ := Classical.not_imp.mp hi
  have done (k) (hk : a+c ≤ k) : ¬ (bit 0 f k ≠ bit 0 G k) :=
    fun ne => ne (zero h hf hk)
  obtain ⟨j,hj,herr,hgood⟩ := final_error done he
  have hlt : j < a+c := by
    by_cases hc : a+c ≤ j
    · exact False.elim (done j hc herr)
    · omega
  exact last_aligned hf hb.1 hb.2.1 hb.2.2.1 (by omega) herr (fun m hm => Classical.byContradiction (hgood m hm))
    (by omega)

/-- All higher values follow after at most 60 additional updates. -/
theorem full_tight (h : Sync 1 4 c (block 1 4 0)) (hf : Follows 1 4 a f)
    (hn : a+(c+493) ≤ n) : f n = G n := by
  have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
  have hend : a+c+433+High.delay 1 ≤ n := by
    rw [Nat.add_assoc (a+c), Nat.add_assoc a]
    exact hn
  apply follows_of_low (b := a+c+433) g hf (by omega) _ hend
  intro i hi hsmall
  have hz := zero h hf (n := i) (by omega)
  have ho := one_tight h hf hi
  have low : G i = 0 ∨ G i = 1 := by unfold G; omega
  change f i = G i
  rcases low with h₀|h₁
  · rw [h₀]
    simpa [bit,h₀] using hz
  · rw [h₁]
    simpa [bit,h₁] using ho

theorem one (h : Sync 1 4 c (block 1 4 0)) (hf : Follows 1 4 a f)
    (hn : a+c+753 ≤ n) : bit 1 f n = bit 1 G n :=
  one_tight h hf (by omega)

theorem full (h : Sync 1 4 c (block 1 4 0)) (hf : Follows 1 4 a f)
    (hn : a+(c+813) ≤ n) : f n = G n :=
  full_tight h hf (Nat.le_trans (Nat.add_le_add (Nat.le_refl a)
    (Nat.add_le_add (Nat.le_refl c) (show 493 ≤ 813 by decide))) hn)

end Transfer.Delay

/-- The full bound of the first starred game exceeds its zero-layer
bound by at most a fixed additive constant. -/
theorem bound_of_zero14_tight (h : Sync 1 4 c (block 1 4 0)) : PaperBound 1 4 (c+493) := by
  refine ⟨by omega, ?_⟩
  intro a f g hf hg n hn _
  exact (Transfer.Delay.full_tight h hf.1 hn).trans (Transfer.Delay.full_tight h hg.1 hn).symm

theorem bound_of_zero14_add (h : Sync 1 4 c (block 1 4 0)) : PaperBound 1 4 (c+813) := by
  refine ⟨by omega, ?_⟩
  intro a f g hf hg n hn _
  exact (Transfer.Delay.full h hf.1 hn).trans (Transfer.Delay.full h hg.1 hn).symm

end IMark.Long.Rank
