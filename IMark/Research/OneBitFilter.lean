import IMark.Research.OneBitIntervals

/-!
# A factorization of late one-bit errors

Fix any two outcome traces which still differ at some time after
the rank has dropped to two. For every later test delay (at least 36)
the disagreement of the tested pair is the conjunction of two bits.
The first says whether the pair differed in a fixed early window at
this restart. The second says whether the reference traces differ at
the queried heap. The reference time can precede or follow the query.
-/

namespace IMark.Long.OneBit

open Rank

variable {u v a b d n j k : Nat} {p q r t B : Nat → Bool} {z : Kind}

/-- The early window is the same for both games, including the
fourth sample when only three are needed to continue the history. -/
def Detects (z : Kind) (u v a : Nat) : Prop :=
  ∃ i, i < 4 ∧ ¬ Pass z u v a (36+i)

theorem reference (g : Star u v) (hp : Tracks u v (a+1) B p)
    (hq : Tracks u v (a+1) B q) (hr : Tracks u v (a+1) B r)
    (ht : Tracks u v (a+1) B t) (h : TwoTracks u v B 35)
    (hn : a+36 ≤ n) (diff : p n ≠ q n) (hd : 36 ≤ d) :
    r (a+d) ≠ t (a+d) ↔
      (∃ i, i < 4 ∧ r (a+(36+i)) ≠ t (a+(36+i))) ∧ p (a+d) ≠ q (a+d) := by
  constructor
  · intro bad
    constructor
    · apply Classical.byContradiction
      intro no
      have atEarly (i : Nat) (hi : i < 4) : r (a+36+i) = t (a+36+i) := by
        rw [Nat.add_assoc]
        exact Classical.byContradiction fun ne => no ⟨i,hi,ne⟩
      have zero := atEarly 0 (by decide)
      simp only [Nat.add_zero] at zero
      apply bad
      apply same_of_frame g hr ht (show a+1 ≤ a+36 by omega)
        (show a+36 ≤ a+d by omega) _ _ (Nat.le_refl _)
      rw [frame,frame,zero,atEarly 1 (by decide),atEarly 2 (by decide),
        atEarly 3 (by decide)]
    · intro eq
      exact diff (read_two h hr ht hp hq (by omega) (by omega) bad eq)
  rintro ⟨⟨i,_,ne⟩,off⟩ eq
  exact ne (read_two h hp hq hr ht (by omega) (by omega) off eq)

/-- All three comparison modes admit the same factorization. -/
theorem factor (g : Star u v) (hp : Tracks u v b (gates u v) p)
    (hq : Tracks u v b (gates u v) q) (hb : b ≤ a+1)
    (hn : a+36 ≤ n) (diff : p n ≠ q n) (hd : 36 ≤ d) :
    ¬ Pass z u v a d ↔ Detects z u v a ∧ p (a+d) ≠ q (a+d) := by
  have ht : Tracks u v (a+1) (gates u v) (other z u v a) := by
    cases z with
    | truth => exact zero_tracks (real_follows g.pos.1 g.pos.2 (a+1))
    | ones => exact (fromBits_tracks g (gates u v) a 0).restrict (Nat.le_succ _)
    | next => exact fromBits_tracks g (gates u v) (a+1) _
  exact reference g (hp.restrict hb) (hq.restrict hb)
    ((fromBits_tracks g (gates u v) a (2^v-1)).restrict (Nat.le_succ _))
    ht (rank g) hn diff hd

end IMark.Long.OneBit
