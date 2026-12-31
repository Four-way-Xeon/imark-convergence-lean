import IMark.Research.SplitCountCore
import IMark.Research.ResetWord
import IMark.Research.SparseBirth

/-!
# Following one late disagreement through successive restart positions

A bit in a mask means a guessed zero value. At a test heap where two
old trajectories disagree, their bits distinguish the two possible
tails after the rank bound. Thus, if two newly started predictions
agree at that heap, their late observations also agree.
-/

namespace IMark.Long.OneBit

open Rank

variable {u v a b n m d w k : Nat} {p q r t B : Nat → Bool}

inductive Kind where
  | truth
  | ones
  | next
  deriving DecidableEq

abbrev trueBit (u v : Nat) := bit 0 (value u v)
abbrev gates (u v : Nat) := block u v 0
abbrev run (u v a k : Nat) := fromBits u v a (gates u v) k

/-- Predict from all-zero initial *values*. -/
def predicted (u v a : Nat) := run u v a (2^v-1)

def other (z : Kind) (u v a : Nat) : Nat → Bool :=
  match z with
  | .truth => trueBit u v
  | .ones => run u v a 0
  | .next => predicted u v (a+1)

/-- Read just the outcome at the indicated offset from the start.
Both predictions in the last variant are queried at the same heap. -/
def Pass (z : Kind) (u v a d : Nat) : Prop :=
  predicted u v a (a+d) = other z u v a (a+d)

/-- The answer of the guess from mask k at a fixed late heap m,
relative to the true bit. -/
def pickBit (u v a m k : Nat) := run u v a k m != trueBit u v m

theorem predict_zero (g : Star u v) (h : a ≤ n) :
    predicted u v a n = bit 0 (guess u v a 0) n := by
  refine same_of_frame g (fromBits_tracks g (gates u v) a (2^v-1))
    (zero_tracks (guess_zero_legal g a).1) (Nat.le_refl _) h ?_ n (Nat.le_refl _)
  rw [fromBits_frame g (Nat.sub_lt (Nat.two_pow_pos _) (by decide)),zero_guess_frame g]

theorem predict_one (g : Star u v) (h : a ≤ n) :
    run u v a 0 n = bit 0 (guess u v a 1) n := by
  have hp : Tracks u v a (gates u v) (bit 0 (guess u v a 1)) := by
    apply zero_tracks
    intro i hi
    rw [guess,ite_eq_left ⟨g.pos.1,g.pos.2,hi⟩]
  refine same_of_frame g (fromBits_tracks g (gates u v) a 0) hp (Nat.le_refl _) h ?_ n (Nat.le_refl _)
  rw [fromBits_frame g (Nat.two_pow_pos _)]
  have e (i : Nat) (hi : i < v) : bit 0 (guess u v a 1) (a+i) = false := by
    rw [bit,guess,ite_eq_right (by omega)]
    rfl
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e₀ := e 0 (by decide)
    simp only [Nat.add_zero] at e₀
    rw [frame,ite_eq_left rfl,e₀,e 1 (by decide),e 2 (by decide),e 3 (by decide)]
    rfl
  have e₀ := e 0 (by decide)
  simp only [Nat.add_zero] at e₀
  rw [frame,ite_eq_right (by decide : ¬2 = 1),e₀,e 1 (by decide),e 2 (by decide)]
  rfl

theorem of_mask (g : Star u v) (hp : Tracks u v a (gates u v) p) (h : a ≤ m) :
    run u v a (frame u p a) m = p m :=
  same_of_frame g (fromBits_tracks g (gates u v) a _) hp (Nat.le_refl _) h
    (fromBits_frame g (frame_lt g _ _)) m (Nat.le_refl _)

theorem read_truth (g : Star u v) (h : a ≤ m) :
    pickBit u v a m (frame u (trueBit u v) a) = false := by
  rw [pickBit,of_mask g (zero_tracks (real_follows g.pos.1 g.pos.2 a)) h]
  simp

theorem live (g : Star u v) (hp : Tracks u v a (gates u v) p) (h : a ≤ m)
    (bad : p m ≠ trueBit u v m) :
    ∃ k, k < 2^v ∧ pickBit u v a m k = true := by
  refine ⟨frame u p a,frame_lt g _ _,?_⟩
  rw [pickBit,of_mask g hp h,bne_iff_ne]
  exact bad

theorem move (g : Star u v) (hk : k < 2^v) (h : a+1 ≤ m) :
    pickBit u v a m k = pickBit u v (a+1) m (step u v (gates u v (a+v)) k) := by
  have hp := fromBits_tracks g (gates u v) a k
  have step_eq := hp.slide g (Nat.le_refl _)
  rw [fromBits_frame g hk] at step_eq
  rw [pickBit,pickBit,← step_eq,of_mask g (hp.restrict (Nat.le_succ a)) h]

theorem rank (g : Star u v) : TwoTracks u v (gates u v) 35 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact twoTracks14
  intro a p q t hp hq ht
  rcases twoTracks23 a p q t hp hq ht with e|e|e
  · exact .inl (fun i hi => e i (by omega))
  · exact .inr (.inl (fun i hi => e i (by omega)))
  exact .inr (.inr (fun i hi => e i (by omega)))

/-- A single disagreement separates the two tails at every restart
where the rank estimate applies. -/
theorem read_two (h : TwoTracks u v B w)
    (hp : Tracks u v a B p) (hq : Tracks u v a B q)
    (hr : Tracks u v a B r) (ht : Tracks u v a B t)
    (hn : a+w ≤ n) (hm : a+w ≤ m)
    (split : p n ≠ q n) (same : r n = t n) : r m = t m := by
  rcases h a p q r hp hq hr with e|e|e <;> rcases h a p q t hp hq ht with f|f|f
  all_goals first
    | exact False.elim (split (e n hn))
    | exact False.elim (split (f n hn))
    | exact (e m hm).symm.trans (f m hm)
    | exact False.elim (split ((e n hn).trans (same.trans (f n hn).symm)))
    | exact False.elim (split ((f n hn).trans (same.symm.trans (e n hn).symm)))

theorem Pass.transmit {z : Kind} (pass : Pass z u v a d)
    (g : Star u v) (hd : 36 ≤ d) (hm : a+d ≤ m)
    (hp : Tracks u v a (gates u v) p) (hq : Tracks u v a (gates u v) q)
    (split : p (a+d) ≠ q (a+d)) :
    predicted u v a m = other z u v a m := by
  have ht : Tracks u v (a+1) (gates u v) (other z u v a) := by
    cases z with
    | truth => exact zero_tracks (real_follows g.pos.1 g.pos.2 (a+1))
    | ones => exact (fromBits_tracks g (gates u v) a 0).restrict (Nat.le_succ _)
    | next => exact fromBits_tracks g (gates u v) (a+1) _
  exact read_two (rank g) (hp.restrict (Nat.le_succ _)) (hq.restrict (Nat.le_succ _))
    ((fromBits_tracks g (gates u v) a (2^v-1)).restrict (Nat.le_succ _))
    ht (by omega) (by omega) split pass

end IMark.Long.OneBit
