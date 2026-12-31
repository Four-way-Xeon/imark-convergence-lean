import IMark.Research.Stop
import IMark.Research.RankLiftFast

/-!
# Linear-time horizon for the fixed-start question

The criterion compares one bit at a heap linear in the starting heap.
The constants are worst-case proof bounds. The term "linear" refers to
the heap index and makes no claim about run time or bit complexity.
-/

namespace IMark.Long.Stars

open Rank

variable {u v a c m n : Nat} {f : Nat → Nat}

def begin (u a : Nat) := Phase.fastBeginAt (origin u a)

set_option maxRecDepth 4000 in
theorem fast_guard (g : Star u v) (a : Nat) : Guard u v a (begin u a) := by
  apply guard_of_band g
  intro f hf hs n hn hi hd
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have rules := Phase14.local_band_short (M := horizon 1 (begin 1 a)+40) hf
      (fun m hm ht => hs m hm (by omega))
    exact rules.no_five_fast (Or.inr ⟨rfl,rfl,rfl⟩)
      (fun i => by simp [Phase14.Pair, Lift.zeroAt]) _ hn (by omega) hd
  · have rules := Lift.band52 (M := horizon 2 (begin 2 a)+40) hf
      (fun m hm ht => hs m hm (by omega))
    exact rules.no_five_fast (Or.inl ⟨rfl,rfl,rfl⟩)
      (fun i => by simp [Lift.Pair, Lift.zeroAt, Nat.reduceSub]) _ hn (by omega) hd

/-- Absolute heap index, not an offset. -/
def limit (u a : Nat) := time u a (begin u a)

theorem limit14 (a : Nat) : limit 1 a = 2754990144 * a + 275548619849 := by
  simp only [limit, time, begin, horizon, origin, Phase.fastBeginAt_eq, ↓reduceIte]
  omega

theorem limit23 (a : Nat) : limit 2 a = 17006112 * a + 1711635253 := by
  simp only [limit, time, begin, horizon, origin, Phase.fastBeginAt_eq,
    show ¬ 2 = 1 by decide, ↓reduceIte]
  omega

def decisionHeap (u a : Nat) := 5*((limit u a + 4)/5)

theorem decisionHeap_range (u a : Nat) :
    limit u a ≤ decisionHeap u a ∧ decisionHeap u a ≤ limit u a+4 ∧
      5 ∣ decisionHeap u a := by
  unfold decisionHeap
  omega

/-- The zero bit at one explicit heap decides eventual correctness of the
zero bit for this play. Neither kind of convergence is assumed. -/
theorem test_one_heap (g : Star u v) (hf : Follows u v a f) :
    Settles u v f ↔ (f (decisionHeap u a) = 0 ↔ value u v (decisionHeap u a) = 0) :=
  single_test g (fast_guard g a) hf (decisionHeap_range u a).1
    (decisionHeap_range u a).2.2

theorem permanent_if_wrong (g : Star u v) (hf : Follows u v a f)
    (he : ¬(f (decisionHeap u a) = 0 ↔ value u v (decisionHeap u a) = 0))
    (hm : limit u a ≤ m) (hd : 5 ∣ m) : f m = 0 ∧ value u v m ≠ 0 := by
  apply persistent g (fast_guard g a) hf (decisionHeap_range u a).1 _ m hm hd
  intro e
  apply he
  simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp e

theorem test_all_seeds (g : Star u v) :
    (∃ c, Sparse.LocalBound u v a c) ↔ Sparse.LocalBound u v a (limit u a-a) :=
  local_cutoff g (fast_guard g a)

theorem test_all_bits (g : Star u v) (ha : v ≤ a) :
    (∃ c, Sparse.LocalBound u v a c) ↔
      resets u v (letters (block u v 0) v a (limit u a-a)) = true :=
  local_reset g ha (fast_guard g a)

/-- Apply the single-layer estimate twice, with a fixed separation. -/
def finish (u v a : Nat) := limit u (limit u (a+v)+555)+675

theorem finish_of_pointwise (g : Star u v) (h : Pointwise u v)
    (hf : Follows u v a f) (hn : finish u v a ≤ n) : f n = value u v n :=
  full_time g h (Nat.le_add_left v a) (fast_guard g (a+v)) (Nat.le_refl _)
    (fast_guard g _) (fun i hi => hf i (by omega)) hn

theorem finish14 (a : Nat) :
    finish 1 4 a = 7589970693537140736 * (a+4) + 759133733681365918700 := by
  rw [finish, limit14, limit14]
  omega

theorem finish23 (a : Nat) :
    finish 2 3 a = 289207845356544 * (a+3) + 29108271965694424 := by
  rw [finish, limit23, limit23]
  omega

/-- Thus pointwise convergence already entails a common linear rate.
A uniform convergence time would have no dependence on a. -/
theorem pointwise_iff_linear (g : Star u v) :
    Pointwise u v ↔ ∃ C : Nat, ∀ a f, Follows u v a f →
      ∀ n, C*(a+1) ≤ n → f n = value u v n := by
  constructor
  · intro h
    refine ⟨10^21, ?_⟩
    intro a f hf n hn
    apply finish_of_pointwise g h hf
    rw [show (10:Nat)^21 = 1000000000000000000000 by decide] at hn
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [finish14]; omega
    · rw [finish23]; omega
  · rintro ⟨C,h⟩ a
    exact ⟨_,h a⟩

end IMark.Long.Stars
