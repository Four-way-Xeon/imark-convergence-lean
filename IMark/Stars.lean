import IMark.Research.Dictionaries
import IMark.Research.LinearStop
import IMark.Research.Later14
import IMark.Research.Later23
import IMark.Research.ComplexitySegments

/-!
# The two starred games of Table 1

Each theorem below refers to the original arbitrary-start, legal-seed
game with division by 2 and by 3. The first two are necessary bounds
from early examples. See `IMark.Extremes` for larger exact full times.
The equivalences preserve the question of existence. In particular, the
bounded-gap condition is a statement about an infinite word.
-/

namespace IMark.Long.Stars

open Rank

variable {u v a b c p : Nat}

theorem lower14 (h : PaperBound 1 4 c) : 1271751 ≤ c := Sparse.lower14 c h
theorem lower23 (h : PaperBound 2 3 c) : 1146440 ≤ c := Sparse.lower23 c h

/-- The last bit is preserved up to the final possible disagreement,
then the entire zero history is independent of the initial guesses. -/
theorem exact_times :
    Sparse.Profile 1 4 492988955489610 1271751 ∧
    Sparse.Profile 2 3 3837374544 1146440 :=
  ⟨Sparse.profile14, Sparse.profile23⟩

/-- A single legal seed and only the distinction between zero and
positive values suffice in each game. -/
theorem one_guess (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
    ∃ k, ∀ a n, a+k ≤ n → (guess u v a 0 n = 0 ↔ value u v n = 0) :=
  bound_iff_guess g

/-- For each fixed c there is no loss in using the all-zero guess
alone to test synchronization of the zero layer. -/
theorem exact_zero_test (g : Star u v) :
    Sync u v c (block u v 0) ↔ ZeroGuess u v c :=
  Sparse.sync_iff_guess g

theorem from_guess14 (h : ZeroGuess 1 4 c) : PaperBound 1 4 (c+493) :=
  bound_of_zero14_tight ((exact_zero_test (Or.inl ⟨rfl,rfl⟩)).mpr h)

theorem from_guess23 (h : ZeroGuess 2 3 c) : PaperBound 2 3 (2*c+685) :=
  bound_of_zero23 ((exact_zero_test (Or.inr ⟨rfl,rfl⟩)).mpr h)

/-- Uniform convergence is equivalent to bounded waiting times for
a short zero reset. The window starts after the seed. -/
theorem uniform (g : Star u v) :
    (∃ c, PaperBound u v c) ↔
      ∃ r, ∀ a, ∃ b, a ≤ b ∧ b ≤ a+r ∧
        resets u v (letters (block u v 0) v b (width u)) = true := by
  simp only [resets_iff g]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bound_iff_gaps14
  · exact bound_iff_gaps23

/-- Allowing the settling time to depend on the start and guesses
amounts to requiring arbitrarily late resets. -/
theorem pointwise (g : Star u v) :
    (∀ a f, Legal u v a f → ∃ t, ∀ n, t ≤ n → f n = value u v n) ↔
      ∀ a, ∃ b, a ≤ b ∧
        resets u v (letters (block u v 0) v b (width u)) = true := by
  simp only [resets_iff g]
  exact (pointwise_iff_each g).symm.trans (pointwise_iff_late g)

/-- A second characterization. The condition involves only the true
outcome on multiples of 5. The convergence time here may depend on a. -/
theorem five_multiples (g : Star u v) :
    (∀ a f, Legal u v a f → ∃ t, ∀ n, t ≤ n → f n = value u v n) ↔
      ∀ N, ∃ m, N ≤ m ∧ 5 ∣ m ∧ value u v m = 0 :=
  (pointwise_iff_each g).symm.trans (pointwise_iff_five g)

/-- Neither win/loss sequence is ultimately periodic. -/
theorem aperiodic (g : Star u v) (a p : Nat) (hp : 0 < p) :
    ¬ ∀ m, a ≤ m → (value u v m = 0 ↔ value u v (m+p) = 0) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Later14.aperiodic a p hp
  · exact Later23.aperiodic a p hp

theorem repetition (g : Star u v) (hp : 0 < p) (h : Matching.Segment u v a b p) :
    b < 3*a+7*p+12 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Later14.repetition hp h
  · exact Later23.repetition hp h

/-- At least L+1 different length-L outcome words start between s
and 3s+7L+12, with no uniform convergence assumption. -/
theorem diverse (g : Star u v) (s L : Nat) :
    MultipleDensity.Diverse (fun i => value u v (s+i) = 0) L (2*s+7*L+12) := by
  apply MultipleDensity.finite_morse_hedlund (by omega)
  intro a p hp ha h
  have he : Matching.Segment u v (s+a) (3*s+7*L+12) p := by
    intro n hn hn'
    have ht := h (n-s) (by omega) (by omega)
    dsimp only at ht
    rwa [show s+(n-s) = n by omega, show s+(n-s+p) = n+p by omega] at ht
  have := repetition g hp he
  omega

end IMark.Long.Stars
