import IMark.Research.FloorGuesses
import IMark.Research.Floor14Book

/-!
# A lower bound on every interval in the first starred game
-/

namespace IMark.Long.Floor14

open Density

theorem separation : Floor.Separation 1 4 score grade seed :=
  Floor.Monitor.separation_of_check ready Local.impossible

theorem profile : Floor.Profile 1 4 score := separation.profile

theorem step (j : Nat) (hj : 2 ≤ j) :
    108+score (72*j) ≤ 5*count 1 4 (72*j) 72+score (72*j+72) :=
  profile.step j hj

/-- In any N consecutive heaps the number of zeros is at least
(3N−144)/10, with no convergence or divisibility hypothesis. -/
theorem lower (a N : Nat) : 3*N ≤ 10*count 1 4 a N + 144 := profile.lower a N

/-- A uniform settling bound c forces a strict lower density gap.
One may take L = (c+71)/72. -/
theorem strict {c L : Nat} (hc : PaperBound 1 4 c) (hL : c ≤ 72*L) (a N : Nat) :
    6*N + (N-144)/(72*L) ≤ 20*count 1 4 a N + 615 :=
  separation.strict hc hL a N

theorem sharp_iff : Floor.Sharp 1 4 ↔
    ∀ L, 0 < L → ∃ j, 2 ≤ j ∧ Floor.Tight 1 4 score grade j L :=
  separation.sharp_iff

theorem no_uniform (hs : Floor.Sharp 1 4) : ¬ ∃ c, PaperBound 1 4 c :=
  separation.no_uniform hs

/-- The two density bounds for predictions need no legality constraint
on the values supplied at the start. -/
theorem guess_bounds {b a : Nat} {p : Nat → Nat} (hp : Follows 1 4 b p)
    (ha : b ≤ a) (N : Nat) :
    3*N ≤ 10*Floor.zeros p a N + 876 ∧ 5*Floor.zeros p a N ≤ 2*N+15 :=
  ⟨Floor.Monitor.guess_lower ready Local.impossible hp ha N,
    by simpa using Floor.guess_upper profile.row hp ha N⟩

theorem guess_strict {b a c L : Nat} {p : Nat → Nat} (hp : Follows 1 4 b p)
    (ha : b ≤ a) (hc : PaperBound 1 4 c) (hL : c ≤ 72*L) (N : Nat) :
    6*N + (N-215)/(72*L) ≤ 20*Floor.zeros p a N + 1755 :=
  Floor.Monitor.guess_strict ready Local.impossible hp ha hc hL N

end IMark.Long.Floor14
