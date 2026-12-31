import IMark.Research.FirstGridDensity
import IMark.Research.FirstGrid23

/-!
# A finite-prefix lower bound for starts in the second game
-/

namespace IMark.Long.FirstGrid23

open IMark.Ternary

theorem count_lower {c : Nat} (hc : PaperBound 2 3 c) (N : Nat) :
    N/(span c+1) ≤ 20*tally Start N := FirstGrid.count_lower rules hc N

theorem density {c : Nat} (hc : PaperBound 2 3 c) : LowerDensity Start :=
  FirstGrid.density rules hc

theorem no_bound_of_sparse (h : ¬ LowerDensity Start) : ¬ ∃ c, PaperBound 2 3 c :=
  FirstGrid.no_bound_of_sparse rules h

end IMark.Long.FirstGrid23
