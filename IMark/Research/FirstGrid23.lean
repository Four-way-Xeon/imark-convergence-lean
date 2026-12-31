import IMark.Research.FirstGridGap
import IMark.Research.FirstGridTriangle23

/-!
# Projected starts in the second game

Each quotient row uses one fixed residue class. The specified residue r
refers to the projected point d·n on the original scale.
-/

namespace IMark.Long.FirstGrid23

abbrev StartAt := FirstGrid.StartAt 2 3
abbrev ProjectedAt := FirstGrid.ProjectedAt 2 3
abbrev Start := FirstGrid.Start 2 3
abbrev Projected := FirstGrid.Projected 2 3
abbrev span := FirstGrid.span

theorem divisor_range {d : Nat} (h : d ∈ divisors) : 1 ≤ d ∧ d ≤ 162 :=
  FirstGrid.divisor_range h

theorem projected_gap_at {c : Nat} (hc : PaperBound 2 3 c) (A r : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ ProjectedAt r t :=
  FirstGrid.projected_gap_at rules hc A r

theorem projected_gap {c : Nat} (hc : PaperBound 2 3 c) (A : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ Projected t :=
  FirstGrid.projected_gap rules hc A

theorem refute (A c : Nat)
    (h : ∀ d ∈ divisors, ∀ n, A ≤ d*n → d*n ≤ A+span c → ¬ Start n) :
    ¬ PaperBound 2 3 c := FirstGrid.refute rules A c h

theorem no_bound (h : ∀ L, ∃ A, ∀ d ∈ divisors, ∀ n,
    A ≤ d*n → d*n ≤ A+L → ¬ Start n) : ¬ ∃ c, PaperBound 2 3 c :=
  FirstGrid.no_bound rules h

end IMark.Long.FirstGrid23
