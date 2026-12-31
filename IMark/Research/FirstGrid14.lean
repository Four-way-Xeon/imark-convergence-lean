import IMark.Research.FirstGridDensity
import IMark.Research.FirstGridLocal14

/-!
# Projected starts in the first game

Each quotient row uses one fixed residue class. The specified residue r
refers to the projected point d·n on the original scale.
-/

namespace IMark.Long.FirstGrid14

abbrev divisors := FirstGrid.divisors
abbrev phase := FirstGrid.phase
abbrev StartAt := FirstGrid.StartAt 1 4
abbrev ProjectedAt := FirstGrid.ProjectedAt 1 4
abbrev Start := FirstGrid.Start 1 4
abbrev Projected := FirstGrid.Projected 1 4
abbrev span := FirstGrid.span

theorem mixed_at {c A B : Nat} (r : Nat) (hc : PaperBound 1 4 c) (hw : A+54*(c+1000) ≤ B) :
    ∃ d, d ∈ divisors ∧ ¬ DenseAt r A B d ∧ ¬ DryAt r A B d :=
  FirstGrid.mixed_at rules r hc hw

theorem mixed {c A B : Nat} (hc : PaperBound 1 4 c) (hw : A+54*(c+1000) ≤ B) :
    ∃ d, d ∈ divisors ∧ ¬ Dense A B d ∧ ¬ Dry A B d := mixed_at 0 hc hw

theorem divisor_range {d : Nat} (h : d ∈ divisors) : 1 ≤ d ∧ d ≤ 162 :=
  FirstGrid.divisor_range h

theorem projected_gap_at {c : Nat} (hc : PaperBound 1 4 c) (A r : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ ProjectedAt r t :=
  FirstGrid.projected_gap_at rules hc A r

theorem projected_gap {c : Nat} (hc : PaperBound 1 4 c) (A : Nat) :
    ∃ t, A ≤ t ∧ t ≤ A+span c ∧ Projected t :=
  FirstGrid.projected_gap rules hc A

theorem refute (A c : Nat)
    (h : ∀ d ∈ divisors, ∀ n, A ≤ d*n → d*n ≤ A+span c → ¬ Start n) :
    ¬ PaperBound 1 4 c := FirstGrid.refute rules A c h

theorem no_bound (h : ∀ L, ∃ A, ∀ d ∈ divisors, ∀ n,
    A ≤ d*n → d*n ≤ A+L → ¬ Start n) : ¬ ∃ c, PaperBound 1 4 c :=
  FirstGrid.no_bound rules h

open IMark.Ternary

theorem count_lower {c : Nat} (hc : PaperBound 1 4 c) (N : Nat) :
    N/(span c+1) ≤ 20*tally Start N := FirstGrid.count_lower rules hc N

theorem density {c : Nat} (hc : PaperBound 1 4 c) : LowerDensity Start :=
  FirstGrid.density rules hc

theorem no_bound_of_sparse (h : ¬ LowerDensity Start) : ¬ ∃ c, PaperBound 1 4 c :=
  FirstGrid.no_bound_of_sparse rules h

end IMark.Long.FirstGrid14
