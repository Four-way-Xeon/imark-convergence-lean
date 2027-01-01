import IMark.Research.RayCluster
import IMark.Research.RayHundred14
import IMark.Research.RayHundred23

/-!
# A hundred disjoint ternary rays per starred game on the sparse branch

The two prefix bounds are unconditional. Their additive constants
are existential. The exact moving-interval identities below apply
only if pointwise convergence fails.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density Direction

variable {p : Nat}

theorem minimum14 (h : Linear 1 4 p) : ∃ r, 100 ≤ r ∧ p = 10*r :=
  slope14 (k := 100) hundred14 h

theorem minimum23 (h : Linear 2 3 p) : ∃ r, 300 ≤ r ∧ p = 5*r :=
  slope23 (k := 100) hundred23 h

theorem prefix1000 :
    ∃ C : Nat, ∀ j N : Nat, 3^j ≤ N → 1000*j + 5*count 1 4 0 N ≤ 2*N+7+C :=
  Direction.lower14 (k := 100) hundred14

theorem prefix1500 :
    ∃ C : Nat, ∀ j N : Nat, 3^j ≤ N → 1500*j + 5*count 2 3 0 N ≤ 2*N+7+C :=
  Direction.lower23 (k := 100) hundred23

theorem interval14 (h : ¬ Pointwise 1 4) :
    ∃ r N : Nat, 100 ≤ r ∧ ∀ n, N ≤ n → count 1 4 (5*n-1) (10*n) + 2*r = 4*n := by
  obtain ⟨b,hb⟩ := Phase14.Tail.failure_iff.mp h
  exact ⟨_,2*b,seeds14 (k := 100) hundred14 hb,fun _ hn => hb.exact hn⟩

theorem interval23 (h : ¬ Pointwise 2 3) :
    ∃ r N : Nat, 300 ≤ r ∧ ∀ n, N ≤ n → count 2 3 (120*n-6) (240*n) + r = 96*n := by
  obtain ⟨b,hb⟩ := Phase23.failure_iff_rays.mp h
  exact ⟨_,4*b,loss23 (k := 100) hundred23 hb,fun _ hn => RayCounts.exact_count hb hn⟩

end IMark.Long.OutcomeLoss
