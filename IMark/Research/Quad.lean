import IMark.Research.QuadTransport
import IMark.Research.QuadBook14
import IMark.Research.QuadBook23

/-!
# Four occurrences force a thirty-periodic interior

This combines the transport lemmas with both kernel-checked
resolution proofs. All assertions are about actual outcomes.
-/

namespace IMark.Long.Quad

open Matching Density

variable {u v a b p n : Nat} {x : Nat → Nat}

theorem certified (g : Row u v) : Certified u v := by
  intro w
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact impossible14 w.satisfies
  exact impossible23 w.satisfies

/-- The four occurrences need not belong to an arithmetic progression. -/
theorem four (g : Row u v)
    (large : ∀ s, s < 4 → 33110 ≤ x s)
    (align : ∀ s, s < 4 → x s % 36 = (x 0+6*s)%36)
    (same : ∀ s, s < 4 → ∀ i, i ≤ n →
      (value u v (x 0+i) = 0 ↔ value u v (x s+i) = 0)) :
    Segment u v (x 0+189) (x 0+n-120) 30 :=
  (certified g).four g large align same

theorem thirty (g : Row u v)
    (h : Segment u v a b p) (hp : p%36 = 6 ∨ p%36 = 30)
    (long : max a 33110 + 4*p+338 ≤ b) : Segment u v a b 30 :=
  (certified g).thirty g h hp long

end IMark.Long.Quad
