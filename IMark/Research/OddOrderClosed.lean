import IMark.Research.OddOrderTail

/-!
# A certificate for permanent zero and nonzero classes

The sets H and L may be unions of residue classes, with individual
starting thresholds. H predicts a true zero. Its previous term is
another zero and its third is in L if that third is divisible by
three. L predicts a nonzero. Its previous term is nonzero and a
true zero in H prevents the pair of halves from setting it to zero.
All smaller indices, including those below each threshold, are
handled by an ordinary finite prefix.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B t n : Nat} {H L : Nat → Prop}

structure Closed (x y t : Nat) (H L : Nat → Prop) : Prop where
  high : ∀ n, t ≤ n → H n → n%6=3 ∧ H (n-(x+y)) ∧ (3 ∣ n/3 → L (n/3))
  low : ∀ n, t ≤ n → L n → n%6=3 ∧ L (n-(x+y)) ∧
    (2 ∣ (n-x)/2 → H ((n-x)/2-x) ∨ H ((n-y)/2-y))

def Labels (A x y : Nat) (H L : Nat → Prop) (n : Nat) : Prop :=
  (H n → Z A x y n) ∧ (L n → ¬Z A x y n)

theorem Pair.no_unit (g : Pair A x y j) (p : Prior A x y B)
    (large : B ≤ n) (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) : ¬ Z A x y n := by
  have pos := Nat.mul_pos g.size (show 0 < n by omega)
  have div := Nat.dvd_mul_right_of_dvd g.third n
  have d := p n large unit
  intro z
  exact quotient_ne (.inr rfl) (by omega)
    (by unfold Z at z; rwa [show 3*(A*n/3) = A*n by omega]) (d.mpr odd)

theorem Closed.sound (c : Closed x y t H L) (g : Pair A x y j) (p : Prior A x y B)
    (size : 3*B+3*y ≤ t) (base : ∀ n, n < t → Labels A x y H L n) :
    ∀ n, Labels A x y H L n := by
  have := g.facts
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n<t
    · exact base n e
    have old : Labels A x y H L (n-(x+y)) := ih _ (by omega)
    constructor
    · intro hit
      have ⟨row,prev,third⟩ := c.high _ (by omega) hit
      apply (g.true_row p (by omega) row).mpr
      refine ⟨?_,.inl (old.1 prev)⟩
      by_cases d : 3 ∣ n/3
      · exact (ih _ (by omega)).2 (third d)
      exact g.no_unit p (by omega) (by omega) d
    intro hit z
    have ⟨row,prev,half⟩ := c.low _ (by omega) hit
    have h : Jump A x y n := ((g.true_row p (by omega) row).mp z).2.resolve_left (old.2 prev)
    by_cases d : 2 ∣ (n-x)/2
    · rcases half d with left|right
      · have a : Z A x y ((n-x)/2-x) := (ih _ (by omega)).1 left
        have bad := sub_u_ne g.same.pos
          (Nat.mul_le_mul_left A (show x ≤ (n-x)/2 by omega)) h.1
        unfold Z at a
        rw [Nat.mul_sub_left_distrib] at a
        exact bad a
      have b : Z A x y ((n-y)/2-y) := (ih _ (by omega)).1 right
      have bad := sub_v_ne (Nat.lt_trans g.same.pos g.same.lt)
        (Nat.mul_le_mul_left A (show y ≤ (n-y)/2 by omega)) h.2
      unfold Z at b
      rw [Nat.mul_sub_left_distrib] at b
      exact bad b
    exact g.no_unit p (by omega) d (by omega) h.1

end IMark.Long.OddOrder
