import IMark.Research.OddOrderResidues

/-!
# All classes at once

When every row in an interval is high, every even nonmultiple
of three in the interior of its double is zero. At four times
the original scale, a cell in the active parity of the odd row
therefore has a jump and can fail to be zero only if its third
is zero. This extra observation covers steps equal modulo eight.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B h K n r l u p : Nat}

def All (A x y h K l u : Nat) (q : Prop) := ∀ r, Zone A x y h K l u r q

namespace Pair

theorem avoids (g : Pair A x y j) (pick : p=x ∨ p=y)
    (le : p ≤ n) (z : Z A x y n) : ¬Z A x y (n-p) := by
  have l := Nat.mul_le_mul_left A le
  unfold Z at *
  rw [Nat.mul_sub_left_distrib]
  rcases pick with rfl|rfl
  · exact sub_u_ne g.same.pos l z
  exact sub_v_ne (Nat.lt_trans g.same.pos g.same.lt) l z

theorem no_half (g : Pair A x y j) (pos : 0<n) (even : 2 ∣ n)
    (z : Z A x y n) : ¬Z A x y (n/2) := by
  have eq : 2*(A*(n/2))=A*n := by rw [Nat.mul_left_comm,show 2*(n/2)=n by omega]
  exact quotient_ne (.inl rfl) (Nat.mul_pos g.size (by omega))
    (by rw [eq];exact z)

end Pair

namespace Bound
variable (b : Bound A x y j B h K)
include b

theorem triple_all (big : Large B x y K l u) (low : All A x y h K l u False) :
    All A x y h K (3*l) (3*u) True := by
  intro _ n near row _
  exact b.triple big (low (n/3)) n near row (by rw [show 3*(n/3)=n by omega])

theorem double_all (big : Large B x y K l u) (high : All A x y h K l u True) :
    All A x y h K (2*l) (2*u) False := by
  intro _ n near row _
  have := b.pair.facts
  have : 2*((n-x)/2-x)+3*x=n := by unfold Near at near; unfold Large at big;omega
  exact b.double big (high ((n-x)/2-x)) (.inl rfl) n near row (by rw [this])

private theorem half_missing (big : Large B x y K l u) (high : All A x y h K l u True)
    (left : 2*l+y ≤ n+pad x y K) (right : n ≤ 2*u+pad x y K)
    (even : 2 ∣ n) (unit : ¬3 ∣ n) : ¬Z A x y (n/2) := by
  have := b.pair.facts
  unfold Large pad at big
  unfold pad at left right
  by_cases d : 2 ∣ n/2
  · have pick : ∃ p, (p=x ∨ p=y) ∧ 3 ∣ n/2-p := by
      have tri (a c d : Nat) (ua : ¬3 ∣ a) (uc : ¬3 ∣ c) (ud : ¬3 ∣ d)
          (sep : c%3 ≠ d%3) : a%3=c%3 ∨ a%3=d%3 := by omega
      have e := tri (n/2) x y (by omega) (by omega) (by omega) (by omega)
      rcases e with e|e
      · exact ⟨x,.inl rfl,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)⟩
      exact ⟨y,.inr rfl,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)⟩
    obtain ⟨p,hp,e⟩ := pick
    intro z
    exact b.pair.avoids hp (by omega) z
      ((high _ (n/2-p) (by unfold Near pad;omega) (by omega) rfl).mpr trivial)
  exact b.pair.no_unit b.prior (by omega) d (by omega)

theorem middle (big : Large B x y K l u) (high : All A x y h K l u True)
    (left : 2*l+y ≤ n+pad x y K) (right : n ≤ 2*u+pad x y K)
    (even : 2 ∣ n) (unit : ¬3 ∣ n) : Z A x y n := by
  have := b.pair.facts
  have size := big
  unfold Large at size
  have low := b.double_all big high
  have prev (d : Nat) (choice : d=x ∨ d=y) : ¬Z A x y (n-d) := by
    by_cases e : 3 ∣ n-d
    · exact (low _ (n-d) (by unfold Near;omega) (by omega) rfl).mp
    exact b.pair.no_unit b.prior (by omega) (by omega) e
  have lt := Nat.mul_le_mul_left A (show y ≤ n by omega)
  apply (b.pair.update b.prior (real_follows b.pair.same.pos b.pair.same.lt 0)
    (by omega) (by rw [Nat.zero_add];exact lt)).mpr
  exact ⟨prev _ (.inl rfl),prev _ (.inr rfl),
    fun _ => b.half_missing big high left right even unit,fun d => (unit d).elim,
    fun _ => even⟩

/-- At four times the scale, both even halves force the third
to be zero if the odd multiple of three is not itself zero. -/
theorem four (big : Large B x y K l u) (high : All A x y h K l u True)
    (left : 4*l+3*y ≤ n+2*pad x y K) (right : n ≤ 4*u+pad x y K)
    (row : n%6=3) (align : n%4=x%4) (miss : ¬Z A x y n) : 9 ∣ n := by
  have := b.pair.facts
  have sz := big
  unfold Large at sz
  have jump : Jump A x y n :=
    ⟨b.middle big high (by omega) (by omega) (by omega) (by omega),
      b.middle big high (by omega) (by omega) (by omega) (by omega)⟩
  have z : Z A x y (n/3) := by
    apply Classical.byContradiction
    intro clear
    exact miss ((b.pair.true_row b.prior (by omega) row).mpr ⟨clear,.inr jump⟩)
  by_cases d : 3 ∣ n/3
  · omega
  exact False.elim (b.pair.no_unit b.prior (by omega) (by omega) d z)

end Bound
end IMark.Long.OddOrder
