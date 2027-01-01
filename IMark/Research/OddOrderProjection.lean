import IMark.Research.OddOrderRows

/-!
# The first step A and an arbitrary admissible second step A*y

For this whole class the scaled true zero sequence does not depend
on the positive odd exponent of three. This includes the initial
heaps, before subtraction by A*y becomes legal.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A y j n : Nat}

private theorem raw (g : Pair A 1 y j) (pos : 0 < n) :
    Z A 1 y n ↔ (y ≤ n → ¬Z A 1 y (n-y)) ∧ ¬Z A 1 y (n-1) ∧
      0 ∉ divValues (A*1) (A*y) (A*n) := by
  have a := g.size
  have x : A*1 ≤ A*n := Nat.mul_le_mul_left _ pos
  have big : A*y ≤ A*n ↔ y ≤ n := Nat.mul_le_mul_left_iff a
  have l : A*(n-1) = A*n-A*1 := Nat.mul_sub_left_distrib _ _ _
  have r : A*(n-y) = A*n-A*y := Nat.mul_sub_left_distrib _ _ _
  unfold Z divValues
  rw [value_eq,mex_eq_zero_iff,l,r]
  by_cases e : y ≤ n <;>
    simp [moves,IMark.moves,show A ≤ A*n by simpa using x,a,big,e,
      show 0 < A*y from Nat.mul_pos a (Nat.lt_trans g.pos g.lt),eq_comm]

private theorem origin (A y : Nat) : Z A 1 y 0 := by
  unfold Z
  rw [Nat.mul_zero,value_eq,mex_eq_zero_iff]
  have h (m : Nat) : ¬ (0 < m ∧ m = 0) := by omega
  simp [moves,IMark.moves,divisions,h]

theorem Pair.project (g : Pair A 1 y j) (n : Nat) : Z A 1 y n ↔ Z 3 1 y n := by
  have p : Pair 3 1 y 0 :=
    ⟨rfl,by decide,by decide,g.lt,by decide,g.equal,by decide,g.opposite⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases pos : 0 < n
    · have := g.lt
      have l := ih (n-1) (by omega)
      have r := ih (n-y) (by omega)
      have u := ih (n/2) (by omega)
      have v := ih (n/3) (by omega)
      rw [raw g pos,raw p pos,g.gate g.prior_one (by omega) pos,
        p.gate p.prior_one (by omega) pos]
      grind
    rw [show n=0 by omega]
    exact iff_of_true (origin A y) (origin 3 y)

/-- The reset positions of the top zero bit are identical as well. -/
theorem Pair.resets (g : Pair A 1 y j) (n : Nat) :
    Reset A 1 y n ↔ Reset 3 1 y n := by
  unfold Reset Jump
  rw [g.project,g.project,g.project]

end IMark.Long.OddOrder
