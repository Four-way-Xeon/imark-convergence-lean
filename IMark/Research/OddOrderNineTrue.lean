import IMark.Research.OddOrderConeLower

/-!
# Dilation by a factor of nine under the cone assumptions

For odd steps congruent modulo four, both divisible by three, with
the larger at least three times the smaller, all true outcomes are
preserved on lifting a heap and both subtraction steps by 9.
No equality of the two orders at three is needed.
-/

namespace IMark.Long.OddOrder.Nine
open Tracks
variable {u v n a b : Nat} {f h : Nat → Nat}

theorem larger (g : ThirdTail.Cone u v) : ThirdTail.Cone (9*u) (9*v) := Cone.larger g 2

theorem same (g : ThirdTail.Cone u v) : ThirdResidues.Same u v :=
  ⟨g.pos,g.lt,g.odd,g.same,g.left,g.right⟩

private theorem origin (u v : Nat) : value u v 0=0 := by
  rw [value_eq,mex_eq_zero_iff]
  have h (m : Nat) : ¬ (0 < m ∧ m = 0) := by omega
  simp [moves,IMark.moves,divisions,h]

theorem outcome (g : ThirdTail.Cone u v) (n : Nat) :
    value (9*u) (9*v) (9*n)=0 ↔ value u v n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases d : 3 ∣ n
    · by_cases pos : 0<n
      · have a := g.pos
        have b := g.lt
        have l := ih (n-u) (by omega)
        have r := ih (n-v) (by omega)
        have e := ih (n/2) (by omega)
        have q := ih (n/3) (by omega)
        have div := Nat.dvd_mul_left_of_dvd d 9
        clear ih
        rw [Cone.scaled a (by omega) pos (by decide : 9%2=1),Cone.direct a (by omega) pos,
          Nat.mul_div_assoc _ d]
        grind only
      rw [show n=0 by omega,Nat.mul_zero]
      exact iff_of_true (origin _ _) (origin _ _)
    exact Cone.lower (j:=2) g (by decide) d

private theorem signal (g : ThirdTail.Cone u v) (pos : 0<n) (d : 3 ∣ n) :
    0 ∉ divValues (9*u) (9*v) (9*n) ↔ 0 ∉ divValues u v n := by
  have l := outcome g (n/2)
  have r := outcome g (n/3)
  have div := Nat.dvd_mul_left_of_dvd d 9
  have h : 0<9*n := by omega
  by_cases e : 2 ∣ n
  · have z : 2 ∣ 9*n := by omega
    simp [divValues,divisions,pos,h,e,d,z,Nat.mul_div_assoc 9 e,Nat.mul_div_assoc 9 d,eq_comm]
    grind only
  have z : ¬2 ∣ 9*n := by omega
  simp [divValues,divisions,pos,h,e,d,z,Nat.mul_div_assoc 9 d,eq_comm]
  grind only

/-- The zero bits of two predictions are linked on multiples of three
if the seeds agree there and both updates have become available. -/
theorem trace (g : ThirdTail.Cone u v) (hf : Follows u v a f)
    (hh : Follows (9*u) (9*v) b h) (start : b≤9*a)
    (seed : ∀ m, m<a+v → 3 ∣ m → (h (9*m)=0 ↔ f m=0)) (d : 3 ∣ n) :
    h (9*n)=0 ↔ f n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n<a+v
    · exact seed n early d
    have a := g.pos
    have b := g.lt
    have du := g.left
    have dv := g.right
    have l := ih (n-u) (by omega) (by omega)
    have r := ih (n-v) (by omega) (by omega)
    rw [zero_iff hf (by omega),zero_iff hh (by omega),← Nat.mul_sub_left_distrib,
      ← Nat.mul_sub_left_distrib,signal g (by omega) d]
    clear ih
    grind only

end IMark.Long.OddOrder.Nine
