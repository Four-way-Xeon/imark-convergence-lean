import IMark.Research.OddOrderEight
import IMark.Research.IndependentPowers

/-!
# No uniform outcome delay for primitive opposite steps

A high interval reproducing at both 6 and 24 would cover every
sufficiently late index, since the two factors are multiplicatively
independent. At odd multiples of three this contradicts the exact
move from three times a heap to the heap itself.
-/

namespace IMark.Long.OddOrder
open Tracks Gaps
variable {A x y j B h K l u : Nat}

theorem independent : Gaps.Independent 6 24 := by
  intro i t _ pos e
  rw [show 24=6*4 by decide,Nat.mul_pow] at e
  have t4 : 1 < 4^t := Nat.pow_lt_pow_right (by decide) pos
  have big := Nat.mul_lt_mul_of_pos_left t4 (show 0 < 6^t from Nat.pow_pos (by decide))
  rw [Nat.mul_one,← e] at big
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 6)).mp big
  have four : 6^(i-t) = 4^t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 6^t from Nat.pow_pos (by decide))
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),e]
  have div : 3 ∣ 4^t := by
    rw [← four]
    exact Nat.dvd_trans (by decide : 3 ∣ 6^1) (Nat.pow_dvd_pow 6 (by omega))
  exact absurd ((show Nat.Coprime 3 4 by decide).pow_right t |>.eq_one_of_dvd div) (by decide)

namespace Bound
variable (b : Bound A x y j B h K)
include b

theorem reproduce (big : Large B x y K l u) (high : All A x y h K l u True)
    (i t : Nat) : Large B x y K (l*(6^i*24^t)) (u*(6^i*24^t)) ∧
      All A x y h K (l*(6^i*24^t)) (u*(6^i*24^t)) True := by
  induction i with
  | zero =>
    induction t with
    | zero => simpa using And.intro big high
    | succ t ih =>
      rw [Nat.pow_succ',Nat.mul_left_comm (6^0) 24,
        Nat.mul_left_comm l 24,Nat.mul_left_comm u 24]
      exact ⟨by unfold Large at *;omega,b.twentyFour ih.1 ih.2⟩
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 6, Nat.mul_left_comm l 6,Nat.mul_left_comm u 6]
    exact ⟨by unfold Large at *;omega,b.six_all ih.1 ih.2⟩

theorem impossible (co : Nat.Coprime x y) : False := by
  obtain ⟨l,u,big,high⟩ := b.all_classes co
  obtain ⟨T,cover⟩ := independent.cover (by decide) (by decide)
    (show 0 < l by unfold Large at big;omega)
  have solid (n : Nat) (large : T ≤ n) (row : n%6=3) : Z A x y n := by
    obtain ⟨d,⟨i,t,rfl⟩,lo,hi⟩ := cover n large
    have fit := Nat.mul_le_mul_right (6^i*24^t) (show l+1 ≤ u from big.2)
    exact ((b.reproduce big high i t).2 n n (by unfold Near;omega) row rfl).mpr trivial
  let n := 6*T+3
  have a := solid n (by unfold n;omega) (by unfold n;omega)
  have c := solid (3*n) (by unfold n;omega) (by unfold n;omega)
  exact quotient_ne (.inr rfl) (Nat.mul_pos b.pair.size (show 0<n by unfold n;omega))
    (by unfold Z at c; rwa [Nat.mul_left_comm A 3] at c) a

end Bound

theorem Pair.unbounded (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (co : Nat.Coprime x y) : ¬Bounded A x y := by
  rintro ⟨K,cap⟩
  have := g.facts
  have b : Bound A x y j (ThirdLayers.start (A*x) (A*y) (j+1)) ((x+y)/6) K :=
    ⟨g,g.prior,by omega,by omega,cap⟩
  exact b.impossible co

theorem Pair.no_uniform (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (co : Nat.Coprime x y) : ¬Uniform (A*x) (A*y) ∧ ¬∃ c, PaperBound (A*x) (A*y) c :=
  ⟨fun h => g.unbounded nine co (g.uniform_iff.mp h),
    fun h => g.unbounded nine co (g.full_needs.2 h)⟩

end IMark.Long.OddOrder
