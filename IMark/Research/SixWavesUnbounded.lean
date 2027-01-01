import IMark.Research.SixWavesBands
import IMark.Research.Scaling

/-!
# No uniform bound for {3,15}

In the interval [9z,11z], one of the two half-inputs for a jump
is itself blocked by a quarter, or both are odd nonmultiples of
three. The all-one guess therefore keeps predicting a nonzero on
a whole progression of true zeros. The error length grows linearly
with the start.
-/

namespace IMark.Long.SixWaves

open Tracks

variable {z n : Nat}

theorem Band.no_jump (h : Band z) (lo : 9*z ≤ n) (hi : n ≤ 11*z)
    (row : n%6 = 3) : ¬Jump n := by
  have := h.large
  rintro ⟨l,r⟩
  by_cases e : 2 ∣ (n-1)/2
  · by_cases a : 4 ∣ (n-1)/2
    · exact no_double (by omega) e
        (h.middle (by omega) (by omega) (by omega) (by omega)) l
    exact no_double (by omega) (by omega)
      (h.middle (by omega) (by omega) (by omega) (by omega)) r
  exact no_odd e (by omega) l

def beginAt (z : Nat) := 27*z-21

theorem Band.disagrees (h : Band z) (lo : 9*z ≤ n) (hi : n ≤ 11*z)
    (row : n%6 = 3) : value 3 15 (3*n) = 0 ∧ guess 3 15 (beginAt z) 1 (3*n) ≠ 0 := by
  have := h.large
  have := h.mult
  have start : beginAt z+15 = 3*(9*z-2) := by unfold beginAt; omega
  have plays := guess_one (by omega : 15 ≤ beginAt z) start
  refine ⟨h.rise (by omega) (by omega) row,?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z₁
    obtain ⟨_,old|jump⟩ :=
      (recurrence plays (n := n) (by omega) (by omega) row).mp z₁
    · by_cases l : 9*z ≤ n-6
      · exact ih _ (by omega) l (by omega) (by omega) old
      change guess 3 15 (beginAt z) 1 (3*(n-6)) = 0 at old
      rw [guess,ite_eq_right (by omega)] at old
      contradiction
    exact h.no_jump lo hi row jump

theorem witness (k : Nat) :
    let z := 6^k*216
    let a := beginAt z
    Legal 3 15 a (guess 3 15 a 1) ∧
    ∀ i, i < z/3 → value 3 15 (a+30+18*i) = 0 ∧
      guess 3 15 a 1 (a+30+18*i) ≠ 0 := by
  let z := 6^k*216
  have h : Band z := powers k
  have := h.large
  have := h.mult
  dsimp only
  refine ⟨guess_legal (by decide) (by decide) (by change 15 ≤ beginAt z; unfold beginAt; omega)
    (by decide),?_⟩
  intro i hi
  change i < z/3 at hi
  have eq : beginAt z+30+18*i = 3*(9*z+3+6*i) := by unfold beginAt; omega
  change value 3 15 (beginAt z+30+18*i) = 0 ∧
    guess 3 15 (beginAt z) 1 (beginAt z+30+18*i) ≠ 0
  rw [eq]
  exact h.disagrees (by omega) (by omega) (by omega)

theorem no_bound (c : Nat) : ¬ PaperBound 3 15 c := by
  intro hc
  let z := 6^c*216
  have big : c < 6^c := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) c)
  obtain ⟨legal,all⟩ := witness c
  obtain ⟨zero,miss⟩ := all c (by omega)
  have eq := hc.tail (by decide) (by decide) legal (real_legal (by decide) (by decide) _)
    (m := beginAt z+30+18*c) (by unfold z; omega)
  exact miss (eq.trans zero)

theorem scaled {k : Nat} (hk : Nat.gcd k 6 = 1) (c : Nat) :
    ¬ PaperBound (k*3) (k*15) c :=
  Scaling.no_bound hk (by decide) (by decide) no_bound c

end IMark.Long.SixWaves
