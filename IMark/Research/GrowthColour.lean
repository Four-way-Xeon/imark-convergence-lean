import IMark.Research.GrowthColourBridge
import IMark.Research.GrowthColourBook14
import IMark.Research.GrowthColourBook23

/-!
# A three-value obstruction to uniform convergence and automaticity

If the value never exceeds two in radius-28 neighbourhoods of the
25 points x·2^i·3^j with 1 ≤ i,j ≤ 5, the ten heaps beginning at
216x must have the maximal count of four losing positions.
The two finite certificates are applied via an explicit interpretation.
The resulting moving-square criterion gives a positive lower density
of values at least three under either of two independent hypotheses.
-/

namespace IMark.Long.GrowthColour

open GrowthSquare Density Complexity
open IMark.Ternary (LowerDensity)
open Rank (Star Pointwise)

variable {u v x i j d k b N c : Nat}

private theorem impossible (M : Model u v) : False := by
  have g := M.game
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible M.models
  · exact Game23.impossible M.models

theorem four (g : Star u v) (hx : 72 ≤ x) (h : Small u v x) :
    count u v (216*x) 10 = 4 := by
  have eq : site x 21 = 216*x := by rfl
  have a : window u v (site x 21) = 2 := by
    apply Nat.le_antisymm (window_info g _).1
    apply Nat.le_of_not_lt
    intro bad
    exact impossible ⟨x,hx,g,h,0,by decide,by simpa using bad⟩
  have b : window u v (site x 21+5) = 2 := by
    apply Nat.le_antisymm (window_info g _).1
    apply Nat.le_of_not_lt
    intro bad
    exact impossible ⟨x,hx,g,h,1,by decide,by simpa using bad⟩
  rw [← eq,ten_split,a,b]

/-- Three-value neighbourhoods on an N by N square, with no
prescription of the order or the numbers of 0, 1 and 2. -/
def Low (u v x N : Nat) := ∀ i j, i < N → j < N →
  ∀ n, place x i j ≤ n+28 → n ≤ place x i j+28 → value u v n ≤ 2

private theorem shift (x i j p q : Nat) :
    place (place x i j) p q = place x (i+p) (j+q) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem Low.perfect (h : Low u v x (N+5)) (g : Star u v) (hx : 72 ≤ x) :
    Perfect u v (216*x) N := by
  intro i j hi hj
  have eq : place (216*x) i j = 216*place x i j := by unfold place; ac_rfl
  rw [eq]
  have size : 72 ≤ place x i j := Nat.le_trans hx
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  apply four g size
  intro d t active
  unfold Active at active
  unfold heap site
  rw [shift]
  apply h (i+d/6) (j+d%6) (by omega) (by omega) _ (by omega) (by omega)

def ArbitrarilyLow (u v : Nat) := ∀ N, ∃ x, 72 ≤ x ∧ Low u v x N

theorem unbounded_of_low (g : Star u v) (all : ArbitrarilyLow u v) :
    OffsetGrid.Unbounded u v := by
  apply (squares_iff g).mp
  intro N
  obtain ⟨x,hx,h⟩ := all (N+5)
  exact ⟨216*x,by omega,h.perfect g hx⟩

/-- Large values have positive lower asymptotic density. -/
def Dense (u v : Nat) := LowerDensity (fun n => 3 ≤ value u v n)

theorem low_of_sparse (sparse : ¬ Dense u v) : ArbitrarilyLow u v := by
  intro N
  obtain ⟨x,hx,free⟩ := GrowthBits.avoid (P := fun n => 3 ≤ value u v n) sparse (6^N) 28 72
  refine ⟨x,hx,?_⟩
  intro i j hi hj n lo up
  have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have lim : 2^i*3^j ≤ 6^N := by
    rw [show 6^N = 2^N*3^N by rw [← Nat.mul_pow]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (free _ pos lim n lo up))

theorem sparse_consequences (g : Star u v) (sparse : ¬ Dense u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Automatic b (value u v) :=
  GrowthWeight.unbounded_consequences g (unbounded_of_low g (low_of_sparse sparse))

theorem dense_of_uniform (g : Star u v) (hc : PaperBound u v c) : Dense u v :=
  Classical.byContradiction fun h => (sparse_consequences g h).1 ⟨c,hc⟩

theorem dense_of_automatic (g : Star u v) (hb : 1 < b) (h : Automatic b (value u v)) :
    Dense u v :=
  Classical.byContradiction fun no => (sparse_consequences g no).2.2 b hb h

/-- The additive offset is bounded by 28 and both exponents are
bounded logarithmically in the proposed convergence time. -/
theorem uniform_requires_high (g : Star u v) (hc : PaperBound u v c)
    (hk : c+44 ≤ 15*2^k) (hx : 72 ≤ x) :
    ∃ i j n, i < k+11 ∧ j < k+11 ∧ place x i j ≤ n+28 ∧ n ≤ place x i j+28 ∧
      3 ≤ value u v n := by
  apply Classical.byContradiction
  intro miss
  have low : Low u v x (k+6+5) := by
    intro i j hi hj n lo up
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => miss ⟨i,j,n,hi,hj,lo,up,h⟩)
  have perfect := low.perfect g hx
  have b := SlidingGrid.lower g (perfect.box g (by omega : 0 < 216*x)) hc
  split at b <;> omega

end IMark.Long.GrowthColour
