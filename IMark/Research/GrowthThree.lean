import IMark.Research.GrowthNumeric
import IMark.Research.GrowthColour

/-!
# Three-value squares are equivalent to unbounded weights

The forward implication uses the two checked three-colour certificates.
The converse has a stronger conclusion with arbitrary neighbourhood
radii. Lift a large square into the interior of a much larger ordinary
array. Then shift the initial multiplier slightly to the right, far
enough that all desired neighbourhoods fit inside the resulting low
strips. This also gives exact common numerical traces on central offsets.
-/

namespace IMark.Long.GrowthColour

open GrowthSquare GrowthBits
open Rank (Star)

variable {u v x i j N L R : Nat}

/-- Numerical information in an ordinary strip. The same parity
formula works at every vertex, independently of its absolute phase. -/
def Numeric (u v L x : Nat) :=
  Ordinary u v L x ∧
  (∀ t, 0 < t → 5*t ≤ L → value u v (x+5*t) = symbol (GrowthParity.odd t)) ∧
  (∀ t, 5 ≤ t → t ≤ L → value u v (x+t) ≤ 2)

private theorem scaled (x p i j : Nat) :
    place (place x p p) i j = place x (p+i) (p+j) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem numeric_square (g : Star u v) (h : OffsetGrid.Unbounded u v) (N L R : Nat) :
    ∃ x, R < x ∧ Everywhere (Numeric u v L) x N := by
  obtain ⟨B,lo,sq⟩ := ordinary_square g h (L+N) L R
  have late : B ≤ place B L L := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  refine ⟨place B L L,Nat.lt_of_lt_of_le lo late,?_⟩
  intro i j hi hj
  rw [scaled]
  have li : L+i < L+N+1 := by omega
  have lj : L+j < L+N+1 := by omega
  exact ⟨sq _ _ li lj,fun t ht hl => GrowthNumeric.center g sq li lj ht hl (by omega) (by omega),
    fun t ht hl => GrowthNumeric.low g sq li lj ht hl (by omega) (by omega)⟩

theorem numeric_iff (g : Star u v) :
    (∀ L, Thick (Numeric u v L)) ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro h
    apply (ordinary_iff g).mp
    exact fun L => (h L).mono fun _ e => e.1
  · intro h L N
    exact numeric_square g h N L 0

def Band (u v x N R : Nat) := ∀ i j, i < N → j < N →
  ∀ n, place x i j ≤ n+R → n ≤ place x i j+R → value u v n ≤ 2

/-- The multiplier may be taken arbitrarily large even when
the square size and the neighbourhood radius are both prescribed. -/
theorem low_square (g : Star u v) (h : OffsetGrid.Unbounded u v) (N R M : Nat) :
    ∃ x, M < x ∧ Band u v x N R := by
  let s := R+5
  let L := 6^N*s+R
  obtain ⟨a,ha,sq⟩ := numeric_square g h N L M
  refine ⟨a+s,by omega,?_⟩
  intro i j hi hj n lo up
  have pd : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have lim : 2^i*3^j ≤ 6^N := by
    rw [show 6^N = 2^N*3^N by rw [← Nat.mul_pow]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have eq : place (a+s) i j = place a i j + 2^i*3^j*s := by unfold place; rw [Nat.mul_add]
  have start := Nat.le_mul_of_pos_left s pd
  have stop := Nat.mul_le_mul_right s lim
  rw [eq] at lo up
  have bot : 5 ≤ n-place a i j := by unfold s at *; omega
  have top : n-place a i j ≤ L := by unfold L; omega
  have v := (sq i j hi hj).2.2 _ bot top
  rwa [Nat.add_sub_of_le (by omega : place a i j ≤ n)] at v

theorem low_iff (g : Star u v) :
    ArbitrarilyLow u v ↔ OffsetGrid.Unbounded u v := by
  refine ⟨unbounded_of_low g,?_⟩
  intro h N
  obtain ⟨x,large,band⟩ := low_square g h N 28 72
  exact ⟨x,by omega,band⟩

theorem low_iff_all_radii (g : Star u v) :
    ArbitrarilyLow u v ↔ ∀ N R M, ∃ x, M < x ∧ Band u v x N R := by
  constructor
  · intro h
    exact low_square g ((low_iff g).mp h)
  intro h N
  obtain ⟨x,large,band⟩ := h N 28 72
  exact ⟨x,by omega,band⟩

/-- Long three-value bands would be enough to force the same
large-square criterion with prescribed zeros at offset u. -/
theorem low_iff_shifted (g : Star u v) :
    ArbitrarilyLow u v ↔ Thick (Hit u v u) := by
  rw [low_iff g,hit_iff g (.inl rfl)]

end IMark.Long.GrowthColour
