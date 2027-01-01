import IMark.Research.SixWavesSharpSpectrum
import IMark.Research.SixWavesSharpFirst

/-!
# Exact sharp affine envelope for i-Mark({3,15},{2,3})

For every starting heap a, twice the full delay F(a) is at most
a+380. The same holds for the outcome delay T(a). Equality in either
bound is equivalent to a+146 = 864·6^k for some natural k.

At z = 36·6^k, the absolute deadline is exactly 36z-29 throughout
the interval [24z-146,36z-300]. The stronger theorem 'plateau'
extends that right endpoint to 36z-92 for all k at least two.

The ratio statements are in SixWavesSharpSpectrum. In particular the
two sequences have limsup 1/2, liminf zero and simultaneous rational
approximations at every intermediate slope.
-/

namespace IMark.Long.SixWaves.Sharp
variable {a c : Nat}

/-- Include both finite initial scales in the geometric progression. -/
def radius (k : Nat) := 6^k*36

private theorem shift (k : Nat) : radius (k+2) = scale k := by
  unfold radius scale
  rw [Nat.pow_succ,Nat.pow_succ]
  omega

private theorem size (k : Nat) : 36 ≤ radius k := by
  have h := Nat.pow_pos (a := 6) (n := k) (by decide)
  unfold radius
  omega

/-- All starts on the indicated plateau have one exact absolute deadline
for both notions of synchronization. -/
theorem all_plateaux (k : Nat) (lo : start (radius k) ≤ a) (hi : a+300 ≤ 36*radius k) :
    F a = 36*radius k-29-a ∧ T a = 36*radius k-29-a := by
  cases k with
  | zero => exact Short.first lo (by change a+300 ≤ 1296 at hi; omega)
  | succ k =>
    cases k with
    | zero => exact Short.second lo (by change a+300 ≤ 7776 at hi; omega)
    | succ k =>
      rw [shift k] at lo hi ⊢
      exact plateau k lo (by omega)

/-- The original all-one family has this precise worst-case delay for
every k, starting with z = 216. -/
theorem sample_all (k : Nat) :
    let z := 6^k*216
    F (beginAt z) = 9*z-8 ∧ T (beginAt z) = 9*z-8 := by
  have h : radius (k+1) = 6^k*216 := by unfold radius; rw [Nat.pow_succ]; omega
  have := size (k+1)
  dsimp only
  rw [← h]
  have q := all_plateaux (a := beginAt (radius (k+1))) (k+1)
    (by unfold beginAt start; omega) (by unfold beginAt; omega)
  rwa [show 36*radius (k+1)-29-beginAt (radius (k+1))=9*radius (k+1)-8 by
    unfold beginAt; omega] at q

/-- Arbitrary initial values are allowed for the readback law.
An initial zero at the final seed position reappears immediately
before the fixed numerical tail. -/
theorem profile (k : Nat) :
    let z := 6^k*216
    Sparse.Profile 3 15 (start z) (12*z+117) := by
  let z := 6^k*216
  have h : Band z := powers k
  have := h.large
  have tail : Done (start z) (36*z-29) := by
    unfold z
    cases k with
    | zero => exact Short.upto7476 (by decide)
    | succ k =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact twelve (powers k) rfl (by have := (powers k).large; unfold start; omega)
  change Sparse.Profile 3 15 (start z) (12*z+117)
  refine ⟨by unfold start; omega,?_,?_⟩
  · intro f hf
    rw [show start z + (12*z+117-1) = 36*z-30 by unfold start; omega]
    exact echo h hf
  intro f g hf hg m late
  have l : 36*z-29 ≤ m := by unfold start at late; omega
  rw [tail f hf m l,tail g hg m l]

private theorem equality (hit : ∃ k, a+146 = 864*6^k) :
    2*F a = a+380 ∧ 2*T a = a+380 := by
  obtain ⟨k,e⟩ := hit
  have := size k
  have id : a+146 = 24*radius k := by unfold radius; omega
  have q := all_plateaux (a := a) k (by unfold start; omega) (by omega)
  omega

private theorem bound_and_only (a : Nat) :
    2*F a ≤ a+380 ∧ (2*F a = a+380 → ∃ k, a+146 = 864*6^k) := by
  by_cases large : 7685 ≤ a
  · refine ⟨(sharp large).1,?_⟩
    intro hit
    obtain ⟨k,e⟩ := (sharp large).2.1.mp hit
    have := (band k).large
    have eq := shift k
    refine ⟨k+2,?_⟩
    unfold start at e
    unfold radius at eq
    omega
  obtain ⟨t,tail,b,eq⟩ := Short.initial (a := a) (by omega)
  have := tail.bound
  refine ⟨by omega,?_⟩
  intro hit
  rcases eq (by omega) with p|p
  · exact ⟨0,by omega⟩
  exact ⟨1,by omega⟩

/-- Global bound and complete equality classification. -/
theorem optimal (a : Nat) :
    2*T a ≤ 2*F a ∧ 2*F a ≤ a+380 ∧
    (2*F a = a+380 ↔ ∃ k, a+146 = 864*6^k) ∧
    (2*T a = a+380 ↔ ∃ k, a+146 = 864*6^k) := by
  obtain ⟨b,eq⟩ := bound_and_only a
  have := outcome_le a
  exact ⟨by omega,b,⟨eq,fun h => (equality h).1⟩,
    ⟨fun h => eq (by omega),fun h => (equality h).2⟩⟩

/-- The additive constant cannot be decreased in either bound. -/
theorem least_constant (c : Nat) :
    ((∀ a, 2*F a ≤ a+c) ↔ 380 ≤ c) ∧ ((∀ a, 2*T a ≤ a+c) ↔ 380 ≤ c) := by
  have eq := equality (a := 718) ⟨0,by decide⟩
  exact ⟨⟨fun h => by have := h 718; omega,fun h a => by have := optimal a; omega⟩,
    ⟨fun h => by have := h 718; omega,fun h a => by have := optimal a; omega⟩⟩

end IMark.Long.SixWaves.Sharp
