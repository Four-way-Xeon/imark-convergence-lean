import IMark.Research.WaitSlopeTestStable
import IMark.Research.WaitConstants

/-!
# A polynomial decision test for an arbitrary proposed slope

The fastTest procedure computes n forward layers
and a backwards list of useful states. Each list of proposed scores
has at most n*(1+b*b) entries. Scanning it once per state gives
O(n^3*(1+b*b)) comparisons and arithmetic operations overall, with
the supplied state comparisons and transitions counted as elementary
operations. The test works with a redundant state list as well.
-/

namespace IMark.Driven.Joint.Slope

open Height
variable {b : Nat} {Q : Type} {F : Nat → Nat}

theorem fits_iff (hi : Bool) (r : Rate) (B a c : Nat) :
    Fits hi r B a c ↔ value (edge hi r) a c ≤ (B:Int) := by
  cases hi with
  | true =>
    change r.2*c ≤ r.1*a+B ↔ _
    rw [score_upper]
    omega
  | false =>
    change r.1*a ≤ r.2*c+B ↔ _
    rw [score_lower]
    omega

variable (A : Reader b Q) [DecidableEq Q]

/-- A true direction asks for an upper bound on q*F(a)-p*a, a false
direction for an upper bound on p*a-q*F(a). -/
def fastTest (hi : Bool) (r : Rate) : Bool :=
  Forward.bounded A (edge hi r)

theorem fastTest_iff (hb : 1 < b) (read : A.Reads (fun a c => F a=c))
    (hi : Bool) (r : Rate) :
    fastTest A hi r=true ↔ ∃ B, ∀ a, Fits hi r B a (F a) := by
  rw [fastTest,Forward.bounded_iff (by omega : 0 < b)]
  constructor
  · rintro ⟨z,cap⟩
    refine ⟨z.toNat,?_⟩
    intro a
    obtain ⟨w,x,y⟩ := pair_word hb a (F a)
    have h := cap w ((read w).mpr (by rw [x,y]))
    rw [score,x,y] at h
    exact (fits_iff _ _ _ _ _).mpr (Int.le_trans h (by omega))
  · rintro ⟨B,h⟩
    exact ⟨B,read_cap read (fun a => (fits_iff _ _ _ _ _).mp (h a))⟩

theorem fastTest_eq_test (hb : 1 < b) (read : A.Reads (fun a c => F a=c))
    (hi : Bool) (r : Rate) : fastTest A hi r = test A hi r := by
  apply Bool.eq_iff_iff.mpr
  exact (fastTest_iff A hb read hi r).trans (test_iff A hb read hi r).symm

end IMark.Driven.Joint.Slope
