import IMark.Research.FifthStairRates14Sharp

/-!
# Explicit rational crossings on every sufficiently late long step

For any positive rational u/v up to and including the upper endpoint,
the long step ending at x(h+1) contains a prescribed pair of consecutive
starts. The two signed errors straddle zero. Their precise values come
from a single remainder, which itself follows a finite recurrence.
-/

namespace IMark.Driven.Fifth.Stair.First

variable {d u v h : Nat} {F : Nat → Nat}

def sample (d u v h : Nat) := v*(x d (h+1)+1)/(u+v)
def remainder (d u v h : Nat) := v*(x d (h+1)+1)%(u+v)

theorem remainder_step (d u v h : Nat) :
    remainder d u v (h+1) = (d*remainder d u v h+v)%(u+v) := by
  rw [remainder,remainder,x_step d (h+1)]
  have e : v*(d*(x d (h+1)+1)+1) = d*(v*(x d (h+1)+1))+v := by grind
  rw [e,← Nat.mod_add_mod (d*(v*(x d (h+1)+1)%(u+v))),Nat.mul_mod_mod,Nat.mod_add_mod]

theorem sample_range (hd : 6 ≤ d) (hu : 0 < u) (slope : u*q d ≤ p d*v)
    (late : (u+v)*bottom d+v ≤ x d (h+1)) :
    y d h ≤ sample d u v h ∧ sample d u v h+1+6*d+6 ≤ x d (h+1) := by
  have pos : 0 < u+v := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    apply Nat.le_of_mul_le_mul_left _ (q_pos hd)
    calc
      q d*(y d h*(u+v)) = (u*q d+q d*v)*y d h := by grind
      _ ≤ (p d*v+q d*v)*y d h := Nat.mul_le_mul_right _ (by omega)
      _ = v*(mass d*y d h) := by unfold mass;grind
      _ ≤ v*(q d*x d (h+1)) :=
        Nat.mul_le_mul_left _ (by rw [second_pair hd h];omega)
      _ ≤ q d*(v*(x d (h+1)+1)) := by grind
  have le : (u+v)*sample d u v h ≤ v*(x d (h+1)+1) := Nat.mul_div_le _ _
  rw [Nat.mul_add v,Nat.mul_one] at le
  have hi := Nat.le_trans late (Nat.le_mul_of_pos_left _ hu)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [show sample d u v h+1+6*d+6=sample d u v h+bottom d by unfold bottom;omega,
    Nat.mul_add,Nat.add_mul u v (x d (h+1))]
  omega

theorem sample_errors (hd : 6 ≤ d) (form : Formula14 d F) (hu : 0 < u)
    (slope : u*q d ≤ p d*v) (late : (u+v)*bottom d+v ≤ x d (h+1)) :
    let a := sample d u v h
    v*F a = u*a+remainder d u v h ∧
    v*F (a+1)+(u+v) = u*(a+1)+remainder d u v h := by
  let a := sample d u v h
  obtain ⟨lo,hi⟩ := sample_range hd hu slope late
  change y d h ≤ a at lo
  change a+1+6*d+6 ≤ x d (h+1) at hi
  have span : Span14 d (y d h) (x d (h+1)) F := (form.2 h).2
  have e0 := congrArg (v*·) (span.2 a (by omega) (by omega))
  have e1 := congrArg (v*·) (span.2 (a+1) (by omega) hi)
  change v*(a+F a) = v*(x d (h+1)+1) at e0
  change v*(a+1+F (a+1)) = v*(x d (h+1)+1) at e1
  rw [Nat.mul_add] at e0 e1
  rw [Nat.mul_succ v a] at e1
  have div : (u+v)*a+remainder d u v h=v*(x d (h+1)+1) := Nat.div_add_mod _ _
  rw [Nat.add_mul] at div
  unfold a at e0 e1 div
  dsimp only
  rw [Nat.mul_succ u (sample d u v h)]
  omega

theorem sample_exact_iff (hd : 6 ≤ d) (form : Formula14 d F) (hu : 0 < u)
    (slope : u*q d ≤ p d*v) (late : (u+v)*bottom d+v ≤ x d (h+1)) :
    v*F (sample d u v h) = u*sample d u v h ↔ u+v ∣ v*(x d (h+1)+1) := by
  rw [(sample_errors hd form hu slope late).1,Nat.dvd_iff_mod_eq_zero]
  unfold remainder
  omega

/-- The error at the last point on or above the line lies in [0,u+v).
The next point is strictly below it. -/
theorem crossings (hd : 6 ≤ d) (form : Formula14 d F) (hu : 0 < u)
    (slope : u*q d ≤ p d*v) (A : Nat) :
    ∃ a, A ≤ a ∧ u*a ≤ v*F a ∧ v*F a < u*a+(u+v) ∧ v*F (a+1) < u*(a+1) := by
  let h := A+((u+v)*bottom d+v)
  have left := cofinal hd h
  have right := cofinal hd (h+1)
  have gap := (spacing hd h).1
  have late : (u+v)*bottom d+v ≤ x d (h+1) := by omega
  have lo := (sample_range hd hu slope late).1
  have small : remainder d u v h < u+v := Nat.mod_lt _ (by omega)
  obtain ⟨e0,e1⟩ := sample_errors hd form hu slope late
  exact ⟨sample d u v h,by omega,by omega,by omega,by omega⟩

end IMark.Driven.Fifth.Stair.First
