import IMark.Research.FifthStairRates14Crossing
import IMark.Research.FifthStairRates14Nearest

/-!
# Rates and exact waiting times for the first staircase

All results are consequences of Formula14. No game or automaticity
hypothesis is implicit in this module. The parameter congruence is
only needed for the refined gap around the critical ray.

* lookup_eq gives the executable wait at any start.
* upper, upper_reduced and lower give the extremal slopes.
* optimal_constants gives both signed constants on every tail.
* top_iff and bottom_iff give the complete equality sets.
* near_iff and sample_errors describe all intermediate rational slopes.
* gap_iff and critical_never distinguish a limiting ratio from equality.
-/

namespace IMark.Driven.Fifth.Stair.First

variable {d : Nat} {F : Nat → Nat}

private theorem scaled_marker (hd : 6 ≤ d) (c h : Nat) :
    (d-1)*stone d 1 c h+d = ((d-1)*c+1)*d^(h+2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 6+m-1=5+m by omega]
  induction h with
  | zero => rw [stone_zero];grind
  | succ h ih =>
    rw [stone_succ,show h+1+2=h+2+1 by omega,Nat.pow_succ]
    have := congrArg ((6+m)*·) ih
    grind

theorem x_formula (hd : 6 ≤ d) (h : Nat) :
    (d-1)*x d h+d = (2*d-1)*d^(h+2) := by
  rw [x,scaled_marker hd,show (d-1)*2+1=2*d-1 by omega]

theorem y_formula (hd : 6 ≤ d) (h : Nat) :
    (d-1)*y d h+d = (5*d-4)*d^(h+2) := by
  rw [y,scaled_marker hd,show (d-1)*5+1=5*d-4 by omega]

/-- The two constants are sharp on the full domain (A=0) and on every
tail. The lower convention is 0 ≤ F(a)+L, so its optimum is negative. -/
theorem optimal_constants (hd : 6 ≤ d) (form : Formula14 d F) (A : Nat) (U L : Int) :
    (∀ a, A ≤ a → err F (p d) (q d) a ≤ U ∧ -((F a : Nat) : Int) ≤ L) ↔
      (top d : Int) ≤ U ∧ -(bottom d : Int) ≤ L := by
  constructor
  · intro ok
    obtain ⟨a,ha,lo,hi⟩ := adjacent_extrema hd form A
    have h0 := (ok a ha).2
    have h1 := (ok (a+1) (by omega)).1
    unfold err at h1
    omega
  rintro ⟨upper,lower⟩ a _
  have := upper_bound hd form a
  have := lower_bound hd form a
  unfold err
  omega

theorem eventual_upper_iff (hd : 6 ≤ d) (form : Formula14 d F) (u v : Nat) (B : Int) :
    EventualUpper F u v B ↔
      p d*v < u*q d ∨ (p d*v = u*q d ∧ ((v*top d : Nat) : Int) ≤ (q d : Int)*B) :=
  (upper_data hd form).eventually_iff u v B

theorem upper_joint_iff (hd : 6 ≤ d) (form : Formula14 d F) (u v B : Nat) :
    Joint.Upper F u v B ↔ 0 < v ∧ p d*v = u*q d ∧ v*top d ≤ q d*B :=
  (upper_data hd form).joint_iff u v B

/-- A fixed error in the cross product at arbitrarily late starts.
For v positive, this makes the ratio F(a)/a approach u/v along a
subsequence with error at most a constant divided by a. -/
def Near (F : Nat → Nat) (u v : Nat) : Prop :=
  ∃ K, ∀ A, ∃ a, A ≤ a ∧ u*a ≤ v*F a+K ∧ v*F a ≤ u*a+K

theorem near_iff (hd : 6 ≤ d) (form : Formula14 d F) (u v : Nat) :
    Near F u v ↔ u*q d ≤ p d*v := by
  constructor
  · rintro ⟨K,hit⟩
    by_cases le : u*q d ≤ p d*v
    · exact le
    have high := (eventual_upper_iff hd form u v (-(K : Int)-1)).mpr (.inl (by omega))
    obtain ⟨A,bound⟩ := high
    obtain ⟨a,ha,near,_⟩ := hit A
    have e := bound a ha
    unfold err at e
    omega
  intro slope
  by_cases zero : u=0
  · subst u
    refine ⟨v*bottom d,?_⟩
    intro A
    obtain ⟨a,ha,eq,_⟩ := adjacent_extrema hd form A
    exact ⟨a,ha,by simp,by simp [eq]⟩
  refine ⟨u+v,?_⟩
  intro A
  obtain ⟨a,ha,lo,hi,_⟩ := crossings hd form (by omega) slope A
  exact ⟨a,ha,by omega,by omega⟩

theorem unbounded (hd : 6 ≤ d) (form : Formula14 d F) (A B : Nat) :
    ∃ a, A ≤ a ∧ B < F a := by
  obtain ⟨a,ha,hit⟩ := (upper_data hd form).hit (A+q d*B+1)
  have := Nat.le_mul_of_pos_left a (p_pos hd)
  refine ⟨a,by omega,?_⟩
  exact Nat.lt_of_not_ge (fun le => by
    have := Nat.mul_le_mul_left (q d) le
    omega)

theorem no_paper_bound {R : Rules} (hd : 6 ≤ d) (form : Formula14 d F)
    (exactWait : R.ExactWait F) (c : Nat) : ¬ R.PaperBound c := by
  intro h
  obtain ⟨a,_,gt⟩ := unbounded hd form 0 c
  exact Nat.not_le_of_gt gt ((exactWait.bound.mp h) a)

/-- Kernel checks on the smallest parameter cover both ends of the
initial plateau, two adjacent extremizers, and the two gap exceptions. -/
theorem six_values :
    num 6=20 ∧ den 6=13 ∧ constant 6=1351 ∧ bottom 6=43 ∧
    lookup 6 0=79 ∧ lookup 6 36=43 ∧ lookup 6 37=147 ∧
    lookup 6 144=43 ∧ lookup 6 145=327 ∧
    lookup 6 74=113 ∧ lookup 6 443=680 := by decide +kernel

end IMark.Driven.Fifth.Stair.First
