import IMark.Research.ThirdOff
import IMark.Research.ExactThird
import IMark.Research.Pointwise

/-!
# Odd common orders of three with opposite unit residues

Scale the top subtraction chain by A = 3^(j+1), j even. At cells
n congruent to three modulo six, the outcome copies the previous
outcome on the same progression with step x+y. Two types of true
division data can override this copy, a zero third or two zero halves.
The rule holds for arbitrary predictions once their inputs have
been updated. No ratio bound is imposed on x and y.
-/

namespace IMark.Long.OddOrder
open Tracks ThirdLayers ThirdResidues

variable {A x y j B a n : Nat} {f : Nat → Nat}

structure Pair (A x y j : Nat) : Prop where
  power : A = 3^(j+1)
  even : 2 ∣ j
  pos : 0 < x
  lt : x < y
  odd : x%2 = 1
  equal : y%4 = x%4
  unit : ¬3 ∣ x
  opposite : 3 ∣ x+y

def Z (A x y n : Nat) : Prop := value (A*x) (A*y) (A*n) = 0

def Jump (A x y n : Nat) : Prop :=
  Z A x y ((n-x)/2) ∧ Z A x y ((n-y)/2)

def Reset (A x y n : Nat) : Prop :=
  Z A x y (n/3) ∨ Jump A x y n

/-- For nonmultiples of three, the exact third lands one layer below. -/
def Prior (A x y B : Nat) : Prop := ∀ n, B ≤ n → ¬3 ∣ n →
  (value (A*x) (A*y) (A*n/3) = 0 ↔ ¬2 ∣ n)

namespace Pair

theorem size (g : Pair A x y j) : 0 < A := by rw [g.power]; exact Nat.pow_pos (by decide)
theorem parity (g : Pair A x y j) : A%2 = 1 := by rw [g.power]; exact pow_odd _
theorem third (g : Pair A x y j) : 3 ∣ A := by
  rw [g.power,Nat.pow_succ']
  exact Nat.dvd_mul_right _ _

theorem facts (g : Pair A x y j) :
    0 < x ∧ x < y ∧ x%2 = 1 ∧ y%4 = x%4 ∧ ¬3 ∣ x ∧ ¬3 ∣ y ∧
    x%3 ≠ y%3 ∧ 6 ∣ x+y ∧ y%2=1 := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := g
  omega

theorem same (g : Pair A x y j) : Same (A*x) (A*y) := by
  refine ⟨Nat.mul_pos g.size g.pos,Nat.mul_lt_mul_of_pos_left g.lt g.size,?_,?_,
    Nat.dvd_mul_right_of_dvd g.third _,Nat.dvd_mul_right_of_dvd g.third _⟩
  · rw [Nat.mul_mod,g.parity,g.odd]
  rw [Nat.mul_mod,Nat.mul_mod A x,g.equal]

theorem two (g : Pair A x y j) : 2 ∣ A*n ↔ 2 ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,g.parity]
  omega

theorem below (g : Pair A x y j) (unit : ¬3 ∣ n) : Exact j (A*n/3) := by
  rw [g.power,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  exact exact_mul unit

theorem prior (g : Pair A x y j) : Prior A x y (start (A*x) (A*y) (j+1)) := by
  intro n h d
  rw [ThirdLayers.next] at h
  have z := layers (j := j) g.same (by rw [← g.power];exact Nat.dvd_mul_right _ _)
    (by rw [← g.power];exact Nat.dvd_mul_right _ _)
  have l := Nat.le_mul_of_pos_left n g.size
  have e := Nat.dvd_mul_right_of_dvd g.third n
  have w := g.two (n := n)
  have q := z (A*n/3) (by omega) (g.below d)
  exact ⟨fun hit even => q.2 (.inl ⟨g.even,by omega⟩) hit,
    fun odd => q.1 (.inl ⟨g.even,by omega⟩)⟩

/-- For the primitive first step x = 1 the threshold can be omitted. -/
theorem prior_one (g : Pair A 1 y j) : Prior A 1 y 0 := by
  intro n _ d
  have cone : ThirdTail.Cone (A*1) (A*y) := by
    have := g.facts
    have y3 := Nat.mul_le_mul_left A (show 3 ≤ y by omega)
    rw [Nat.mul_comm A 3] at y3
    have h := g.same
    exact ⟨h.pos,by omega,h.odd,h.equal,h.left,h.right⟩
  rw [ExactThird.penultimate cone (by rw [Nat.mul_one]; exact g.power)
    (by rw [← g.power]; exact Nat.dvd_mul_right _ _) g.even (g.below d)]
  have := Nat.dvd_mul_right_of_dvd g.third n
  have := g.two (n := n)
  omega

theorem gate (g : Pair A x y j) (p : Prior A x y B) (large : B ≤ n) (pos : 0 < n) :
    0 ∉ divValues (A*x) (A*y) (A*n) ↔
      (2 ∣ n → ¬Z A x y (n/2)) ∧ (3 ∣ n → ¬Z A x y (n/3)) ∧
      (¬3 ∣ n → 2 ∣ n) := by
  have size := Nat.mul_pos g.size pos
  have div := Nat.dvd_mul_right_of_dvd g.third n
  constructor
  · intro no
    have unit : value (A*x) (A*y) (A*n/3) ≠ 0 := fun z =>
      no (List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by decide,by decide,size,div,rfl⟩,z⟩)
    refine ⟨?_,?_,?_⟩
    · intro e z
      exact no (List.mem_map.mpr ⟨A*(n/2),mem_divisions.mpr
        ⟨2,by decide,by decide,size,g.two.mpr e,Nat.mul_div_assoc _ e⟩,z⟩)
    · intro e z
      exact unit (by rw [Nat.mul_div_assoc _ e]; exact z)
    exact fun h => Classical.byContradiction fun d => unit ((p n large h).mpr d)
  rintro ⟨half,third,other⟩ hit
  rcases gate_cases hit with ⟨e,z⟩|⟨e,z⟩
  · have d := g.two.mp e
    exact half d (by unfold Z; rwa [Nat.mul_div_assoc _ d] at z)
  by_cases d : 3 ∣ n
  · exact third d (by unfold Z; rwa [Nat.mul_div_assoc _ d] at z)
  exact (p n large d).mp z (other d)

theorem update (g : Pair A x y j) (p : Prior A x y B)
    (hf : Follows (A*x) (A*y) a f) (large : B ≤ n) (late : a+A*y ≤ A*n) :
    f (A*n) = 0 ↔ f (A*(n-x)) ≠ 0 ∧ f (A*(n-y)) ≠ 0 ∧
      (2 ∣ n → ¬Z A x y (n/2)) ∧ (3 ∣ n → ¬Z A x y (n/3)) ∧
      (¬3 ∣ n → 2 ∣ n) := by
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by
    rw [e,Nat.mul_zero] at late
    have := g.same.lt
    omega
  rw [zero_iff hf late,g.gate p large pos,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  exact and_left_comm

theorem row (g : Pair A x y j) (p : Prior A x y B)
    (hf : Follows (A*x) (A*y) a f) (large : B+2*y ≤ n) (late : a+3*(A*y) ≤ A*n)
    (r : n%6 = 3) :
    f (A*n) = 0 ↔ ¬Z A x y (n/3) ∧ (f (A*(n-(x+y))) = 0 ∨ Jump A x y n) := by
  have := g.facts
  have lt := g.same.lt
  have lx : a+A*y ≤ A*(n-x-x) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have ly : a+A*y ≤ A*(n-y-y) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have wx : f (A*(n-x-x)) ≠ 0 :=
    fun z => by have := ((g.update p hf (by omega) lx).mp z).2.2.2.2 (by omega); omega
  have wy : f (A*(n-y-y)) ≠ 0 :=
    fun z => by have := ((g.update p hf (by omega) ly).mp z).2.2.2.2 (by omega); omega
  have mr : 3 ∣ n ∧ ¬2 ∣ n ∧ 2 ∣ n-x ∧ 2 ∣ n-y ∧ ¬3 ∣ n-x ∧ ¬3 ∣ n-y := by omega
  rw [g.update (n := n) p hf (by omega) (by omega)]
  simp only [ne_eq,g.update p hf (n := n-x) (by omega) (by rw [Nat.mul_sub_left_distrib]; omega),
    g.update p hf (n := n-y) (by omega) (by rw [Nat.mul_sub_left_distrib]; omega),
    show n-x-y=n-(x+y) by omega,show n-y-x=n-(x+y) by omega,Jump]
  grind

theorem true_row (g : Pair A x y j) (p : Prior A x y B)
    (large : B+3*y ≤ n) (r : n%6 = 3) :
    Z A x y n ↔ ¬Z A x y (n/3) ∧ (Z A x y (n-(x+y)) ∨ Jump A x y n) := by
  apply g.row p (real_follows g.same.pos g.same.lt 0) (by omega) _ r
  have q := Nat.mul_le_mul_left A (show 3*y ≤ n by omega)
  rw [Nat.mul_left_comm A 3] at q
  omega

end Pair
end IMark.Long.OddOrder
