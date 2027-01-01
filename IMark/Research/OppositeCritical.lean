import IMark.Research.ThirdStops

/-!
# The exceptional row at an even common order of three

After dividing out the common power A, suppose the two odd steps
have opposite nonzero residues modulo three and agree modulo four.
On the top row a zero at an even unit congruent to two modulo four
is forbidden by the preceding layer. Every late even zero leads
back to a zero at a position congruent to six modulo twelve.
-/

namespace IMark.Long.Opposite

open Tracks ThirdLayers ThirdResidues

variable {A x y k h n m p : Nat}

structure Game (A x y k h : Nat) : Prop where
  power : A = 3^(k+1)
  odd : ¬2 ∣ k
  pos : 0 < x
  lt : x < y
  ox : x%2 = 1
  equal : y%4 = x%4
  unit : ¬3 ∣ x
  sum : x+y = 6*h
  reduced : ¬3 ∣ h

def Z (A x y n : Nat) := value (A*x) (A*y) (A*n) = 0

def startAt (A x y k : Nat) := start (A*x) (A*y) (k+1)

def cut (A x y k : Nat) := startAt A x y k + 4*y

namespace Game

theorem size (g : Game A x y k h) : 0 < A := by rw [g.power]; exact Nat.pow_pos (by decide)
theorem parity (g : Game A x y k h) : A%2 = 1 := by rw [g.power]; exact pow_odd _
theorem third (g : Game A x y k h) : 3 ∣ A := by
  rw [g.power,Nat.pow_succ']
  exact Nat.dvd_mul_right _ _

theorem same (g : Game A x y k h) : Same (A*x) (A*y) := by
  have a := g.size
  refine ⟨Nat.mul_pos a g.pos,Nat.mul_lt_mul_of_pos_left g.lt a,?_,?_,
    Nat.dvd_mul_right_of_dvd g.third _,Nat.dvd_mul_right_of_dvd g.third _⟩
  · rw [Nat.mul_mod,g.parity,g.ox]
  rw [Nat.mul_mod,Nat.mul_mod A x,g.equal]

theorem old (g : Game A x y k h) : Labels (A*x) (A*y) k :=
  layers g.same (by rw [← g.power];exact Nat.dvd_mul_right _ _)
    (by rw [← g.power];exact Nat.dvd_mul_right _ _)

theorem facts (g : Game A x y k h) :
    0 < x ∧ x < y ∧ x%2 = 1 ∧ y%4 = x%4 ∧ ¬3 ∣ x ∧
      ¬3 ∣ y ∧ x%3 ≠ y%3 ∧ x+y = 6*h ∧ h%2 = 1 ∧ ¬3 ∣ h := by
  obtain ⟨_,_,l,r,o,e,d,b,t⟩ := g
  omega

theorem odds (g : Game A x y k h) (o : ¬2 ∣ n) : ¬2 ∣ A*n := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,g.parity]
  omega

theorem prior (g : Game A x y k h) (late : startAt A x y k ≤ n) (unit : ¬3 ∣ n) :
    (n%4 = 2 → value (A*x) (A*y) (A*n/3) = 0) ∧
    (¬2 ∣ n → value (A*x) (A*y) (A*n/3) ≠ 0) := by
  have e : Exact k (A*n/3) := by
    rw [g.power,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact exact_mul unit
  unfold startAt at late
  rw [next] at late
  have sz := Nat.le_mul_of_pos_left n g.size
  have both := g.old (A*n/3) (by omega) e
  have d := Nat.dvd_mul_right_of_dvd g.third n
  constructor
  · intro two
    have o := g.parity
    have r : A%4 = 1 ∨ A%4 = 3 := by omega
    have eq : (A*n)%4 = 2 := by
      rw [Nat.mul_mod,two]
      rcases r with l|l <;> rw [l] <;> decide
    exact both.1 (.inr ⟨g.odd,by omega⟩)
  intro odd
  have := g.odds odd
  exact both.2 (.inr ⟨g.odd,by omega⟩)

theorem no_two (g : Game A x y k h) (late : startAt A x y k ≤ n)
    (unit : ¬3 ∣ n) (two : n%4 = 2) : ¬Z A x y n := by
  have t := (g.prior late unit).1 two
  have d := Nat.dvd_mul_right_of_dvd g.third n
  have pos := Nat.mul_pos g.size (show 0 < n by omega)
  intro z
  exact quotient_ne (.inr rfl) (by omega)
    (by unfold Z at z; rwa [show 3*(A*n/3) = A*n by omega]) t

theorem zero (g : Game A x y k h) (large : y ≤ n) :
    Z A x y n ↔ ¬Z A x y (n-x) ∧ ¬Z A x y (n-y) ∧
      0 ∉ divValues (A*x) (A*y) (A*n) := by
  unfold Z
  rw [real_zero_iff g.same.pos g.same.lt (Nat.mul_le_mul_left _ large),
    Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  exact and_left_comm

theorem cause (g : Game A x y k h) (late : startAt A x y k + y ≤ n)
    (unit : ¬3 ∣ n) (odd : ¬2 ∣ n) (win : ¬Z A x y n) :
    Z A x y (n-x) ∨ Z A x y (n-y) := by
  have gate : 0 ∉ divValues (A*x) (A*y) (A*n) := by
    intro z
    rcases gate_cases z with ⟨d,_⟩|⟨_,q⟩
    · exact g.odds odd d
    exact (g.prior (by omega) unit).2 odd q
  apply Classical.byContradiction
  exact fun no => win ((g.zero (by omega)).mpr
    ⟨fun l => no (.inl l),fun r => no (.inr r),gate⟩)

theorem back (g : Game A x y k h) (late : startAt A x y k + 2*y ≤ n)
    (even : 2 ∣ n) (z : Z A x y n) (pick : p=x ∨ p=y) (unit : ¬3 ∣ n-p) :
    Z A x y (n-p-x) ∨ Z A x y (n-p-y) := by
  have := g.facts
  have w := (g.zero (by omega)).mp z
  have win : ¬Z A x y (n-p) := by
    rcases pick with rfl|rfl
    · exact w.1
    exact w.2.1
  exact g.cause (by omega) unit (by omega) win

theorem critical (g : Game A x y k h) (late : cut A x y k ≤ n)
    (even : 2 ∣ n) (z : Z A x y n) :
    ∃ q, n ≤ q+2*y ∧ q ≤ n ∧ q%12 = 6 ∧ Z A x y q := by
  have := g.facts
  unfold cut at late
  by_cases e : 4 ∣ n
  · have pick : ∃ p, (p=x ∨ p=y) ∧ ¬3 ∣ n-p := by
      by_cases d : 3 ∣ n-x
      · exact ⟨y,.inr rfl,by omega⟩
      exact ⟨x,.inl rfl,d⟩
    obtain ⟨p,c,u⟩ := pick
    rcases g.back (by omega) even z c u with l|r
    · have d : 3 ∣ n-p-x := Classical.byContradiction fun nd =>
        g.no_two (by omega) nd (by omega) l
      exact ⟨_,by omega,by omega,by omega,l⟩
    have d : 3 ∣ n-p-y := Classical.byContradiction fun nd =>
      g.no_two (by omega) nd (by omega) r
    exact ⟨_,by omega,by omega,by omega,r⟩
  have d : 3 ∣ n := Classical.byContradiction fun nd => g.no_two (by omega) nd (by omega) z
  exact ⟨n,by omega,by omega,by omega,z⟩

theorem retreat (g : Game A x y k h) (late : cut A x y k ≤ n)
    (row : n%12 = 6) (z : Z A x y n) : Z A x y (n-12*h) := by
  have := g.facts
  unfold cut at late
  have branch (a b : Nat) (pair : (a=x ∧ b=y) ∨ (a=y ∧ b=x))
      (hit : Z A x y (n-x-a)) : Z A x y (n-12*h) := by
    have act := g.back (by omega) (by omega) hit
      (show b=x ∨ b=y by omega) (by omega)
    rcases act with l|r
    · exact False.elim (g.no_two (by omega) (by omega) (by omega) l)
    rwa [show n-x-a-b-y = n-12*h by omega] at r
  rcases g.back (by omega) (by omega) z (.inl rfl) (by omega) with l|r
  · exact branch _ _ (.inl ⟨rfl,rfl⟩) l
  exact branch _ _ (.inr ⟨rfl,rfl⟩) r

end Game
end IMark.Long.Opposite
