import IMark.Research.SevenGridErrors

/-!
# The common-win bit on the left of a grid vertex

A run of four consecutive positions with no common win has a unique
orientation. Even three suffice in a multiplicative square, where the
same run at the doubled vertex supplies the fourth constraint.
-/

namespace IMark.Long.SevenGrid.Left

open Tracks GrowthSquare

variable {x y k : Nat} {allowed : Nat → Prop}

abbrev A (n : Nat) := value 1 4 n=0
abbrev B (n : Nat) := value 2 3 n=0

def Win (n : Nat) := ¬ A n ∧ ¬ B n

def Three (y : Nat) := ¬ Win (y-1) ∧ ¬ Win (y-2) ∧ ¬ Win (y-3)
def Four (y : Nat) := Three y ∧ ¬ Win (y-4)

private theorem first {n : Nat} (p : ¬ Win n) (h : ¬ B n) : A n :=
  Classical.byContradiction fun q => p ⟨q,h⟩

private theorem second {n : Nat} (p : ¬ Win n) (h : ¬ A n) : B n :=
  Classical.byContradiction fun q => p ⟨h,q⟩

/-- The middle of three consecutive non-wins must lose in game two. -/
theorem Three.middle (p : Three y) (l : 3 ≤ y) : B (y-2) := by
  apply Classical.byContradiction
  intro n
  have a := first p.2.1 n
  have b := second p.1 (by rw [show y-1=y-2+1 by omega]; exact add_u_ne (by decide) a)
  have c := second p.2.2 (by
    rw [show y-3=y-2-1 by omega]
    exact sub_u_ne (by decide) (by omega) a)
  apply add_u_ne (by decide) c
  rwa [show y-3+2=y-1 by omega]

theorem Three.second_off (p : Three y) (l : 3 ≤ y) : ¬ B y :=
  fun z => sub_u_ne (by decide) (by omega) z (p.middle l)

/-- The same triplet at twice the heap forces the first game to win
at the original heap. -/
theorem Three.doubled (p : Three y) (q : Three (2*y)) (l : 3 ≤ y) : Win y := by
  have h : ¬ B (y-1) := by
    apply quotient_ne (d := 2) (.inl rfl) (by omega)
    rw [show 2*(y-1)=2*y-2 by omega]
    exact q.middle (by omega)
  exact ⟨fun z => sub_u_ne (by decide) (by omega) z (first p.1 h),p.second_off l⟩

theorem Four.shape (p : Four y) (l : 4 ≤ y) :
    (A (y-4) ∧ ¬ B (y-4)) ∧ (¬ A (y-3) ∧ B (y-3)) ∧
    (¬ A (y-2) ∧ B (y-2)) ∧ (A (y-1) ∧ ¬ B (y-1)) := by
  have q : Three (y-1) := by
    rw [Three,show y-1-1=y-2 by omega,show y-1-2=y-3 by omega,show y-1-3=y-4 by omega]
    exact ⟨p.1.2.1,p.1.2.2,p.2⟩
  have b2 := p.1.middle (by omega)
  have b3 : B (y-3) := by
    rw [show y-3=y-1-2 by omega]
    exact q.middle (by omega)
  have n1 : ¬ B (y-1) := q.second_off (by omega)
  have n4 : ¬ B (y-4) := by
    rw [show y-4=y-2-2 by omega]
    exact sub_u_ne (by decide) (by omega) b2
  have a1 := first p.1.1 n1
  have a4 := first p.2 n4
  refine ⟨⟨a4,n4⟩,⟨?_,b3⟩,⟨?_,b2⟩,⟨a1,n1⟩⟩
  · rw [show y-3=y-4+1 by omega]
    exact add_u_ne (by decide) a4
  · rw [show y-2=y-1-1 by omega]
    exact sub_u_ne (by decide) (by omega) a1

theorem Four.right (p : Four y) (l : 4 ≤ y) : Win y :=
  ⟨fun z => sub_u_ne (by decide) (by omega) z (p.shape l).2.2.2.1,
    p.1.second_off (by omega)⟩

theorem Four.left (p : Four y) (l : 5 ≤ y) : Win (y-5) := by
  have t := p.shape (by omega)
  refine ⟨?_,?_⟩
  · rw [show y-5=y-4-1 by omega]
    exact sub_u_ne (by decide) (by omega) t.1.1
  · rw [show y-5=y-3-2 by omega]
    exact sub_u_ne (by decide) (by omega) t.2.1.2

/-- Every five consecutive heaps contain a common win. -/
theorem gap (x : Nat) : ∃ y, x ≤ y ∧ y ≤ x+4 ∧ Win y := by
  apply Classical.byContradiction
  intro no
  have p : Four (x+4) :=
    ⟨⟨fun h => no ⟨_,by omega,by omega,h⟩, fun h => no ⟨_,by omega,by omega,h⟩,
       fun h => no ⟨_,by omega,by omega,h⟩⟩,fun h => no ⟨_,by omega,by omega,h⟩⟩
  exact no ⟨x+4,by omega,by omega,p.right (by omega)⟩

private theorem wide (x i j : Nat) : x ≤ place x i j :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

theorem Three.win (hx : 4 ≤ x) (h : Everywhere Three x (k+2)) : Everywhere Win x (k+1) := by
  intro i j hi hj
  have p := h i j (by omega) (by omega)
  have q := h (i+1) j (by omega) (by omega)
  rw [up_two] at q
  exact p.doubled q (by have := wide x i j; omega)

theorem Four.win (hx : 4 ≤ x) (h : Everywhere Four x (k+1)) : Everywhere Win x (k+1) := by
  intro i j hi hj
  exact (h i j hi hj).right (by have := wide x i j; omega)

theorem clear (h : Everywhere Win x (k+1)) :
    Grid.Clear 1 4 (place x k k) k ∧ Grid.Clear 2 3 (place x k k) k := by
  constructor
  · intro i j sum
    rw [divide _ (by omega) (by omega)]
    exact (h _ _ (by omega) (by omega)).1
  · intro i j sum
    rw [divide _ (by omega) (by omega)]
    exact (h _ _ (by omega) (by omega)).2

private theorem topmod (x k : Nat) : place x k k%5=x%5 := by
  have e : 6^k%5=1 := by
    induction k with
    | zero => decide
    | succ j h => rw [Nat.pow_succ,Nat.mul_mod,h]
  rw [place,← Nat.mul_pow,Nat.mul_mod,e,Nat.one_mul,Nat.mod_mod]

private theorem dvd (x k : Nat) : 6^k ∣ place x k k := by
  rw [place,← Nat.mul_pow]
  exact Nat.dvd_mul_right _ _

theorem high (h : Everywhere Win x (k+1)) :
    Grid.radius k < OffsetGrid.weight 1 4 (place x k k) ∧
    Grid.radius k < OffsetGrid.weight 2 3 (place x k k) := by
  obtain ⟨a,b⟩ := clear h
  exact ⟨(OffsetGrid.Clear.of_exact (dvd x k) a).lower,
    (OffsetGrid.Clear.of_exact (dvd x k) b).lower⟩

theorem from_weights (h : JointWeight allowed) (k R : Nat) :
    ∃ x, R+4 ≤ x ∧ allowed (x%5) ∧ Everywhere Four x (k+1) := by
  obtain ⟨B,l,r,p⟩ := h.words k (5*6^k) R
  refine ⟨B+5,by omega,by rwa [show (B+5)%5=B%5 by omega],?_⟩
  intro i j a b
  let D := 2^i*3^j
  have one : 1 ≤ D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have upper : D ≤ 6^k := by
    rw [show 6^k=2^k*3^k by rw [← Nat.mul_pow]]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s,t⟩ := p i j a b
  have prior (q : Nat) (lo : 1 ≤ q) (hi : q ≤ 4) : ¬ Win (place (B+5) i j-q) := by
    rw [show place (B+5) i j-q=place B i j+(5*D-q) by
      change D*(B+5)-q=D*B+(5*D-q)
      rw [Nat.mul_add,Nat.mul_comm D 5]
      omega]
    intro w
    by_cases e : (5*D-q)%5=1 ∨ (5*D-q)%5=4
    · exact w.1 ((s _ (by omega)).mpr e)
    · exact w.2 ((t _ (by omega)).mpr (by omega))
  exact ⟨⟨prior 1 (by decide) (by decide),prior 2 (by decide) (by decide),
    prior 3 (by decide) (by decide)⟩,prior 4 (by decide) (by decide)⟩

def Squares (allowed P : Nat → Prop) :=
  ∀ k, ∃ x, 4 ≤ x ∧ allowed (x%5) ∧ Everywhere P x (k+1)

private theorem from_wins (p : Squares allowed Win) : JointWeight allowed := by
  intro k
  obtain ⟨x,_,r,h⟩ := p k
  obtain ⟨a,b⟩ := high h
  exact ⟨place x k k,by rwa [topmod],Nat.lt_of_le_of_lt (depth k) a,
    Nat.lt_of_le_of_lt (depth k) b⟩

theorem four_iff (allowed : Nat → Prop) : JointWeight allowed ↔ Squares allowed Four := by
  constructor
  · intro h k
    exact from_weights h k 0
  · intro h
    apply from_wins
    intro k
    obtain ⟨x,l,r,p⟩ := h k
    exact ⟨x,l,r,Four.win l p⟩

theorem three_iff (allowed : Nat → Prop) : JointWeight allowed ↔ Squares allowed Three := by
  constructor
  · intro h k
    obtain ⟨x,l,r,p⟩ := from_weights h k 0
    exact ⟨x,l,r,fun i j a b => (p i j a b).1⟩
  · intro h
    apply from_wins
    intro k
    obtain ⟨x,l,r,p⟩ := h (k+1)
    exact ⟨x,l,r,Three.win l p⟩

theorem wins_iff (allowed : Nat → Prop) : JointWeight allowed ↔ Squares allowed Win := by
  refine ⟨?_,from_wins⟩
  intro h k
  obtain ⟨x,l,r,p⟩ := from_weights h k 0
  exact ⟨x,l,r,Four.win l p⟩

theorem mistakes (hx : 10 ≤ x) (h : Everywhere Win x (k+1)) :
    ∃ a, 4 ≤ a ∧ place x k k=a+2+5*Grid.radius k ∧ Shared a (Grid.radius k) := by
  have size : 5*Grid.radius k+6 ≤ place x k k := by
    have q := Grid.radius_eq k
    rw [Nat.pow_succ] at q
    have p := Nat.pow_le_pow_left (by decide : 2 ≤ 6) k
    have t := Nat.mul_le_mul_left (6^k) hx
    rw [Nat.mul_comm _ 10] at t
    rw [place,← Nat.mul_pow,show 2*3=6 by decide]
    omega
  let a := place x k k-2-5*Grid.radius k
  have lo : 4 ≤ a := by unfold a; omega
  have e : place x k k=a+2+5*Grid.radius k := by unfold a; omega
  obtain ⟨p,q⟩ := clear h
  exact ⟨a,lo,e,shared_of_corridors lo e
    (Grid.corridor (by decide) (by decide) Grid.good_five (dvd x k) p)
    (Grid.corridor (by decide) (by decide) Grid.good_five (dvd x k) q)⟩

end IMark.Long.SevenGrid.Left
