import IMark.Research.FifthStairRates14Reduced

/-!
# All eventual affine estimates of the first staircase

Integers allow a negative best constant at the lower endpoint. The
single signed error is v*F(a)-u*a. The lower inequality uses its
negative. At the optimal slopes, the sharp constants work globally
and cannot be improved after discarding any finite prefix.
-/

namespace IMark.Driven.Fifth.Stair.First

def err (F : Nat → Nat) (u v a : Nat) : Int :=
  ((v*F a : Nat) : Int) - ((u*a : Nat) : Int)

def EventualUpper (F : Nat → Nat) (u v : Nat) (B : Int) : Prop :=
  ∃ A, ∀ a, A ≤ a → err F u v a ≤ B

def EventualLower (F : Nat → Nat) (u v : Nat) (B : Int) : Prop :=
  ∃ A, ∀ a, A ≤ a → -err F u v a ≤ B

variable {d P Q C : Nat} {F : Nat → Nat}

private theorem drift {u v : Nat} (lt : u < v) (a : Nat) : u*a+a ≤ v*a := by
  have := Nat.mul_le_mul_right a (show u+1 ≤ v from lt)
  rwa [Nat.succ_mul] at this

private theorem cross_error (F : Nat → Nat) (P Q u v a : Nat) :
    (Q : Int)*err F u v a + ((u*Q*a : Nat) : Int) =
      (v : Int)*err F P Q a + ((P*v*a : Nat) : Int) := by
  unfold err
  grind

namespace UpperData

theorem optimal (D : UpperData d F P Q C) (A : Nat) (B : Int) :
    (∀ a, A ≤ a → err F P Q a ≤ B) ↔ (C : Int) ≤ B := by
  constructor
  · intro ok
    obtain ⟨a,ha,at_peak⟩ := D.hit A
    have h := ok a ha
    unfold err at h
    omega
  intro ok a _
  have := D.bound a
  unfold err
  omega

theorem equality (D : UpperData d F P Q C) (a : Nat) :
    err F P Q a = (C : Int) ↔ Peak d a := by
  rw [← D.sharp]
  unfold err
  omega

private theorem scaled (D : UpperData d F P Q C) (u v a : Nat) :
    (Q : Int)*err F u v a + ((u*Q*a : Nat) : Int) ≤
      ((v*C : Nat) : Int) + ((P*v*a : Nat) : Int) := by
  have h : err F P Q a ≤ (C : Int) := (D.optimal 0 C).mpr (by omega) a (by omega)
  have e := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg v)
  rw [Int.ofNat_mul_ofNat] at e
  rw [cross_error F P Q u v a]
  omega

private theorem scaled_hit (D : UpperData d F P Q C) (u v a : Nat) (hit : Q*F a = P*a+C) :
    (Q : Int)*err F u v a + ((u*Q*a : Nat) : Int) =
      ((v*C : Nat) : Int) + ((P*v*a : Nat) : Int) := by
  rw [cross_error F P Q u v a,(D.equality a).mpr ((D.sharp a).mp hit),
    Int.ofNat_mul_ofNat]

/-- At a steeper slope every signed intercept works eventually. At the
critical slope the scale of the two denominators must be respected. -/
theorem eventually_iff (D : UpperData d F P Q C) (u v : Nat) (B : Int) :
    EventualUpper F u v B ↔
      P*v < u*Q ∨ (P*v = u*Q ∧ ((v*C : Nat) : Int) ≤ (Q : Int)*B) := by
  have pos : 0 < (Q : Int) := by have := D.positive;omega
  constructor
  · rintro ⟨A,ok⟩
    obtain ⟨a,large,hit⟩ := D.hit (A+((Q : Int)*B).toNat+1)
    have b := Int.mul_le_mul_of_nonneg_left (ok a (by omega)) (Int.natCast_nonneg Q)
    have e := D.scaled_hit u v a hit
    by_cases lt : P*v < u*Q
    · exact .inl lt
    by_cases eq : P*v = u*Q
    · rw [eq] at e
      exact .inr ⟨eq,by omega⟩
    have := drift (show u*Q < P*v by omega) a
    omega
  rintro (lt|⟨eq,ok⟩)
  · refine ⟨(((v*C : Nat) : Int) - (Q : Int)*B).toNat,?_⟩
    intro a large
    have := D.scaled u v a
    have := drift lt a
    exact Int.le_of_mul_le_mul_left (by omega) pos
  refine ⟨0,?_⟩
  intro a _
  have h := D.scaled u v a
  rw [eq] at h
  exact Int.le_of_mul_le_mul_left (by omega) pos

/-- Characterize the repository's two-sided sharp-slope certificate,
including every rescaling of the rational endpoint. -/
theorem joint_iff (D : UpperData d F P Q C) (u v B : Nat) :
    Joint.Upper F u v B ↔ 0 < v ∧ P*v = u*Q ∧ v*C ≤ Q*B := by
  have pos : 0 < (Q : Int) := by have := D.positive;omega
  constructor
  · intro joint
    have global : EventualUpper F u v (B : Int) := by
      refine ⟨0,fun a _ => ?_⟩
      have := joint.2.1 a
      unfold err
      omega
    rcases (D.eventually_iff u v B).mp global with lt|⟨eq,le⟩
    · obtain ⟨a,large,low⟩ := joint.2.2 (v*C+Q*B+1)
      have near : -(B : Int) ≤ err F u v a := by unfold err;omega
      have b := Int.mul_le_mul_of_nonneg_left near (Int.natCast_nonneg Q)
      rw [Int.mul_neg,Int.ofNat_mul_ofNat] at b
      have := D.scaled u v a
      have := drift lt a
      omega
    rw [Int.ofNat_mul_ofNat] at le
    exact ⟨joint.1,eq,by omega⟩
  rintro ⟨positive,eq,le⟩
  refine ⟨positive,?_,?_⟩
  · intro a
    have h := D.scaled u v a
    rw [eq] at h
    have b : err F u v a ≤ (B : Int) :=
      Int.le_of_mul_le_mul_left (by rw [Int.ofNat_mul_ofNat];omega) pos
    unfold err at b
    omega
  intro A
  obtain ⟨a,ha,hit⟩ := D.hit A
  have h := D.scaled_hit u v a hit
  rw [eq] at h
  have b : 0 ≤ err F u v a := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];omega) pos
  unfold err at b
  exact ⟨a,ha,by omega⟩

end UpperData

theorem lower_optimal (hd : 6 ≤ d) (form : Formula14 d F) (v A : Nat) (B : Int) :
    (∀ a, A ≤ a → -err F 0 v a ≤ B) ↔ -((v*bottom d : Nat) : Int) ≤ B := by
  constructor
  · intro h
    obtain ⟨a,ha,e,_⟩ := adjacent_extrema hd form A
    simpa [err,e] using h a ha
  intro ok a _
  have := Nat.mul_le_mul_left v (lower_bound hd form a)
  unfold err
  rw [Nat.zero_mul]
  omega

theorem lower_equality (hd : 6 ≤ d) (form : Formula14 d F) {v : Nat} (pos : 0 < v) (a : Nat) :
    -err F 0 v a = -((v*bottom d : Nat) : Int) ↔ Trough d a := by
  rw [← bottom_iff hd form]
  unfold err
  rw [Nat.zero_mul]
  constructor
  · intro e
    exact Nat.mul_left_cancel pos (by omega)
  intro e
  rw [e]
  omega

theorem eventual_lower_iff (hd : 6 ≤ d) (form : Formula14 d F) (u v : Nat) (B : Int) :
    EventualLower F u v B ↔ u = 0 ∧ -((v*bottom d : Nat) : Int) ≤ B := by
  constructor
  · rintro ⟨A,ok⟩
    by_cases z : u = 0
    · subst u
      exact ⟨rfl,(lower_optimal hd form v A B).mp ok⟩
    obtain ⟨a,large,e,_⟩ := adjacent_extrema hd form
      (A+(B+((v*bottom d : Nat) : Int)).toNat+1)
    have b := ok a (by omega)
    unfold err at b
    rw [e] at b
    have := Nat.le_mul_of_pos_left a (show 0 < u by omega)
    omega
  rintro ⟨rfl,ok⟩
  exact ⟨0,(lower_optimal hd form v 0 B).mpr ok⟩

theorem lower_joint_iff (hd : 6 ≤ d) (form : Formula14 d F) (u v B : Nat) :
    Joint.Lower F u v B ↔ 0 < v ∧ u = 0 ∧ v*bottom d ≤ B := by
  constructor
  · intro joint
    have global : EventualLower F u v (B : Int) := by
      refine ⟨0,fun a _ => ?_⟩
      have := joint.2.1 a
      unfold err
      omega
    have zero := ((eventual_lower_iff hd form u v B).mp global).1
    subst u
    obtain ⟨a,_,h⟩ := joint.2.2 0
    have := Nat.mul_le_mul_left v (lower_bound hd form a)
    rw [Nat.zero_mul] at h
    exact ⟨joint.1,rfl,by omega⟩
  rintro ⟨pos,rfl,le⟩
  refine ⟨pos,by simp,?_⟩
  intro A
  obtain ⟨a,ha,e,_⟩ := adjacent_extrema hd form A
  exact ⟨a,ha,by rw [e,Nat.zero_mul];omega⟩

end IMark.Driven.Fifth.Stair.First
