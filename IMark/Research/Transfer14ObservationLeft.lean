import IMark.Research.Transfer14ObservationCopy

/-!
# A left neighbour propagates in two directions

Write Z for a true zero and A for the observation at offset two.
At a sufficiently divisible centre x marked by A, a zero immediately
to its left forces a zero at x/2. A small horizontal string of marks
also forces zeros eight places back. These two facts give the moves
x → x/6 and x/3 → x/2 for the left neighbour.
-/

namespace IMark.Long.Rank.Observation.Left

open IMark.Long.Tracks

abbrev Z (x : Nat) := value 1 4 x = 0
abbrev A (x : Nat) := Mark 1 4 x
abbrev D (x : Nat) := Z (x-1)

variable {x y : Nat}

private theorem sub (h : Z x) (e : y+1 = x ∨ y+4 = x) : ¬ Z y := by
  rcases e with rfl|rfl
  · exact fun z => add_u_ne (by decide) z h
  · exact fun z => add_v_ne (by decide) z h

private theorem half (h : Z x) (e : 2*y = x) (p : 0 < y) : ¬ Z y :=
  quotient_ne (.inl rfl) p (e.symm ▸ h)

private theorem third (h : Z x) (e : 3*y = x) (p : 0 < y) : ¬ Z y :=
  quotient_ne (.inr rfl) p (e.symm ▸ h)

private theorem plain (p : 4 ≤ x) (a : ¬ Z (x-4)) (b : ¬ Z (x-1))
    (d : ¬ 2 ∣ x) (t : ¬ 3 ∣ x) : Z x :=
  (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) p).mpr
    ⟨a,b,fun h => (gate_dvd h).elim d t⟩

private theorem gate (p : 4 ≤ x) (z : ¬ Z x) (a : ¬ Z (x-4)) (b : ¬ Z (x-1)) :
    (2 ∣ x ∧ Z (x/2)) ∨ (3 ∣ x ∧ Z (x/3)) :=
  gate_cases (gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) p z a b)

private theorem basic (p : 6 ≤ x) (d : 6 ∣ x) (a : A x) :
    ¬ Z (x-2) ∧ (Z x ∨ Z (x-3)) ∧ ¬ Z (x-4) := by
  change Z (x+2) at a
  have two : ¬ Z (x-2) := sub a (by omega)
  have either : Z x ∨ Z (x-3) := by
    by_cases z : Z x
    · exact Or.inl z
    right
    by_cases s : Z (x-3)
    · exact s
    exact False.elim (sub a (y := x+1) (by omega)
      (plain (by omega) (by rwa [show x+1-4 = x-3 by omega])
        (by simpa using z) (by omega) (by omega)))
  refine ⟨two,either,?_⟩
  exact either.elim (fun z => sub z (by omega)) (fun z => sub z (by omega))

private theorem split (p : 12 ≤ x) (d : 12 ∣ x) (a : A x) (b : A (x/2)) :
    Z (x-5) ∨ Z (x-8) := by
  have z := (basic (by omega) (by omega) a).2.2
  have e := (basic (by omega) (by omega) b).1
  by_cases l : Z (x-5)
  · exact Or.inl l
  right
  by_cases r : Z (x-8)
  · exact r
  rcases gate (by omega) z (by rwa [show x-4-4 = x-8 by omega])
      (by rwa [show x-4-1 = x-5 by omega]) with ⟨_,h⟩|⟨_,_⟩
  · exact False.elim (e (by rwa [show x/2-2 = (x-4)/2 by omega]))
  · omega

/-- The left neighbour forces both a hit six positions back and a
hit at the centre on the half row. -/
theorem left (p : 12 ≤ x) (d : 12 ∣ x) (a : A x) (b : A (x/2)) (l : D x) :
    Z (x-6) ∧ Z (x/2) := by
  have five : ¬ Z (x-5) := sub l (by omega)
  have eight := (split p d a b).resolve_left five
  have six : Z (x-6) := by
    by_cases s : Z (x-6)
    · exact s
    exact False.elim (five (plain (by omega) (sub eight (by omega))
      (by rwa [show x-5-1 = x-6 by omega]) (by omega) (by omega)))
  exact ⟨six,((basic (by omega) (by omega) b).2.1).resolve_right
    (half six (by omega) (by omega))⟩

/-- In the presence of two marks the centre obeys the NOR rule. -/
theorem centre (p : 12 ≤ x) (d : 12 ∣ x) (a : A x) (b : A (x/2)) :
    Z x ↔ ¬ Z (x/2) ∧ ¬ Z (x/3) := by
  constructor
  · intro z
    exact ⟨half z (by omega) (by omega),third z (by omega) (by omega)⟩
  rintro ⟨m,n⟩
  by_cases z : Z x
  · exact z
  rcases gate (by omega) z (basic (by omega) (by omega) a).2.2
      (fun l => m (left p d a b l).2) with ⟨_,t⟩|⟨_,t⟩
  · exact False.elim (m t)
  · exact False.elim (n t)

/-- One more horizontal mark fixes the bit at offset minus eight. -/
theorem eight (p : 24 ≤ x) (d : 24 ∣ x) (a : A x) (b : A (x/2)) (c : A (x/4)) :
    Z (x-8) := by
  by_cases e : Z (x-8)
  · exact e
  have five := (split (by omega) (by omega) a b).resolve_right e
  have twelve : Z (x-12) := by
    by_cases t : Z (x-12)
    · exact t
    rcases gate (by omega) e (by rwa [show x-8-4 = x-12 by omega])
        (sub five (by omega)) with ⟨_,h⟩|⟨_,_⟩
    · exact False.elim ((basic (by omega) (by omega) b).2.2
        (by rwa [show x/2-4 = (x-8)/2 by omega]))
    · omega
  have eleven : ¬ Z (x-11) := fun z => sub z (by omega) twelve
  have seven : Z (x-7) := plain (by omega)
    (by rwa [show x-7-4 = x-11 by omega]) (by rwa [show x-7-1 = x-8 by omega])
    (by omega) (by omega)
  have two := (basic (by omega) (by omega) a).1
  rcases gate (by omega) two (sub five (by omega)) (fun z => sub z (by omega) seven)
      with ⟨_,h⟩|⟨_,_⟩
  · have l : D (x/2) := by unfold D; rwa [show x/2-1 = (x-2)/2 by omega]
    have s := (left (by omega) (by omega) b
      (by rwa [show x/2/2 = x/4 by omega]) l).1
    exact False.elim (half twelve (by omega) (by omega) s)
  · omega

theorem forward (p : 48 ≤ x) (d : 48 ∣ x) (a : A x) (b : A (x/2))
    (c : A (x/4)) (f : A (x/8)) (l : D x) : D (x/6) := by
  have s := (left (by omega) (by omega) a b l).1
  have t : ¬ Z (x/2-3) := half s (by omega) (by omega)
  have z := eight (by omega) (by omega) b (by rwa [show x/2/2 = x/4 by omega])
    (by rwa [show x/2/4 = x/8 by omega])
  have seven : ¬ Z (x/2-7) := fun q => sub q (by omega) z
  rcases gate (by omega) t (by rwa [show x/2-3-4 = x/2-7 by omega])
      (by rw [show x/2-3-1 = x/2-4 by omega]; exact (basic (by omega) (by omega) b).2.2)
      with ⟨_,_⟩|⟨_,h⟩
  · omega
  · unfold D
    rwa [show x/6-1 = (x/2-3)/3 by omega]

/-- In the second direction only the mark on the current row is used. -/
theorem backward (p : 12 ≤ x) (d : 6 ∣ x) (a : A x) (l : D (x/3)) : D (x/2) := by
  have three : ¬ Z (x-3) := fun z => third z (by omega) (by omega) l
  have h := basic (by omega) d a
  have z := h.2.1.resolve_right three
  have one : ¬ Z (x-1) := sub z (by omega)
  have five : Z (x-5) := by
    by_cases t : Z (x-5)
    · exact t
    exact False.elim (one (plain (by omega)
      (by rwa [show x-1-4 = x-5 by omega])
      (by rw [show x-1-1 = x-2 by omega]; exact h.1) (by omega) (by omega)))
  rcases gate (by omega) h.1 (sub five (by omega))
      (by rwa [show x-2-1 = x-3 by omega]) with ⟨_,t⟩|⟨_,_⟩
  · unfold D
    rwa [show x/2-1 = (x-2)/2 by omega]
  · omega

/-- Two neighbour bits decide the entire eight-place left margin. -/
theorem margin (p : 24 ≤ x) (d : 24 ∣ x) (a : A x) (b : A (x/2)) (c : A (x/4)) :
    ¬ Z (x-2) ∧ (Z (x-3) ↔ ¬ D (x/3)) ∧ ¬ Z (x-4) ∧
    (Z (x-5) ↔ ¬ D x) ∧ (Z (x-6) ↔ D x) ∧ ¬ Z (x-7) ∧ Z (x-8) := by
  have h := basic (by omega) (by omega) a
  have e := eight p d a b c
  have s : ¬ Z (x-7) := fun z => sub z (by omega) e
  have five : Z (x-5) ↔ ¬ D x := by
    refine ⟨fun z l => sub l (by omega) z,?_⟩
    intro l
    by_cases z : Z (x-5)
    · exact z
    exact False.elim (l (plain (by omega) (by rwa [show x-1-4 = x-5 by omega])
      (by rw [show x-1-1 = x-2 by omega]; exact h.1) (by omega) (by omega)))
  refine ⟨h.1,⟨fun z => third z (by omega) (by omega),?_⟩,h.2.2,five,⟨?_,
    fun l => (left (by omega) (by omega) a b l).1⟩,s,e⟩
  · intro l
    by_cases z : Z (x-3)
    · exact z
    rcases gate (by omega) z (by rwa [show x-3-4 = x-7 by omega])
        (by rw [show x-3-1 = x-4 by omega]; exact h.2.2) with ⟨_,_⟩|⟨_,t⟩
    · omega
    · exact False.elim (l (by unfold D; rwa [show x/3-1 = (x-3)/3 by omega]))
  · intro z
    by_cases l : D x
    · exact l
    exact False.elim (sub (five.mpr l) (by omega) z)

/-- The centre is constant on diagonals wherever the four local NOR
relations at x, x/2, x/3 and x/6 are available. -/
theorem diagonal (p : 72 ≤ x) (d : 72 ∣ x) (a : A x) (b : A (x/2))
    (c : A (x/4)) (e : A (x/3)) (f : A (x/6)) (g : A (x/12)) :
    Z x ↔ Z (x/6) := by
  have r := centre (by omega) (by omega) a b
  have s := centre (by omega) (by omega) b (by rwa [show x/2/2 = x/4 by omega])
  have t := centre (by omega) (by omega) e (by rwa [show x/3/2 = x/6 by omega])
  have w := centre (by omega) (by omega) f (by rwa [show x/6/2 = x/12 by omega])
  rw [show x/2/3 = x/6 by omega] at s
  rw [show x/3/2 = x/6 by omega] at t
  constructor
  · intro z
    by_cases q : Z (x/6)
    · exact q
    have l : Z (x/2/2) := by
      by_cases y : Z (x/2/2)
      · exact y
      exact False.elim ((r.mp z).1 (s.mpr ⟨y,q⟩))
    have m : Z (x/3/3) := by
      by_cases y : Z (x/3/3)
      · exact y
      exact False.elim ((r.mp z).2 (t.mpr ⟨q,y⟩))
    exact w.mpr ⟨third l (by omega) (by omega),half m (by omega) (by omega)⟩
  · intro z
    exact r.mpr ⟨fun h => (s.mp h).2 z,fun h => (t.mp h).1 z⟩

end IMark.Long.Rank.Observation.Left
