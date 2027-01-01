import IMark.Research.Transfer14ObservationFan

/-!
# Two samples per power of three suffice for quiet opening returns

Write Pair x for zeros at x−3 and x−5 in (1,4). Two successive
pairs give the right-hand mark at the larger centre. Three pairs
give a pair at half the middle centre. The arguments use only
the genuine game recurrence.
-/

namespace IMark.Long.Rank.Observation.Left

open IMark.Long.Tracks

def Pair (x : Nat) := Z (x-3) ∧ Z (x-5)

variable {x y i j k r s : Nat}

private theorem previous (z : Z x) (e : y+1 = x ∨ y+4 = x) : ¬ Z y := by
  rcases e with rfl|rfl
  · exact fun h => add_u_ne (by decide) h z
  · exact fun h => add_v_ne (by decide) h z

private theorem forbid (h : Z x) (a : 3*y = x) (b : 0 < y) : ¬ Z y :=
  quotient_ne (.inr rfl) b (a.symm ▸ h)

private theorem forced (p : 4 ≤ x) (a : ¬ Z (x-4)) (b : ¬ Z (x-1))
    (d : ¬ 2 ∣ x) (t : ¬ 3 ∣ x) : Z x :=
  (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) p).mpr
    ⟨a,b,fun h => (gate_dvd h).elim d t⟩

theorem Pair.quiet (a : Pair x) (p : 5 ≤ x) : ¬ D x := fun z => previous z (by omega) a.2

/-- The four negative tests force the half-row hit. In particular,
a hit ten heaps back would exclude both predecessors of x−7. -/
theorem Pair.near (a : Pair x) (b : Pair (x/3)) (p : 18 ≤ x) (d : 6 ∣ x) :
    Z (x/2-3) := by
  have seven : ¬ Z (x-7) := previous a.1 (by omega)
  have six : ¬ Z (x-6) := previous a.2 (by omega)
  have ten : ¬ Z (x-10) := by
    intro z
    have eleven : ¬ Z (x-11) := previous z (by omega)
    have fifteen : ¬ Z (x-15) := fun h => forbid h (by omega) (by omega) b.2
    have twelve : Z (x-12) := by
      by_cases h : Z (x-12)
      · exact h
      exact False.elim (eleven (forced (by omega)
        (by rwa [show x-11-4 = x-15 by omega])
        (by rwa [show x-11-1 = x-12 by omega]) (by omega) (by omega)))
    exact seven (forced (by omega) (by rwa [show x-7-4 = x-11 by omega])
      (fun h => previous h (by omega) twelve) (by omega) (by omega))
  have h := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4) (by omega) six
    (by rwa [show x-6-4 = x-10 by omega]) (by rwa [show x-6-1 = x-7 by omega])
  rcases gate_cases h with ⟨_,z⟩|⟨_,z⟩
  · rwa [show x/2-3 = (x-6)/2 by omega]
  · exact False.elim (previous z (by omega) b.1)

/-- Two consecutive pairs already imply the right-hand mark. -/
theorem Pair.mark (a : Pair x) (b : Pair (x/3)) (p : 18 ≤ x) (d : 6 ∣ x) : A x := by
  have z := a.near b p d
  change Z (x+2)
  apply (real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4) (by omega : 4 ≤ x+2)).mpr
  refine ⟨fun h => previous h (by omega) a.1,fun h => previous h (by omega) a.1,?_⟩
  intro g
  rcases gate_cases g with ⟨_,h⟩|⟨_,_⟩
  · exact previous h (by omega) z
  · omega

/-- The pair propagates from three ternary samples to the half row. -/
theorem Pair.divide (a : Pair x) (b : Pair (x/3)) (c : Pair (3*x))
    (p : 18 ≤ x) (d : 12 ∣ x) : Pair (x/2) := by
  have z := a.near b p (by omega)
  have t := c.near (by simpa using a) (by omega) (by omega)
  have one : ¬ Z (x/2-1) := forbid t (by omega) (by omega)
  refine ⟨z,?_⟩
  by_cases h : Z (x/2-5)
  · exact h
  exact False.elim (one (forced (by omega)
    (by rwa [show x/2-1-4 = x/2-5 by omega])
    (fun h => previous h (by omega) z) (by omega) (by omega)))

open GrowthSquare (place pos up_two up_three)

/-- Only one column is tested, with exactly 3k+2 pairs. -/
structure Line (x k : Nat) : Prop where
  positive : 0 < x
  pairs : ∀ j, j ≤ 3*k+1 → Pair (place x (k+3) (j+1))

def Calm (x k : Nat) : Prop :=
  0 < x ∧ ∀ i j, i ≤ k → j ≤ k → A (place x i j) ∧ ¬ D (place x i j)

private theorem aligned (h : 0 < x) (i j : Nat) :
    24 ≤ place x (i+3) (j+1) ∧ 24 ∣ place x (i+3) (j+1) := by
  rw [up_two,up_two,up_two,up_three]
  have := pos h i j
  omega

private theorem half_eq (x i j : Nat) : place x (i+1) j / 2 = place x i j := by
  rw [up_two]
  omega

private theorem third_eq (x i j : Nat) : place x i (j+1) / 3 = place x i j := by
  rw [up_three]
  omega

private theorem shift (x i j r s : Nat) :
    place (place x i j) r s = place x (i+r) (j+s) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

/-- Each step towards smaller powers of two loses one point at each
end of the vertical interval. -/
theorem Line.fill (h : Line x k) (r : Nat) (hi : i+r = k)
    (lo : r ≤ j) (upper : j+r ≤ 3*k+1) : Pair (place x (i+3) (j+1)) := by
  induction r generalizing i j with
  | zero =>
    rw [show i = k by omega]
    exact h.pairs j (by omega)
  | succ r ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have a := ih (i := i+1) (j := j+1) (by omega) (by omega) (by omega)
    have b := ih (i := i+1) (j := j) (by omega) (by omega) (by omega)
    have c := ih (i := i+1) (j := j+1+1) (by omega) (by omega) (by omega)
    rw [up_three] at c
    have e := aligned h.positive (i+1) (j+1)
    have z := a.divide (by rwa [third_eq]) c (by omega) (by omega)
    change Pair (place x (i+3+1) (j+1+1)/2) at z
    rwa [half_eq] at z

theorem Line.square (h : Line x k) : Calm (place x 3 (k+2)) k := by
  refine ⟨pos h.positive _ _,?_⟩
  intro i j hi hj
  rw [shift,Nat.add_comm 3,show k+2+j = k+j+1+1 by omega]
  have a := h.fill (i := i) (j := k+j+1) (k-i) (by omega) (by omega) (by omega)
  have b := h.fill (i := i) (j := k+j) (k-i) (by omega) (by omega) (by omega)
  have p := aligned h.positive i (k+j+1)
  exact ⟨a.mark (by rwa [third_eq]) (by omega) (by omega),a.quiet (by omega)⟩

theorem Calm.line (h : Calm x (3*k+3)) : Line x k := by
  refine ⟨h.1,?_⟩
  intro j hj
  have a := h.2 (k+3) (j+1) (by omega) (by omega)
  have b := h.2 (k+2) (j+1) (by omega) (by omega)
  have c := h.2 (k+1) (j+1) (by omega) (by omega)
  have f := h.2 (k+3) j (by omega) (by omega)
  have e := aligned h.1 k j
  have q := margin e.1 e.2 a.1 (by rw [half_eq]; exact b.1)
    (by rw [show ∀ t : Nat, t/4=t/2/2 by omega,half_eq,half_eq]; exact c.1)
  exact ⟨q.2.1.mpr (by rw [third_eq]; exact f.2),q.2.2.2.1.mpr a.2⟩

theorem Sample.calm (h : Sample false x k) : Calm x k := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le k) h.1,?_⟩
  intro i j hi hj
  obtain ⟨p,d⟩ := h.2 i j hi hj
  exact ⟨(p 2 (by decide) (by omega)).mpr (by decide +kernel),d⟩

theorem Calm.sample (h : Calm x (2*k+2)) : Sample false (place x (k+2) (k+1)) k := by
  have size : k < 2^(k+1) :=
    Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide : 1 < 2))
  refine ⟨?_,?_⟩
  · unfold place
    have z : 0 < 3^(k+1) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ 2 (k+1)]
    exact Nat.lt_of_lt_of_le size (Nat.le_trans (by omega : 2^(k+1) ≤ 2^(k+1)*2)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ z) (Nat.le_mul_of_pos_right _ h.1)))
  intro i j hi hj
  have rect : Rectangle 1 4 (place x i j) (k+1) := by
    intro r s hr hs
    change A (place (place x i j) r s)
    rw [shift]
    exact (h.2 _ _ (by omega) (by omega)).1
  have copy := rect.copy (.inl ⟨rfl,rfl⟩)
  change Prefix 1 4 (place (place x i j) (k+2) (k+1)) (2^(k+1)*4) at copy
  rw [shift,Nat.add_comm i,Nat.add_comm j] at copy
  change Prefix 1 4 _ _ ∧ ¬ D (place (place x (k+2) (k+1)) i j)
  rw [shift]
  exact ⟨fun t a b => copy t a (by omega),(h.2 _ _ (by omega) (by omega)).2⟩

/-- A one-dimensional test for the quiet alternative. -/
theorem line_iff : (∀ k, ∃ x, Line x k) ↔ Family false := by
  constructor
  · intro h k
    obtain ⟨x,p⟩ := h (2*k+2)
    exact ⟨_,p.square.sample⟩
  intro h k
  obtain ⟨x,p⟩ := h (3*k+3)
  exact ⟨x,p.calm.line⟩

end IMark.Long.Rank.Observation.Left
