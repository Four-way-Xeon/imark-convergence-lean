import IMark.Research.GapExpansion

/-!
# Exact waiting bounds from two rounded divisions

A hit n projects to m after division by d if m is another hit in
[floor(n/d), floor(n/d)+K]. If hits are arbitrarily late and each hit
projects under both 2 and 3, then all gaps are bounded. A preliminary
bound follows by repeated projection through smooth factors.
Once any finite bound is known, even a single projection inequality
sharpens it to floor(d*K/(d-1)). The joint bound is attained.
-/

namespace IMark.Gaps

open IMark.Long.OffsetGrid

variable {B : Nat → Bool} {d x K L r s : Nat}

/-- Only starting points obtained by dividing a hit are tested. -/
def Projects (B : Nat → Bool) (d K : Nat) : Prop :=
  ∀ n, B n = true → ∃ m, n/d ≤ m ∧ m ≤ n/d+K ∧ B m = true

/-- Arbitrarily late hits with an arbitrarily long gap at their quotient. -/
def Far (B : Nat → Bool) (d : Nat) :=
  ∀ K A, ∃ n, A < n ∧ B n = true ∧ ∀ m, n/d ≤ m → m ≤ n/d+K → B m = false

theorem no_projection_iff : (¬ ∃ K, Projects B d K) ↔ Far B d := by
  constructor
  · intro no K A
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨K+A,?_⟩
    intro n hit
    by_cases early : n ≤ A
    · exact ⟨n,Nat.div_le_self _ _,by have := Nat.zero_le (n/d); omega,hit⟩
    apply Classical.byContradiction
    intro miss
    exact bad ⟨n,by omega,hit,fun m lo hi =>
      Bool.eq_false_iff.mpr (fun yes => miss ⟨m,lo,by omega,yes⟩)⟩
  rintro far ⟨K,h⟩
  obtain ⟨n,_,hit,miss⟩ := far K 0
  obtain ⟨m,lo,hi,yes⟩ := h n hit
  rw [miss _ lo hi] at yes
  contradiction

theorem Far.late (gap : Far B d) : Late B := by
  intro A
  obtain ⟨n,lo,hit,_⟩ := gap 0 A
  exact ⟨n,by omega,hit⟩

theorem Bounded.projects (h : Bounded B r) (d : Nat) : Projects B d r :=
  fun n _ => h (n/d)

theorem Bounded.widen (h : Bounded B r) (le : r ≤ s) : Bounded B s := by
  intro a
  obtain ⟨n,lo,hi,hit⟩ := h a
  exact ⟨n,lo,by omega,hit⟩

/-- Apply any existing bound at d*a before projecting the resulting hit. -/
theorem Bounded.improve (h : Bounded B r) (hd : 1 < d) (p : Projects B d K) :
    Bounded B (r/d+K) := by
  intro a
  obtain ⟨n,lo,hi,hit⟩ := h (d*a)
  obtain ⟨m,low,up,yes⟩ := p _ hit
  have pos : 0 < d := by omega
  have left : a ≤ n/d := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have right : n/d ≤ (d*a+r)/d := Nat.div_le_div_right hi
  rw [Nat.add_comm (d*a),Nat.add_mul_div_left _ _ pos] at right
  exact ⟨m,by omega,by omega,yes⟩

/-- A single projection bound suffices once boundedness is known. -/
theorem Bounded.tighten (h : Bounded B r) (hd : 1 < d) (p : Projects B d K) :
    Bounded B (d*K/(d-1)) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases le : r ≤ d*K/(d-1)
    · exact h.widen le
    have strict := (Nat.div_lt_iff_lt_mul (by omega : 0 < d-1)).mp
      (Nat.lt_of_not_ge le)
    have small : r/d+K < r := by
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      rw [Nat.add_mul,Nat.mul_comm K d]
      have eq : r*d = r*(d-1)+r := by
        rw [← Nat.mul_succ,show (d-1).succ = d by omega]
      have := Nat.div_mul_le_self r d
      omega
    exact ih _ small (h.improve hd p)

private def NearHit (B : Nat → Bool) (W x : Nat) :=
  ∃ n, x ≤ n ∧ n ≤ x+W ∧ B n = true

private theorem project (two : Projects B 2 K) (three : Projects B 3 L)
    (hd : Factor d) (h : NearHit B (2*(K+L)) x) : NearHit B (2*(K+L)) (x/d) := by
  induction hd generalizing x with
  | one => simpa using h
  | @two d _ ih =>
    rw [← Nat.div_div_eq_div_mul]
    apply ih
    obtain ⟨n,lo,hi,hit⟩ := h
    obtain ⟨m,low,up,yes⟩ := two _ hit
    exact ⟨m,by omega,by omega,yes⟩
  | @three d _ ih =>
    rw [← Nat.div_div_eq_div_mul]
    apply ih
    obtain ⟨n,lo,hi,hit⟩ := h
    obtain ⟨m,low,up,yes⟩ := three _ hit
    exact ⟨m,by omega,by omega,yes⟩

private theorem rough (late : Late B) (two : Projects B 2 K) (three : Projects B 3 L) :
    Bounded B (2*(K+L)) := by
  have pos (x : Nat) (hx : 0 < x) : NearHit B (2*(K+L)) x := by
    obtain ⟨T,cover⟩ := cover_powers (by decide : 0 < 1) hx (by decide : 0 < 1)
    obtain ⟨n,large,hit⟩ := late T
    obtain ⟨d,f,lo,hi⟩ := cover _ large
    simp only [Nat.pow_one,Nat.one_mul] at lo hi
    have a : x ≤ n/d := (Nat.le_div_iff_mul_le f.pos).mpr (by rwa [Nat.mul_comm])
    have b : n/d < x+1 := (Nat.div_lt_iff_lt_mul f.pos).mpr (by rwa [Nat.mul_comm])
    have h := project (x := n) two three f ⟨n,Nat.le_refl _,by omega,hit⟩
    rwa [show n/d = x by omega] at h
  intro a
  by_cases z : a = 0
  · subst a
    exact project two three Factor.one.two (pos 1 (by decide))
  exact pos _ (by omega)

def projectionBound (K L : Nat) := min (2*K) (3*L/2)

theorem bounded_of_projections (late : Late B) (two : Projects B 2 K)
    (three : Projects B 3 L) : Bounded B (projectionBound K L) := by
  have h := rough late two three
  have a : Bounded B (2*K) := by simpa using h.tighten (by decide) two
  have b : Bounded B (3*L/2) := h.tighten (by decide) three
  unfold projectionBound
  by_cases e : 2*K ≤ 3*L/2
  · rwa [Nat.min_eq_left e]
  · rwa [Nat.min_eq_right (by omega : 3*L/2 ≤ 2*K)]

theorem bounded_iff_projections : (∃ r, Bounded B r) ↔
    Late B ∧ (∃ K, Projects B 2 K) ∧ (∃ L, Projects B 3 L) := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨(bounded_iff_rules.mp ⟨r,h⟩).1,⟨_,h.projects _⟩,⟨_,h.projects _⟩⟩
  rintro ⟨late,⟨_,two⟩,⟨_,three⟩⟩
  exact ⟨_,bounded_of_projections late two three⟩

theorem late_unbounded_iff_far :
    (Late B ∧ ¬ ∃ r, Bounded B r) ↔ Far B 2 ∨ Far B 3 := by
  rw [bounded_iff_projections,← no_projection_iff,← no_projection_iff]
  constructor
  · rintro ⟨late,no⟩
    by_cases yes : ∃ K, Projects B 2 K
    · exact .inr fun three => no ⟨late,yes,three⟩
    exact .inl yes
  rintro (two|three)
  · exact ⟨(no_projection_iff.mp two).late,fun e => two e.2.1⟩
  exact ⟨(no_projection_iff.mp three).late,fun e => three e.2.2⟩

/-- The word which is zero before the bound and one afterwards attains
the joint bound for each choice of the two projection budgets. -/
theorem projection_sharp (K L : Nat) :
    ∃ B, Late B ∧ Projects B 2 K ∧ Projects B 3 L ∧
      ∀ r, Bounded B r ↔ projectionBound K L ≤ r := by
  let q := projectionBound K L
  let B := fun n => decide (q ≤ n)
  have test (n : Nat) : B n = true ↔ q ≤ n := by simp [B]
  have a : q ≤ 2*K := Nat.min_le_left _ _
  have b : q ≤ 3*L/2 := Nat.min_le_right _ _
  refine ⟨B,?_,?_,?_,?_⟩
  · intro n
    exact ⟨n+q,by omega,(test _).mpr (by omega)⟩
  · intro n hit
    have := (test _).mp hit
    exact ⟨n/2+K,by omega,Nat.le_refl _,(test _).mpr (by omega)⟩
  · intro n hit
    have := (test _).mp hit
    exact ⟨n/3+L,by omega,Nat.le_refl _,(test _).mpr (by omega)⟩
  · intro r
    change Bounded B r ↔ q ≤ r
    constructor
    · intro h
      obtain ⟨n,_,le,hit⟩ := h 0
      have := (test _).mp hit
      omega
    intro le n
    exact ⟨n+q,by omega,by omega,(test _).mpr (by omega)⟩

end IMark.Gaps
