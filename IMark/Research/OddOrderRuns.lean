import IMark.Research.OddOrderClosed

/-!
# Arbitrarily long constant stretches on the odd multiples of three

Use progressions of step x+y throughout. If k+1 positions are zero,
doubling gives 2k+2 consecutive transitions with no jump. If k+1
positions are nonzero, tripling gives 2k+2 transitions with no
blocking third. A monotone sequence of 2k+3 bits contains a
constant stretch of at least k+2. This is unconditional and applies
arbitrarily far out.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B n k r : Nat}

def Run (A x y r k : Nat) : Prop :=
  r%6=3 ∧ ∃ q : Prop, ∀ i, i ≤ k → (Z A x y (r+i*(x+y)) ↔ q)

private theorem monotone {P : Nat → Prop} (step : ∀ i, i ≤ 2*k+1 → P i → P (i+1))
    (a b : Nat) (ab : a ≤ b) (hi : b ≤ 2*k+2) (pa : P a) : P b := by
  induction b with
  | zero => rwa [show a=0 by omega] at pa
  | succ b ih =>
    by_cases last : a=b+1
    · rwa [last] at pa
    exact step b (by omega) (ih (by omega) (by omega))

private theorem half (Q : Prop) (m : 6 ∣ x+y) (row : r%6=3)
    (step : ∀ i, i ≤ 2*k+1 →
      (Z A x y (r+i*(x+y)) ↔ Q) → (Z A x y (r+(i+1)*(x+y)) ↔ Q)) :
    ∃ b, r ≤ b ∧ Run A x y b (k+1) := by
  let P := fun i => (Z A x y (r+i*(x+y)) ↔ Q)
  by_cases centre : P (k+1)
  · have d := Nat.dvd_mul_left_of_dvd m (k+1)
    refine ⟨r+(k+1)*(x+y),by omega,by omega,Q,?_⟩
    intro i hi
    rw [Nat.add_assoc,← Nat.add_mul]
    exact monotone (P := P) step (k+1) _ (by omega) (by omega) centre
  refine ⟨r,Nat.le_refl _,row,¬Q,?_⟩
  intro i hi
  have bad : ¬P i := fun h => centre (monotone (P := P) step _ _ hi (by omega) h)
  unfold P at bad
  grind

namespace Pair

theorem progress (g : Pair A x y j) (i : Nat) : 6 ∣ i*(x+y) := by
  have := g.facts
  exact Nat.dvd_mul_left_of_dvd (by omega) _

theorem no_repeat (g : Pair A x y j) (p : Prior A x y B)
    (large : 2*B+3*y ≤ n) (row : n%6=3) (d : ¬2 ∣ (n-x)/2) : ¬Jump A x y n :=
  fun z => g.no_unit p (by have := g.facts;omega) d (by have := g.facts;omega) z.1

private theorem high_stretch (g : Pair A x y j) (p : Prior A x y B)
    (large : B+3*y ≤ r) (row : r%6=3)
    (high : ∀ i, i ≤ k → Z A x y (r+i*(x+y))) (i : Nat) (small : i ≤ 2*k+1) :
    ¬Jump A x y (2*r+3*x+i*(x+y)) := by
  have := g.facts
  have := g.progress i
  by_cases even : 2 ∣ i
  · have e : (2*r+3*x+i*(x+y)-x)/2 = r+(i/2)*(x+y)+x := by
      have l : 2*((i/2)*(x+y)) = i*(x+y) := by
        rw [← Nat.mul_assoc,show 2*(i/2)=i by omega]
      omega
    intro hit
    have v := hit.1
    rw [e] at v
    unfold Z at v
    rw [Nat.mul_add A _ x] at v
    exact add_u_ne g.same.pos (high (i/2) (by omega)) v
  have mod4 : (i*(x+y))%4 = 2 := by
    rw [Nat.mul_mod,show (x+y)%4=2 by omega]
    rcases (show i%4=1 ∨ i%4=3 by omega) with h|h <;> rw [h] <;> decide
  exact g.no_repeat p (by omega) (by omega) (by omega)

private theorem low_stretch (g : Pair A x y j) (p : Prior A x y B)
    (nine : ¬9 ∣ x+y) (large : B+3*y ≤ r) (row : r%6=3)
    (low : ∀ i, i ≤ k → ¬Z A x y (r+i*(x+y))) (i : Nat) (small : i ≤ 2*k+1) :
    ¬Z A x y ((3*r+i*(x+y))/3) := by
  have := g.facts
  have := g.progress i
  by_cases d : 3 ∣ i
  · have l : 3*((i/3)*(x+y)) = i*(x+y) := by
      rw [← Nat.mul_assoc,show 3*(i/3)=i by omega]
    rw [show (3*r+i*(x+y))/3 = r+(i/3)*(x+y) by omega]
    exact low _ (by omega)
  have no : ¬9 ∣ i*(x+y) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
    have mx : (x+y)%9 = 3 ∨ (x+y)%9 = 6 := by omega
    rcases mx with h|h <;> rw [h] <;> omega
  exact g.no_unit p (by omega) (by omega) (by omega)

private theorem grow (g : Pair A x y j) (p : Prior A x y B)
    (nine : ¬9 ∣ x+y) (large : B+3*y ≤ r) (h : Run A x y r k) :
    ∃ b, r ≤ b ∧ Run A x y b (k+1) := by
  have := g.facts
  obtain ⟨row,q,data⟩ := h
  by_cases hit : q
  · let b := 2*r+3*x-(x+y)
    have e : b+(x+y) = 2*r+3*x := by unfold b; omega
    have up (i : Nat) (l : i ≤ 2*k+1) :
        (Z A x y (b+i*(x+y)) ↔ False) → (Z A x y (b+(i+1)*(x+y)) ↔ False) := by
      intro old
      have off := g.high_stretch p large row (fun u m => (data u m).mpr hit) i l
      have := g.progress i
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm b,e,g.true_row p (by omega) (by omega),
        show 2*r+3*x+i*(x+y)-(x+y)=b+i*(x+y) by omega]
      grind
    obtain ⟨s,sl,st⟩ := half False (by omega) (by omega) up
    exact ⟨s,by omega,st⟩
  let b := 3*r-(x+y)
  have e : b+(x+y) = 3*r := by unfold b; omega
  have up (i : Nat) (l : i ≤ 2*k+1) :
      (Z A x y (b+i*(x+y)) ↔ True) → (Z A x y (b+(i+1)*(x+y)) ↔ True) := by
    intro old
    have off := g.low_stretch p nine large row
      (fun u m z => hit ((data u m).mp z)) i l
    have := g.progress i
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm b,e,g.true_row p (by omega) (by omega),
      show 3*r+i*(x+y)-(x+y)=b+i*(x+y) by omega]
    grind
  obtain ⟨s,sl,st⟩ := half True (by omega) (by omega) up
  exact ⟨s,by omega,st⟩

theorem runs (g : Pair A x y j) (nine : ¬9 ∣ x+y) (N k : Nat) :
    ∃ r, N ≤ r ∧ Run A x y r k := by
  let B := ThirdLayers.start (A*x) (A*y) (j+1)
  suffices claim : ∃ r, N+B+3*y ≤ r ∧ Run A x y r k by
    obtain ⟨r,l,h⟩ := claim
    exact ⟨r,by omega,h⟩
  induction k with
  | zero =>
    let r := 6*(N+B+3*y)+3
    refine ⟨r,by unfold r;omega,by unfold r;omega,Z A x y r,?_⟩
    intro i l
    simp [show i=0 by omega]
  | succ k ih =>
    obtain ⟨r,l,h⟩ := ih
    obtain ⟨s,e,p⟩ := g.grow g.prior nine (by unfold B at l;omega) h
    exact ⟨s,by omega,p⟩

end Pair
end IMark.Long.OddOrder
