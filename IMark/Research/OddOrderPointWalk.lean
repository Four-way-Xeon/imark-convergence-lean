import IMark.Research.OddOrderCriterion
import IMark.Research.OddOrderRuns

/-!
# Infinitely many true zeros in each odd progression

The same condition also supplies zeros on certain even progressions
needed to synchronize the value one. A sufficiently late zero
forces its double and triple to be nonzero. Its sixfold image
is then a zero since both subtraction inputs are odd nonmultiples
of three.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B n k m s d r : Nat}

/-- The row is restricted to the odd multiples of three. Requiring
a future hit for each start is equivalent to infinitely many hits
in each relevant progression. -/
def Live (A x y : Nat) := ∀ r, r%6=3 → ∃ i, Z A x y (r+i*(x+y))

/-- Each of finitely many progressions eventually reaches an absorbing
property. Their union therefore has a common tail. -/
theorem eventually {P : Nat → Prop} (pos : 0<m) (dv : d ∣ m)
    (reach : ∀ n, s ≤ n → n%d=r → ∃ i, P (n+i*m))
    (step : ∀ n, s ≤ n → n%d=r → P n → P (n+m)) :
    ∃ t, ∀ n, t ≤ n → n%d=r → P n := by
  have phase (n i : Nat) : (n+i*m)%d=n%d := by
    obtain ⟨k,e⟩ := Nat.dvd_mul_left_of_dvd dv i
    rw [e,Nat.add_mul_mod_self_left]
  have all (N : Nat) : ∃ t, ∀ a, s ≤ a → a<N → a%d=r → ∀ i, t ≤ i → P (a+i*m) := by
    induction N with
    | zero => exact ⟨0,fun _ _ q => by omega⟩
    | succ N ih =>
      obtain ⟨t,h⟩ := ih
      by_cases q : s ≤ N ∧ N%d=r
      · obtain ⟨b,p⟩ := reach N q.1 q.2
        refine ⟨t+b,?_⟩
        intro a l u row i hi
        by_cases same : a=N
        · rw [same]
          have grow (j : Nat) (hb : b ≤ j) : P (N+j*m) := by
            induction j with
            | zero => rwa [show b=0 by omega] at p
            | succ j hj =>
              by_cases e : b=j+1
              · rwa [e] at p
              rw [Nat.succ_mul,← Nat.add_assoc]
              exact step _ (by omega) ((phase _ _).trans q.2) (hj (by omega))
          exact grow _ (by omega)
        exact h a l (by omega) row i (by omega)
      refine ⟨t,?_⟩
      intro a l u row
      have ne : a ≠ N := fun e => q (e ▸ And.intro l row)
      exact h a l (by omega) row
  obtain ⟨t,h⟩ := all (s+m)
  refine ⟨s+t*m,?_⟩
  intro n hn row
  let a := s+(n-s)%m
  let i := (n-s)/m
  have e : a+i*m=n := by
    unfold a i
    rw [Nat.mul_comm ((n-s)/m)]
    have := Nat.div_add_mod (n-s) m
    omega
  have right : a<s+m := by unfold a; have := Nat.mod_lt (n-s) pos; omega
  have div : t ≤ i := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hrow : a%d=r := by rw [← phase a i,e,row]
  rw [← e]
  exact h a (by unfold a;omega) right hrow i div

/-- A true zero at an odd multiple of three, or two true zeros
at its subtraction predecessors, fixes its full value. -/
def OddStop (A x y : Nat) := ∀ n, n%6=3 → ∃ i,
  let q := n+i*(x+y)
  Z A x y q ∨ (Z A x y (q-x) ∧ Z A x y (q-y))

/-- A true zero at a central even cell, or at all its possible
two-subtraction predecessors, breaks the backwards chain of ones. -/
def EvenStop (A x y B : Nat) := ∀ n, B+2*y ≤ n → n%12=6 → ∃ i,
  let q := n+i*(2*(x+y))
  Z A x y q ∨ (Z A x y (q-2*x) ∧ Z A x y (q-(x+y)) ∧ Z A x y (q-2*y))

namespace Pair

theorem align (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (r : Nat) (row : r%6=3) :
    ∃ i n, n%6=3 ∧ r+i*(x+y)=3*n := by
  have := g.facts
  have ex : 9 ∣ r ∨ 9 ∣ r+(x+y) ∨ 9 ∣ r+2*(x+y) := by
    have mr : r%9=0 ∨ r%9=3 ∨ r%9=6 := by omega
    have md : (x+y)%9=3 ∨ (x+y)%9=6 := by omega
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod r, Nat.mul_mod 2 (x+y)]
    rcases mr with e|e|e <;> rcases md with f|f <;> rw [e,f] <;> decide
  rcases ex with q|q|q
  · exact ⟨0,r/3,by omega,by omega⟩
  · exact ⟨1,(r+(x+y))/3,by omega,by omega⟩
  exact ⟨2,(r+2*(x+y))/3,by omega,by omega⟩

theorem future (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (live : Live A x y) (row : n%6=3) :
    ∃ i t, t%6=3 ∧ Z A x y t ∧ n+i*(x+y)=3*t := by
  obtain ⟨i,u,rr,e⟩ := g.align nine n row
  obtain ⟨k,z⟩ := live u rr
  have := g.progress k
  refine ⟨i+3*k,u+k*(x+y),by omega,z,?_⟩
  rw [Nat.add_mul,Nat.mul_assoc,← Nat.add_assoc,e,Nat.mul_add 3 u]

theorem of_live (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (live : Live A x y) : Recurring A x y := by
  intro n row
  obtain ⟨i,t,_,z,e⟩ := g.future nine live row
  exact ⟨i,.inl (by rw [e,Nat.mul_div_cancel_left _ (by decide : 0<3)];exact z)⟩

theorem six_zero (g : Pair A x y j) (p : Prior A x y B)
    (large : B+2*y ≤ 6*n) (pos : 0<n) (hit : Z A x y n) :
    Z A x y (6*n) := by
  have := g.facts
  have sz := Nat.mul_le_mul_left A (show y ≤ 6*n by omega)
  have hp := Nat.mul_pos g.size (show 0<n by omega)
  apply (g.update p (real_follows g.same.pos g.same.lt 0)
    (by omega) (by rw [Nat.zero_add];exact sz)).mpr
  refine ⟨g.no_unit p (by omega) (by omega) (by omega),
    g.no_unit p (by omega) (by omega) (by omega),?_,?_,fun _ => by omega⟩
  · intro _ z
    rw [show 6*n/2=3*n by omega] at z
    exact Tracks.quotient_ne (.inr rfl) hp
      (by unfold Z at z; rwa [Nat.mul_left_comm A 3] at z) hit
  intro _ z
  rw [show 6*n/3=2*n by omega] at z
  exact Tracks.quotient_ne (.inl rfl) hp
    (by unfold Z at z; rwa [Nat.mul_left_comm A 2] at z) hit

theorem even_future (g : Pair A x y j) (p : Prior A x y B)
    (nine : ¬9 ∣ x+y) (live : Live A x y) (row : n%12=6) (size : B+2*y ≤ n) :
    ∃ i, Z A x y (n+i*(2*(x+y))) := by
  obtain ⟨i,t,r,z,e⟩ := g.future nine live (n := n/2) (by omega)
  exact ⟨i,by
    rw [Nat.mul_left_comm i 2,show n+2*(i*(x+y))=6*t by omega]
    exact g.six_zero p (by omega) (by omega) z⟩

end Pair
end IMark.Long.OddOrder
