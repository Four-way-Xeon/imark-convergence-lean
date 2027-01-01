import IMark.Research.OddOrder
import IMark.Research.OddOrderPointStops

/-!
# A full pointwise criterion for the odd-order opposite branch

Every relevant progression must see arbitrarily late resets. This
single condition on the true zero positions suffices for all values,
even when the reduced steps are not relatively prime. For relatively
prime steps it is equivalent to seeing arbitrarily late true zeros
on each progression.

Failure is witnessed by the constant legal seeds zero and one
disagreeing forever on a progression at arbitrarily late starts.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j k u v : Nat}

/-- The seeds are compared from their last initial heap onwards. -/
def Persistent (u v : Nat) := ∀ N, ∃ a, N ≤ a ∧
  Legal u v a (guess u v a 0) ∧ Legal u v a (guess u v a 1) ∧
  ∀ i, guess u v a 0 (a+(v-1)+i*(u+v)) = 0 ∧
       guess u v a 1 (a+(v-1)+i*(u+v)) ≠ 0

namespace Pair

theorem repeats (g : Pair A x y j) (nine : ¬9 ∣ x+y) (recurs : Recurring A x y) :
    Repeats A x y j (ThirdLayers.start (A*x) (A*y) (j+1)) ((x+y)/6) := by
  have := g.facts
  exact ⟨g,g.prior,by omega,by omega,recurs⟩

/-- A criterion using only the true game, with no coprimality assumption. -/
theorem pointwise_iff (g : Pair A x y j) (nine : ¬9 ∣ x+y) :
    Rank.Pointwise (A*x) (A*y) ↔ Recurring A x y := by
  refine ⟨g.full_needs.1,?_⟩
  intro recurs
  have b := g.repeats nine recurs
  exact g.pointwise_of_stops recurs b.odd b.even

theorem outcomes_iff_full (g : Pair A x y j) (nine : ¬9 ∣ x+y) :
    Point (A*x) (A*y) ↔ Rank.Pointwise (A*x) (A*y) :=
  g.point_iff.trans (g.pointwise_iff nine).symm

theorem primitive_iff (g : Pair A x y j) (nine : ¬9 ∣ x+y) (co : Nat.Coprime x y) :
    Rank.Pointwise (A*x) (A*y) ↔ Live A x y :=
  ⟨fun p => (g.repeats nine (g.full_needs.1 p)).live co,g.pointwise_of_live nine⟩

theorem projected_pointwise (g : Pair A 1 y j) (nine : ¬9 ∣ 1+y) :
    Rank.Pointwise A (A*y) ↔ Rank.Pointwise 3 (3*y) := by
  have p : Pair 3 1 y 0 :=
    ⟨rfl,by decide,by decide,g.lt,by decide,g.equal,by decide,g.opposite⟩
  simpa only [Nat.mul_one] using
    ((g.outcomes_iff_full nine).symm.trans
      ((by simpa only [Nat.mul_one] using g.same_outcomes.1 :
        Point (A*1) (A*y) ↔ Point (3*1) (3*y)).trans (p.outcomes_iff_full nine)))

theorem persistent_of_failure (g : Pair A x y j) (nine : ¬9 ∣ x+y)
    (bad : ¬Rank.Pointwise (A*x) (A*y)) : Persistent (A*x) (A*y) := by
  have no := mt (g.pointwise_iff nine).mpr bad
  unfold Recurring at no
  obtain ⟨r,h⟩ := Classical.not_forall.mp no
  have row : r%6=3 := Classical.byContradiction fun ne => h (fun d => (ne d).elim)
  have never (i : Nat) : ¬ Reset A x y (r+i*(x+y)) := fun z => h (fun _ => ⟨i,z⟩)
  intro N
  let B := ThirdLayers.start (A*x) (A*y) (j+1)
  let k := N+B+2*y+A*y
  let n := r+k*(x+y)
  have := g.facts
  have e := Nat.le_mul_of_pos_right k (show 0<x+y by omega)
  have size : N+B+2*y+A*y ≤ n := by unfold n k at *;omega
  have l : B+2*y ≤ n := by omega
  have m : n%6=3 := by have := g.progress k; unfold n;omega
  have ⟨late,eq⟩ := g.start (r:=n) (by omega)
  have enough := Nat.le_mul_of_pos_left n g.size
  refine ⟨startAt A y n,by omega,guess_legal g.same.pos g.same.lt late (by decide),
    guess_legal g.same.pos g.same.lt late (by decide),?_⟩
  intro i
  have pos := g.same.pos
  have lt := g.same.lt
  have err := g.gap (k:=i) g.prior l m (by
    intro u _ _
    have miss := never (k+u)
    rwa [Nat.add_mul,← Nat.add_assoc] at miss)
  rw [show startAt A y n+(A*y-1)=A*n by omega,← Nat.mul_add A x y,
    Nat.mul_left_comm i A,← Nat.mul_add]
  exact err

theorem failure_iff (g : Pair A x y j) (nine : ¬9 ∣ x+y) :
    ¬Rank.Pointwise (A*x) (A*y) ↔ Persistent (A*x) (A*y) := by
  refine ⟨g.persistent_of_failure nine,?_⟩
  intro bad good
  obtain ⟨a,_,z,w,p⟩ := bad 0
  obtain ⟨t,agree⟩ := good a
  have l := Nat.le_mul_of_pos_right t (Nat.add_pos_left g.same.pos (A*y))
  obtain ⟨hit,miss⟩ := p t
  exact miss ((agree _ w.1 _ (by omega)).trans ((agree _ z.1 _ (by omega)).symm.trans hit))

end Pair

/-- The criterion in reduced-step notation. -/
theorem pointwise_criterion (odd : ¬2 ∣ k) (lt : x<y) (ox : x%2=1) (eq : y%4=x%4)
    (ux : ¬3 ∣ x) (sum : 3 ∣ x+y) (nine : ¬9 ∣ x+y) :
    (Rank.Pointwise (3^k*x) (3^k*y) ↔ Recurring (3^k) x y) ∧
    (Point (3^k*x) (3^k*y) ↔ Rank.Pointwise (3^k*x) (3^k*y)) ∧
    (¬Rank.Pointwise (3^k*x) (3^k*y) ↔ Persistent (3^k*x) (3^k*y)) ∧
    ¬Uniform (3^k*x) (3^k*y) := by
  cases k with
  | zero => omega
  | succ j =>
    have g : Pair (3^(j+1)) x y j := ⟨rfl,by omega,by omega,lt,ox,eq,ux,sum⟩
    exact ⟨g.pointwise_iff nine,g.outcomes_iff_full nine,g.failure_iff nine,(g.obstruction nine).1⟩

end IMark.Long.OddOrder
