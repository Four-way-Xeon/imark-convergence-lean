import IMark.Research.OddOrderRows
import IMark.Research.ThirdOrbit
import IMark.Research.Scaling

/-!
# A permanently wrong outcome on an entire arithmetic progression

A zero guess at the last seed position propagates by the sum of
the two subtractions whenever no true division input is zero.
If every heap in this progression is winning, the prediction
disagrees forever. A common factor coprime to six preserves this
obstruction.
-/

namespace IMark.Long.OddOrder
open Tracks ThirdOrbit
variable {u v d A x y j B b : Nat}

/-- A progression of nonzero heaps without any zero division follower. -/
def FreeTail (u v : Nat) : Prop :=
  ∃ b, ∀ i, value u v (b+i*(u+v)) ≠ 0 ∧ 0 ∉ divValues u v (b+i*(u+v))

theorem FreeTail.scale (p : FreeTail u v) (unit : Nat.gcd d 6 = 1) :
    FreeTail (d*u) (d*v) := by
  obtain ⟨b,h⟩ := p
  refine ⟨d*b,?_⟩
  intro i
  rw [← Nat.mul_add d u v,Nat.mul_left_comm i d,← Nat.mul_add,
    Scaling.value_scale unit,Scaling.divValues_scale unit]
  exact h i

theorem FreeTail.permanent (p : FreeTail u v) (hu : 0 < u) (hv : u < v) :
    Permanent u v := by
  obtain ⟨b,h⟩ := p
  intro N
  let i := 2*v+N
  let n := b+i*(u+v)
  let a := n+1-v
  have size : 2*v+N ≤ n := by
    have := Nat.le_mul_of_pos_right i (show 0 < u+v by omega)
    unfold n
    unfold i at *
    omega
  have eq : a+(v-1)=n := by unfold a;omega
  have q := guess_legal hu hv (show v ≤ a by unfold a;omega) (by decide : 0 ≤ 1)
  refine ⟨a,by unfold a;omega,q,?_⟩
  intro t
  rw [eq]
  have first : guess u v a 0 n = 0 := by rw [guess,ite_eq_right (by omega)]
  have step (s : Nat) : value u v (n+s*(u+v)) ≠ 0 ∧ 0 ∉ divValues u v (n+s*(u+v)) := by
    have w := h (i+s)
    rwa [Nat.add_mul,← Nat.add_assoc] at w
  exact ⟨propagate hu hv q.1 (by omega) first (fun s _ _ => (step s).2),(step t).1⟩

theorem not_pointwise (hu : 0 < u) (p : Permanent u v) : ¬Rank.Pointwise u v := by
  intro hp
  obtain ⟨a,_,q,h⟩ := p 0
  obtain ⟨t,tail⟩ := hp a
  have := Nat.le_mul_of_pos_right t (show 0 < u+v by omega)
  exact (h t).2 ((tail _ q.1 (a+(v-1)+t*(u+v)) (by omega)).symm.trans (h t).1)

/-- It suffices to check the two relevant top outcomes. -/
theorem Pair.of_low (g : Pair A x y j) (p : Prior A x y B) (late : B ≤ b)
    (row : b%6=3) (low : ∀ i, ¬Z A x y (b+i*(x+y)) ∧ ¬Z A x y ((b+i*(x+y))/3)) :
    FreeTail (A*x) (A*y) := by
  refine ⟨A*b,?_⟩
  intro i
  have := g.facts
  have e : 6 ∣ i*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
  rw [← Nat.mul_add A x y,Nat.mul_left_comm i A,← Nat.mul_add]
  exact ⟨(low i).1,(g.gate p (by omega) (by omega)).mpr
    ⟨fun d => False.elim (by omega),fun _ => (low i).2,fun d => by omega⟩⟩

end IMark.Long.OddOrder
