import IMark.Research.OddOrderForce

/-!
# Propagation of a long constant interval

Assuming bounded gaps, a low class r at a given scale becomes a
high class 3r at triple scale. A high class r becomes low on both
2r+3x and 2r+3y at double scale. Hence one high class yields two
at six times the scale. These rules use the modulus (x+y)/6.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {A x y j B h K n r s l u p : Nat}

namespace Bound
variable (b : Bound A x y j B h K)
include b

theorem triple (big : Large B x y K l u) (low : Zone A x y h K l u r False) :
    Zone A x y h K (3*l) (3*u) (3*r) True := by
  intro n near row res
  unfold Near pad at near
  unfold Large pad at big
  apply b.force (by unfold pad;omega) row
  intro t left right tr eq
  refine ⟨?_,fun f => (f trivial).elim⟩
  intro _
  by_cases d : 3 ∣ t/3
  · have a : (t/3)%h=r%h := by
      apply cancel (a := 0) (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) b.cop)
      rw [Nat.add_zero,Nat.add_zero,show 3*(t/3)=t by omega]
      exact eq.trans res
    exact (low _ (by unfold Near pad;omega) (by omega) a).mp
  exact b.pair.no_unit b.prior (by omega) (by omega) d

private theorem prevent (big : Large B x y K l u) (high : Zone A x y h K l u r True)
    (choice : p=x ∨ p=y) (lo : 2*l ≤ n+pad x y K+K*(x+y)) (hi : n ≤ 2*u+pad x y K)
    (row : n%6=3) (res : n%h=(2*r+3*p)%h) : ¬Jump A x y n := by
  have := b.pair.facts
  unfold Large pad at big
  unfold pad at lo hi
  by_cases half : 2 ∣ (n-x)/2
  · have eq : 2*((n-p)/2-p)+3*p=n := by omega
    have same : ((n-p)/2-p)%h=r%h := by
      apply cancel (a := 3*p) (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) b.cop)
      rwa [eq]
    have z := (high _ (by unfold Near pad;omega) (by omega) same).mpr trivial
    have less : A*p ≤ A*((n-p)/2) := Nat.mul_le_mul_left A (by omega)
    unfold Z at z
    rw [Nat.mul_sub_left_distrib] at z
    intro hit
    rcases choice with rfl|rfl
    · exact sub_u_ne b.pair.same.pos less hit.1 z
    exact sub_v_ne (Nat.lt_trans b.pair.same.pos b.pair.same.lt) less hit.2 z
  exact b.pair.no_repeat b.prior (by omega) row half

theorem double (big : Large B x y K l u) (high : Zone A x y h K l u r True)
    (choice : p=x ∨ p=y) :
    Zone A x y h K (2*l) (2*u) (2*r+3*p) False := by
  intro n near row res
  have ⟨lo,hi⟩ := near
  apply b.force (by unfold Large at big;omega) row
  intro t left right tr eq
  exact ⟨fun e => e.elim,fun _ =>
    b.prevent big high choice (by omega) (by omega) tr (eq.trans res)⟩

theorem six (big : Large B x y K l u) (high : Zone A x y h K l u r True)
    (choice : p=x ∨ p=y) :
    Zone A x y h K (6*l) (6*u) (6*r+9*p) True := by
  have z := b.triple (by unfold Large at *;omega) (b.double big high choice)
  rwa [show 3*(2*l)=6*l by omega,show 3*(2*u)=6*u by omega,
    show 3*(2*r+3*p)=6*r+9*p by omega] at z

/-- Arbitrarily long true runs give an initial high class after
at most one dilation, regardless of the initial colour. -/
theorem seed : ∃ l u r, Large B x y K l u ∧ Zone A x y h K l u r True := by
  let D := pad x y K
  obtain ⟨r,large,row,q,z⟩ := b.pair.runs b.facts.2.2.2.2
    (3*B+10*D+10*y+1) (2*D+1)
  let l := r+D
  have big : Large B x y K l (l+1) := by unfold Large; unfold l D at *;omega
  have strip : Zone A x y h K l (l+1) r q := by
    intro n near rr same
    have ne : r ≤ n ∧ n ≤ r+2*D+1 := by unfold Near l at near; unfold D at *;omega
    have divh : h ∣ n-r :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    have div : x+y ∣ n-r := by
      rw [b.sum,Nat.mul_comm]
      exact b.cop.mul_dvd_of_dvd_of_dvd divh (by omega)
    obtain ⟨i,e⟩ := div
    rw [Nat.mul_comm] at e
    have := b.pair.facts
    have := Nat.le_mul_of_pos_right i (show 0<x+y by omega)
    rw [show n=r+i*(x+y) by omega]
    exact z i (by unfold D at *;omega)
  by_cases hi : q
  · exact ⟨l,l+1,r,big,fun n a c d => (strip n a c d).trans (iff_true_intro hi)⟩
  have low : Zone A x y h K l (l+1) r False :=
    fun n a c d => (strip n a c d).trans (iff_false_intro hi)
  exact ⟨_,_,_,by unfold Large at *;omega,b.triple big low⟩

end Bound
end IMark.Long.OddOrder
