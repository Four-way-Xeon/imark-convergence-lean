import IMark.Research.OddOrderFour

/-!
# The second dilation factor

At eight times the original scale, a true zero on either half
forces its corresponding odd subtraction predecessor to be a
multiple of nine. Both halves cannot pass this test because x
and y have distinct residues modulo three. Bounded gaps would
therefore give a low band at factor 8 and a high band at factor 24,
in addition to the high band at factor 6.
-/

namespace IMark.Long.OddOrder.Bound
variable {A x y j B h K n r l u p : Nat} (b : Bound A x y j B h K)
include b

private theorem test (big : Large B x y K l u) (high : All A x y h K l u True)
    (left : 8*l ≤ n+pad x y K+K*(x+y)) (right : n ≤ 8*u+pad x y K)
    (row : n%6=3) (choice : p=x ∨ p=y) (hit : Z A x y ((n-p)/2)) :
    9 ∣ (n-p)/2-p := by
  have facts : p ≤ y ∧ p%4=x%4 ∧ p%2=1 ∧ ¬3 ∣ p := by have := b.pair.facts; omega
  have keep := choice
  have miss (le : p ≤ (n-p)/2) := b.pair.avoids keep le hit
  clear keep choice
  have sz := big
  unfold Large pad at sz
  unfold pad at left right
  have unit : ¬3 ∣ (n-p)/2 := by omega
  have even : 2 ∣ (n-p)/2 :=
    Classical.byContradiction (fun o => b.pair.no_unit b.prior (by omega) o unit hit)
  by_cases four : 4 ∣ (n-p)/2
  · apply False.elim
    exact b.pair.no_half (by omega) even hit
      (b.middle big high (by unfold pad;omega) (by unfold pad;omega) (by omega) (by omega))
  exact b.four big high (by unfold pad;omega) (by unfold pad;omega)
    (by omega) (by omega) (miss (by omega))

theorem eight (big : Large B x y K l u) (high : All A x y h K l u True) :
    All A x y h K (8*l) (8*u) False := by
  intro _ n near row _
  obtain ⟨lo,hi⟩ := near
  apply b.force (by unfold Large at big;omega) row
  intro r left right rr _
  refine ⟨fun f => f.elim,?_⟩
  intro _ both
  have lx := b.test big high (by omega) (by omega) rr (.inl rfl) both.1
  have ly := b.test big high (by omega) (by omega) rr (.inr rfl) both.2
  have dx : 3*x ≤ r ∧ x%2=1 := by
    have := b.pair.facts
    unfold Large pad at big
    unfold pad at lo
    omega
  have dy : 3*y ≤ r ∧ y%2=1 := by
    have := b.pair.facts
    unfold Large pad at big
    unfold pad at lo
    omega
  have congr (m v : Nat) (range : 3*v ≤ m ∧ v%2=1) (e : m%6=3)
      (d : 9 ∣ (m-v)/2-v) : (m/3)%3 = v%3 := by omega
  exact b.pair.facts.2.2.2.2.2.2.1 ((congr r x dx rr lx).symm.trans (congr r y dy rr ly))

theorem six_all (big : Large B x y K l u) (high : All A x y h K l u True) :
    All A x y h K (6*l) (6*u) True := by
  have t := b.triple_all (by unfold Large at *;omega) (b.double_all big high)
  rwa [show 3*(2*l)=6*l by omega,show 3*(2*u)=6*u by omega] at t

theorem twentyFour (big : Large B x y K l u) (high : All A x y h K l u True) :
    All A x y h K (24*l) (24*u) True := by
  have t := b.triple_all (by unfold Large at *;omega) (b.eight big high)
  rwa [show 3*(8*l)=24*l by omega,show 3*(8*u)=24*u by omega] at t

end IMark.Long.OddOrder.Bound
