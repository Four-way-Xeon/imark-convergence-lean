import IMark.Research.SmoothJoint
import IMark.Research.Neighbours23Return

/-!
# Digit automata promote arbitrarily deep returns to regular returns

Assume the second game has arbitrarily deep right patches and a finite
automaton recognizing its zero positions in any base b > 1. Fix a
rectangle of multipliers. A single suffix length L works simultaneously
for all word lengths b^k. From every positive prefix we can append L
digits and then k zeros so that the opening of length b^k is copied
at all the specified multiples, excluding the centres themselves.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place)
open Complexity

variable {b N x y k h : Nat} {f : Nat → Nat}

private theorem place_bound (hx : x ≤ h) (hy : y ≤ h) : 2^x*3^y ≤ 6^h := by
  rw [show 6 = 2*3 by rfl,Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hx)
    (Nat.pow_le_pow_right (by decide) hy)

/-- Passing to starts divisible by B preserves arbitrary rectangles.
The remaining parameter y is the quotient by B. -/
theorem Deep.rectangles (deep : Deep true) {B : Nat} (pos : 0 < B)
    (h L D A : Nat) :
    ∃ y, A < y ∧ ∀ i j, i ≤ D → j ≤ D → Copies (B*(2^i*3^j*y)) h L := by
  obtain ⟨x,big,⟨y,rfl⟩,_,copy⟩ := deep.multiples true pos (B*A) (D+h) L
  refine ⟨y,Nat.lt_of_mul_lt_mul_left big,?_⟩
  intro i j hi hj a c ha hc
  have eq : place (B*(2^i*3^j*y)) a c = place (B*y) (i+a) (j+c) := by
    unfold place
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [eq]
  exact copy _ _ (by omega) (by omega)

/-- Every b-adic block of this width contains a simultaneous return
on all the rows, with the last k digits equal to zero. -/
theorem Deep.aligned (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) (h : Nat) :
    ∃ L, ∀ k p, 0 < p → ∃ s, s < b^L ∧ Copies (b^k*(b^L*p+s)) h (b^k) := by
  obtain ⟨C,recognizes⟩ := SmoothPrefix.joint_code M hb (6^h)
  obtain ⟨L,get⟩ := C.hit hb
  refine ⟨L,?_⟩
  intro k p hp
  apply get (fun t => Copies (b^k*t) h (b^k)) _ _ p hp
  · intro x y hx hy eq copy i j hi hj t ht lt
    have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have e := recognizes x y hx hy eq _ pos (place_bound hi hj) k t lt
    have conv (z) : place (b^k*z) i j = b^k*(2^i*3^j*z) := by unfold place; ac_rfl
    rw [← conv x,← conv y] at e
    exact (show Z (place (b^k*x) i j+t) ↔ Z (place (b^k*y) i j+t) by
      rw [reads,reads,e]).trans (copy i j hi hj t ht lt)
  · exact deep.rectangles (Nat.pow_pos (by omega)) _ _

/-- An interval formulation. The gap grows at most linearly in the
length of the requested opening, even with all return starts constrained
to be multiples of b^k. -/
theorem Deep.bounded_returns (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) (h : Nat) :
    ∃ C, ∀ k A, ∃ x, A < x ∧ x ≤ A+C*b^k ∧ b^k ∣ x ∧ Copies x h (b^k) := by
  obtain ⟨L,find⟩ := deep.aligned M reads hb h
  refine ⟨2*b^L,?_⟩
  intro k A
  let W := b^k*b^L
  let p := A/W+1
  have pos : 0 < W := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  obtain ⟨s,hs,hit⟩ := find k p (Nat.succ_pos _)
  refine ⟨b^k*(b^L*p+s),?_,?_,Nat.dvd_mul_right _ _,hit⟩
  · have hi : A < W*p := Nat.lt_mul_div_succ A pos
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  · have low : W*p ≤ A+W := by
      unfold p
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have extra : b^k*s ≤ W := Nat.mul_le_mul_left _ (Nat.le_of_lt hs)
    rw [Nat.mul_add,← Nat.mul_assoc,show 2*b^L*b^k = W+W by unfold W; rw [← Nat.two_mul]; ac_rfl]
    change W*p + b^k*s ≤ _
    omega

end IMark.Long.Neighbours23
