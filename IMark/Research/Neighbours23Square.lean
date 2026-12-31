import IMark.Research.Neighbours23Copy
import IMark.Research.GrowthSquare

/-!
# Exact return words at a whole square of smooth multiples

A single displacement x reproduces the opening after every
2^i 3^j x with i,j at most k. It suffices to test just offset one
on arbitrarily deep exact quotient triangles. Moreover the outcome
at x itself may be prescribed independently of the opening.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place divide)

variable {r : Bool} {x y i j k L M : Nat}

theorem Patch.below (h : Patch r x k) (room : i+j+L ≤ k) :
    Patch r (x/2^i/3^j) L := by
  induction i generalizing x k with
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_comm (2^i),← Nat.div_div_eq_div_mul]
      exact ih h.half (by omega)
  | zero =>
    rw [Nat.pow_zero,Nat.div_one]
    induction j generalizing x k with
    | zero => simpa using h.trim (m := L) (by omega)
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ,Nat.mul_comm (3^j),← Nat.div_div_eq_div_mul]
        exact ih h.third (by omega)

/-- Moving down any diagonal in the interior preserves the centre. -/
theorem Patch.diagonal_iter (h : Patch r x (2*k+5)) :
    Z x ↔ Z (x/6^k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (6^k),← Nat.div_div_eq_div_mul]
    exact h.diagonal.trans (ih h.sixth)

def Copies (x k L : Nat) : Prop :=
  ∀ i j, i ≤ k → j ≤ k → Same (place x i j) 0 L

theorem Copies.trim (h : Copies x k L) (hm : M ≤ L) : Copies x k M :=
  fun i j a b => (h i j a b).trim hm

theorem Copies.base (h : Copies x k L) : Same x 0 L := by
  simpa [place] using h 0 0 (Nat.zero_le _) (Nat.zero_le _)

private theorem top_place (x k : Nat) : place x k k = 6^k*x := by
  unfold place
  rw [← Nat.mul_pow]

theorem Copies.patch (h : Copies x k 2) (hx : 0 < x) :
    Patch true (place x k k) k := by
  refine ⟨GrowthSquare.pos hx _ _,by rw [top_place]; exact Nat.dvd_mul_right _ _,?_⟩
  intro i j ij
  rw [divide _ (by omega) (by omega)]
  have one : Z 1 := by
    unfold Z
    rw [value_eq,mex_eq_zero_iff]
    simp [moves,IMark.moves,divisions]
  exact (h (k-i) (k-j) (by omega) (by omega) 1 (by decide) (by decide)).mpr one

theorem Deep.copies (h : Deep true) (b : Bool) (N k L : Nat) :
    ∃ x, N < x ∧ (Z x ↔ b = true) ∧ Copies x k L := by
  obtain ⟨y,large,p,e⟩ := h.occurrence b (6^k*N) (2*k+L+5)
  obtain ⟨x,rfl⟩ := (p.trim (m := k) (by omega)).dvd
  have eq : 6^k*x/6^k = x := Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
  have copy := (p.trim (m := 2*k+5) (by omega)).diagonal_iter
  rw [eq] at copy
  refine ⟨x,Nat.lt_of_mul_lt_mul_left large,copy.symm.trans e,?_⟩
  intro i j hi hj
  rw [← Nat.sub_sub_self hi,← Nat.sub_sub_self hj,
    ← divide x (Nat.sub_le k i) (Nat.sub_le k j),top_place]
  have child := p.below (i := k-i) (j := k-j) (L := L+1) (by omega)
  have := Nat.lt_pow_self (n := L) (by decide : 1 < 2)
  exact child.opening.trim (by omega)

/-- The depth, length, and starting point may all be prescribed.
The converse uses only the single offset one. -/
theorem deep_iff_copies :
    Deep true ↔ ∀ k L : Nat, ∃ x, 0 < x ∧ Copies x k L := by
  constructor
  · intro h k L
    obtain ⟨x,hx,_,c⟩ := h.copies true 0 k L
    exact ⟨x,hx,c⟩
  · intro h k
    obtain ⟨x,hx,c⟩ := h k 2
    exact ⟨_,c.patch hx⟩

end IMark.Long.Neighbours23
