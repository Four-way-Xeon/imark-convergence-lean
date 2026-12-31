import IMark.Research.Neighbours23Square
import IMark.Research.FiveTest

/-!
# Prefix returns on multiples of any positive modulus

A return of a long enough initial word may be added to an earlier
return. The earlier centre status survives. Repeatedly taking a
displacement of one fixed residue produces a multiple of any prescribed
positive integer. Applying this to the opening in the (2,3) game
gives pointwise convergence conditional on arbitrarily deep right
patches.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place)

variable {b : Bool} {x y k L M D a r : Nat}

private theorem place_le (x : Nat) {i j : Nat} (hi : i ≤ k) (hj : j ≤ k) :
    place x i j ≤ 6^k*x := by
  unfold place
  rw [show 6^k = 2^k*3^k by rw [← Nat.mul_pow]]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
    (Nat.pow_le_pow_right (by decide) hj))

/-- The longer return at y preserves the earlier word after x,
simultaneously on all tested rows. -/
theorem Copies.add (hx : Copies x k L) (hy : Copies y k (L+6^k*x+1)) :
    Copies (x+y) k L := by
  intro i j hi hj t ht ht'
  have p := place_le x hi hj
  have shift := hy i j hi hj (place x i j+t) (by omega) (by omega)
  rw [Nat.zero_add,show place y i j+(place x i j+t) = place (x+y) i j+t by
    unfold place; rw [Nat.mul_add]; omega] at shift
  exact shift.trans (hx i j hi hj t ht ht')

theorem Copies.preserve (hy : Copies y k (L+6^k*x+1)) (hx : 0 < x) :
    Z (x+y) ↔ Z x := by
  have := Nat.le_mul_of_pos_left x (Nat.pow_pos (n := k) (by decide : 0 < 6))
  simpa [Nat.add_comm] using hy.base x hx (by omega)

private def Returns (b : Bool) (k L x : Nat) : Prop :=
  L < x ∧ (Z x ↔ b = true) ∧ Copies x k L

private theorem Returns.trim (h : Returns b k L x) (hm : M ≤ L) : Returns b k M x :=
  ⟨Nat.lt_of_le_of_lt hm h.1,h.2.1,h.2.2.trim hm⟩

private theorem one_residue
    (many : ∀ L, ∃ x, Returns b k L x ∧ x%D < a) :
    ∃ r, r < a ∧ ∀ L, ∃ x, Returns b k L x ∧ x%D = r := by
  induction a with
  | zero =>
    obtain ⟨_,_,h⟩ := many 0
    omega
  | succ a ih =>
    by_cases top : ∀ L, ∃ x, Returns b k L x ∧ x%D = a
    · exact ⟨a,by omega,top⟩
    obtain ⟨M,bad⟩ := Classical.not_forall.mp top
    have fewer : ∀ L, ∃ x, Returns b k L x ∧ x%D < a := by
      intro L
      obtain ⟨x,p,hx⟩ := many (M+L)
      have ne : x%D ≠ a := fun e => bad ⟨x,p.trim (by omega),e⟩
      exact ⟨x,p.trim (by omega),by omega⟩
    obtain ⟨r,hr,s⟩ := ih fewer
    exact ⟨r,by omega,s⟩

private theorem multiples
    (many : ∀ M, ∃ x, Returns b k M x ∧ x%D = r) (L n : Nat) :
    ∃ x, Returns b k L x ∧ x%D = ((n+1)*r)%D := by
  induction n with
  | zero =>
    obtain ⟨x,h,e⟩ := many L
    refine ⟨x,h,?_⟩
    simp [← e]
  | succ n ih =>
    obtain ⟨x,p,hx⟩ := ih
    obtain ⟨y,q,hy⟩ := many (L+6^k*x+1)
    have m := p.1
    refine ⟨x+y,⟨by omega,(q.2.2.preserve (by omega)).trans p.2.1,p.2.2.add q.2.2⟩,?_⟩
    rw [Nat.add_mod,hx,hy,Nat.succ_mul (n+1),Nat.add_mod ((n+1)*r) r]
    have er : r%D = r := by rw [← hy,Nat.mod_mod]
    rw [er]

/-- A return with any prescribed centre status, modulus, starting
threshold, square of exponents and word length. -/
theorem Deep.multiples (h : Deep true) (b : Bool) (hd : 0 < D) (N k L : Nat) :
    ∃ x, N < x ∧ D ∣ x ∧ (Z x ↔ b = true) ∧ Copies x k L := by
  have many : ∀ M, ∃ x, Returns b k M x ∧ x%D < D := by
    intro M
    obtain ⟨x,hx,e,c⟩ := h.copies b M k M
    exact ⟨x,⟨hx,e,c⟩,Nat.mod_lt _ hd⟩
  obtain ⟨r,_,s⟩ := one_residue many
  obtain ⟨x,p,e⟩ := Neighbours23.multiples s (N+L) (D-1)
  rw [Nat.sub_add_cancel hd,Nat.mul_mod_right] at e
  have := p.1
  exact ⟨x,by omega,Nat.dvd_of_mod_eq_zero e,p.2.1,p.2.2.trim (by omega)⟩

/-- Already the choice D = 5 yields infinitely many losing multiples
of five. No common convergence bound is claimed. -/
theorem Deep.pointwise (h : Deep true) : Rank.Pointwise 2 3 := by
  apply (Stars.pointwise_iff_five (.inr ⟨rfl,rfl⟩)).mpr
  intro N
  obtain ⟨x,hx,hd,e,_⟩ := h.multiples true (by decide : 0 < 5) N 0 1
  exact ⟨x,by omega,hd,e.mpr rfl⟩

end IMark.Long.Neighbours23
