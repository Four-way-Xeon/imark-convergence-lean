import IMark.Research.RayWeightAutomatic

/-!
# The late breaks lie on arbitrarily coarse ternary grids

On the finite-centre branch, the exponent of three in every optimal
representation tends to infinity. Consequently each sufficiently late
block of any fixed length 3^r, aligned at a multiple of 3^r in the
column n ↦ W(5n), has slope exactly one throughout.
-/

namespace IMark.Long.OffsetGrid.LastCenter

open Rank

variable {u v L n m i j t k r a : Nat}

private theorem exponent_bound (hl : 5 ≤ L) (hk : 0 < k)
    (pos : 2^i*(3^j*L)+t*5=n)
    (bound : k*L*(2^i*(3^j+1)+2*t) ≤ (k+1)*n) : k ≤ 3^j := by
  apply Nat.le_of_not_gt
  intro small
  have first : 2^i*(3^j*L) < k*(2^i*L) := by
    rw [Nat.mul_left_comm k (2^i)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right small (by omega))
      (Nat.pow_pos (by decide))
  have second : t*5+k*(t*5) ≤ k*(L*(2*t)) := by
    have up := Nat.le_mul_of_pos_left (t*5) hk
    have low := Nat.mul_le_mul_left k (Nat.mul_le_mul_left t hl)
    rw [show L*(2*t)=t*L+t*L by rw [← Nat.two_mul]; ac_rfl,Nat.mul_add]
    omega
  have expandCost : k*L*(2^i*(3^j+1)+2*t) =
      k*(2^i*(3^j*L))+k*(2^i*L)+k*(L*(2*t)) := by
    rw [Nat.mul_succ (2^i),Nat.mul_add,Nat.mul_add]
    ac_rfl
  rw [expandCost,← pos,Nat.succ_mul k,Nat.mul_add k] at bound
  omega

/-- Every optimal representation eventually has a large ternary factor. -/
theorem deep (h : LastCenter u v L) (g : Star u v) (k : Nat) :
    ∃ N, ∀ n, N ≤ n → 5 ∣ n → ∀ i j m t, Optimal u v n i j m t →
      m=L ∧ k ≤ 3^j := by
  obtain ⟨N,root⟩ := h.eventually_last g
  obtain ⟨M,slope⟩ := last_slope g h.size h.dvd h.zero h.last (k+1)
  refine ⟨N+M,?_⟩
  intro n hn hd i j m t o
  have eq := root n (by omega) hd i j m t o
  subst m
  have up := (slope n (by omega) hd).2
  rw [← o.cost] at up
  exact ⟨rfl,Nat.le_of_lt (exponent_bound h.size (by omega) o.position up)⟩

/-- Eventually all breaks are multiples of L times any fixed power of three. -/
theorem drop_dvd (h : LastCenter u v L) (g : Star u v) (r : Nat) :
    ∃ N, ∀ n, N ≤ n → Drop u v n → 3^r*L ∣ n := by
  obtain ⟨N,root⟩ := h.deep g (3^r)
  refine ⟨N,?_⟩
  intro n hn d
  obtain ⟨i,j,m,t,o⟩ := exists_optimal g d.1
  obtain ⟨rfl,high⟩ := root n hn d.1 i j m t o
  have le : r ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp high
  cases t with
  | zero =>
    rw [← o.position,Nat.zero_mul,Nat.add_zero]
    exact Nat.dvd_mul_left_of_dvd
      (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 le) _) _
  | succ t =>
    have up := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) h.zero
      (Factor.one.two.pow i) (n := n-5) (t := t) (k := j) (by
        simp only [Nat.mul_one]
        have := o.position
        omega)
    simp only [Nat.mul_one] at up
    have := d.2
    have := o.cost
    omega

/-- Every sufficiently late aligned block is an exact unit ramp.
The start of the block is a column index, not the heap itself. -/
theorem aligned (h : LastCenter u v L) (g : Star u v) (r : Nat) :
    ∃ N, ∀ a, N ≤ a → 3^r ∣ a → ∀ t, t < 3^r →
      weight u v (5*(a+t)) = weight u v (5*a)+t := by
  obtain ⟨N,divides⟩ := h.drop_dvd g r
  refine ⟨N,?_⟩
  intro a ha da t ht
  rw [Nat.mul_add]
  apply (run_iff g (by omega : 5 ∣ 5*a)).mpr _ t (Nat.le_refl _)
  intro n lo hi d
  have div : 5*3^r ∣ n := by
    rw [Nat.mul_comm]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left (3^r) h.dvd) (divides n (by omega) d)
  have gap := Nat.le_of_dvd (by omega : 0 < n-5*a)
    (Nat.dvd_sub div (Nat.mul_dvd_mul_left 5 da))
  omega

end IMark.Long.OffsetGrid.LastCenter
