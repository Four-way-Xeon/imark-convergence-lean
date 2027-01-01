import IMark.Research.RayWeightRuns

/-!
# Counting breaks of unit growth in each ternary shell

After a final losing multiple of five L, the number of breaks in
[M,3M) is of order log M. Each dyadic exponent gives at most one
break. Conversely all the exponents i whose cost is substantially
below the square root of M give a break on that same shell.
-/

namespace IMark.Long.OffsetGrid.LastCenter

open Rank

variable {u v L n m i j t a b K M : Nat}

private theorem attained (h : LastCenter u v L) (g : Star u v)
    (eq : n=2^i*(3^j*L)) (feeBound : fee L i 0 ≤ K) (big : K*(K+L)+K < n) :
    Drop u v n := by
  have hd : 5 ∣ n := by
    rw [eq]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd h.dvd _) _
  refine ⟨hd,?_⟩
  have size := h.size
  have b3 := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have b2 := Nat.le_mul_of_pos_left (3^j*L) (Nat.pow_pos (n := i) (by decide : 0 < 2))
  have hd' : 5 ∣ n-5 := by omega
  have e : 2^i*(3^j*L)+0*5 = n := by omega
  have cost := h.exact g e feeBound big
  apply Nat.lt_of_not_ge
  intro le
  have hi := increase g (n := n-5) (Or.inl hd') 1
  rw [show n-5+1*5 = n by omega] at hi
  obtain ⟨a,b,m,t,o⟩ := exists_optimal g hd'
  have shifted : Optimal u v n a b m (t+1) := by
    have loc := o.position
    have w := o.cost
    exact ⟨o.zero,by omega,by omega⟩
  have enough := Nat.mul_le_mul_left K (show L ≤ K+L by omega)
  have root := h.last_of_bounded hd shifted (Nat.le_trans (Nat.le_of_eq cost) feeBound) (by omega)
  subst m
  have other := h.decompose hd shifted
  rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at other
  have clash := unique h.size big e shifted.position feeBound (by omega)
  omega

private theorem locate {A : Nat} (pos : 0 < A) (le : A ≤ M) :
    ∃ j, M ≤ 3^j*A ∧ 3^j*A < 3*M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases eq : A=M+1
    · exact ⟨0,by simp; omega,by simp; omega⟩
    obtain ⟨j,low,high⟩ := ih (by omega)
    by_cases same : 3^j*A = M
    · refine ⟨j+1,?_,?_⟩ <;> rw [Nat.pow_succ',Nat.mul_assoc] <;> omega
    exact ⟨j,by omega,by omega⟩

private theorem separate (lt : i < a) (e : 2^i*(3^j*L) = 2^a*(3^b*L))
    (hl : 0 < L) : False := by
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at e
  have eq := Nat.eq_of_mul_eq_mul_right hl e
  have le : a ≤ i :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((by decide : Nat.Coprime 2 3).pow a j).dvd_of_dvd_mul_right
        (by rw [eq]; exact Nat.dvd_mul_right _ _))
  omega

/-- Each requested dyadic exponent produces a distinct drop. -/
theorem lower (h : LastCenter u v L) (g : Star u v) (k : Nat)
    (cap : 2^k*L ≤ K) (room : K*(K+L)+K < M) :
    k ≤ (breaks u v M).length := by
  have size := h.size
  apply Cascade.Change.charge (P := fun i x => ∃ j, x=2^i*(3^j*L))
  · intro i small
    have hi := Nat.le_trans (Nat.mul_le_mul_right L
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt small))) cap
    obtain ⟨j,lo,up⟩ := locate (A := 2^i*L)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (show 2^i*L ≤ M by omega)
    rw [Nat.mul_left_comm (3^j) (2^i)] at lo up
    have feeBound : fee L i 0 ≤ K := by
      simp only [fee,Nat.zero_mul,Nat.add_zero,Nat.sub_mul,Nat.one_mul]
      omega
    exact ⟨_,mem_breaks.mpr ⟨lo,up,h.attained g rfl feeBound (by omega)⟩,j,rfl⟩
  intro i a lt _ x first second
  obtain ⟨j,ei⟩ := first
  obtain ⟨b,ea⟩ := second
  exact separate lt (ei.symm.trans ea) (by omega)

/-- A single threshold works for all shell starts M in the upper
estimate. The lower estimate has no additional threshold. -/
theorem logarithmic (h : LastCenter u v L) (g : Star u v) :
    ∃ N, ∀ M k r : Nat, N ≤ M → 4^k*(3*(L*L)) < M → M ≤ 2^r →
      k ≤ (breaks u v M).length ∧ (breaks u v M).length ≤ r := by
  obtain ⟨N,bound⟩ := h.upper g
  refine ⟨N,?_⟩
  intro M k r lo hi cap
  refine ⟨h.lower g k (Nat.le_refl _) ?_,bound M r lo cap⟩
  let A := 2^k*L
  have enough : L ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have size := h.size
  have le := Nat.mul_le_mul_left A enough
  have big := Nat.le_mul_of_pos_left A (by omega : 0 < A)
  have e : 4^k*(3*(L*L)) = 3*(A*A) := by
    unfold A
    rw [show 4^k = 2^k*2^k by rw [← Nat.mul_pow]]
    ac_rfl
  rw [e] at hi
  change A*(A+L)+A < M
  rw [Nat.mul_add]
  omega

end IMark.Long.OffsetGrid.LastCenter
