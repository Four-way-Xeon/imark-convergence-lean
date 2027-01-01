import IMark.Research.RayWeightRoot

/-!
# Every bounded level of the projection-weight error

Fix the last centre L and a nonnegative error K. Above K(K+L)+K,
the heaps of error K are exactly the disjoint progressions

    2^i * 3^j * L + 5*t,    j = 0,1,2,...

restricted to this tail, where (2^i-1)*L + t*(2*L-5) = K. There are
only finitely many choices of i and t. At K = 0 there is no lower
cutoff, and only the powers-of-three multiples of L occur.
-/

namespace IMark.Long.OffsetGrid.LastCenter

open Rank

variable {u v L n m i j t a b s K : Nat}

private theorem fee_upper (h : LastCenter u v L) (g : Star u v)
    (e : 2^i*(3^j*L)+t*5 = n) : excess u v L n ≤ fee L i t := by
  have p := factor_cost g.pos.1 g.pos.2 (by unfold Star at g; omega) h.zero
    (Factor.one.two.pow i) e
  simp only [Nat.mul_one] at p
  have le := Nat.mul_le_mul_right L p
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 t,
    Nat.mul_assoc 2 (weight u v n),Nat.mul_assoc (2^i) (3^j)] at le
  have cost := fee_eq h.size i t
  rw [excess,Nat.succ_mul,Nat.mul_assoc 2]
  omega

private theorem exponent (hl : 5 ≤ L) (e : 2^i*(3^j*L)+t*5 = n)
    (le : fee L i t ≤ K) (big : K*(K+L)+K < n) : K < 3^j := by
  obtain ⟨power,bound⟩ := fee_bounds hl le
  apply Nat.lt_of_not_ge
  intro small
  have low := Nat.mul_le_mul small power
  rw [Nat.mul_left_comm (3^j) (2^i)] at low
  omega

private theorem mod_shift {d z : Nat} (dvd : d ∣ z) (small : t*5 < d)
    (eq : z+t*5 = n) : n%d = t*5 := by
  rw [← eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.zero_add,Nat.mod_mod,
    Nat.mod_eq_of_lt small]

/-- Even two proposed representations, prior to optimization, must
coincide when both costs fit and the position is large. -/
theorem unique (hl : 5 ≤ L) (big : K*(K+L)+K < n)
    (ei : 2^i*(3^j*L)+t*5 = n) (ea : 2^a*(3^b*L)+s*5 = n)
    (ci : fee L i t ≤ K) (ca : fee L a s ≤ K) :
    i = a ∧ j = b ∧ t = s := by
  have dj := exponent hl ei ci big
  have db := exponent hl ea ca big
  let d := 3^(min j b)
  have size : K < d := by unfold d; rw [Nat.min_def]; split <;> assumption
  have e₁ : d ∣ 2^i*(3^j*L) := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (Nat.min_le_left j b)) _) _
  have e₂ : d ∣ 2^a*(3^b*L) := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (Nat.min_le_right j b)) _) _
  have p := mod_shift e₁ (Nat.lt_of_le_of_lt (fee_bounds hl ci).2 size) ei
  have q := mod_shift e₂ (Nat.lt_of_le_of_lt (fee_bounds hl ca).2 size) ea
  have shift : t = s := by omega
  have eq : 2^i*3^j = 2^a*3^b := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < L)
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have less {i j a b : Nat} (e : 2^i*3^j = 2^a*3^b) : i ≤ a :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((by decide : Nat.Coprime 2 3).pow i b).dvd_of_dvd_mul_right
        (by rw [← e]; exact Nat.dvd_mul_right _ _))
  have ac := Nat.le_antisymm (less eq) (less eq.symm)
  rw [ac] at eq
  have bd := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
  refine ⟨ac,?_,shift⟩
  rcases Nat.lt_trichotomy j b with lt|same|gt
  · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) lt) bd)
  · exact same
  exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 3) gt) bd.symm)

private theorem obtain_ray (h : LastCenter u v L) (g : Star u v)
    (hd : 5 ∣ n) (le : excess u v L n ≤ K) (big : K*(K+L)+K < n) :
    ∃ i j t, 2^i*(3^j*L)+t*5 = n ∧ fee L i t = excess u v L n := by
  obtain ⟨i,j,m,t,o⟩ := exists_optimal g hd
  have base := Nat.mul_le_mul_left K (show L ≤ K+L by omega)
  have eq := h.last_of_bounded hd o le (by omega)
  subst m
  exact ⟨i,j,t,o.position,by simp only [h.decompose hd o,Nat.sub_self,Nat.mul_zero,Nat.zero_add]⟩

/-- On every prescribed progression the displayed cost eventually wins
against every other zero. -/
theorem exact (h : LastCenter u v L) (g : Star u v)
    (e : 2^i*(3^j*L)+t*5 = n) (le : fee L i t ≤ K) (big : K*(K+L)+K < n) :
    excess u v L n = fee L i t := by
  have hd : 5 ∣ n := by
    rw [← e]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd h.dvd _) _)
      (Nat.dvd_mul_left _ _)
  have up := h.fee_upper g e
  obtain ⟨a,b,s,ea,ca⟩ := h.obtain_ray g hd (Nat.le_trans up le) big
  obtain ⟨rfl,rfl,rfl⟩ := unique h.size big e ea le (by omega)
  exact ca.symm

/-- A finite union of disjoint translated ternary rays. -/
theorem level_iff (h : LastCenter u v L) (g : Star u v)
    (hd : 5 ∣ n) (big : K*(K+L)+K < n) :
    excess u v L n = K ↔ ∃ i j t, fee L i t = K ∧ 2^i*(3^j*L)+t*5 = n := by
  constructor
  · intro eq
    obtain ⟨i,j,t,e,f⟩ := h.obtain_ray g hd (Nat.le_of_eq eq) big
    exact ⟨i,j,t,f.trans eq,e⟩
  rintro ⟨i,j,t,c,e⟩
  exact (h.exact g e (Nat.le_of_eq c) big).trans c

/-- Equality in the linear lower bound occurs only on one ray. -/
theorem equality_iff (h : LastCenter u v L) (g : Star u v) (hd : 5 ∣ n) :
    (2*weight u v n+1)*L = n ↔ ∃ j, n = 3^j*L := by
  have size := h.size
  have low := tail_lower size h.last hd
  by_cases zero : n = 0
  · have lo := Nat.le_mul_of_pos_left L (by omega : 0 < 2*weight u v n+1)
    exact iff_of_false (by omega) (fun ⟨j,e⟩ => by
      have := Nat.le_mul_of_pos_left L (Nat.pow_pos (n := j) (by decide : 0 < 3))
      omega)
  have link := h.level_iff g (K := 0) hd (by omega)
  rw [show (2*weight u v n+1)*L = n ↔ excess u v L n = 0 by unfold excess; omega,link]
  constructor
  · rintro ⟨i,j,t,c,e⟩
    obtain ⟨cap,lim⟩ := fee_bounds size (Nat.le_of_eq c)
    have p : 2^i = 1 := by
      have := Nat.le_of_mul_le_mul_right (by omega : 2^i*L ≤ 1*L) (by omega)
      have := Nat.pow_pos (n := i) (by decide : 0 < 2)
      omega
    rw [p,Nat.one_mul] at e
    exact ⟨j,by omega⟩
  rintro ⟨j,e⟩
  exact ⟨0,j,0,by simp [fee],by simp [e]⟩

end IMark.Long.OffsetGrid.LastCenter
