import IMark.Research.CascadeCollect

/-!
# Separated rational directions

Each sample x has d*x close to a*n for a in {1,2}. If two
samples with the same a agree to small relative error after
multiplication by powers of three, their denominators must have
the same exponent of two. Within one batch the prescribed
spacing rules out a collision as well.
-/

namespace IMark.Long.Cascade

variable {n a b c d D x y z r t : Nat} {P : Nat → Prop}

theorem Near.cancel (h : Near (d*x) (d*y) (d*r)) (pos : 0 < d) :
    Near x y r := by
  have l := h.1
  have u := h.2
  rw [← Nat.mul_add] at l u
  exact ⟨Nat.le_of_mul_le_mul_left l pos,Nat.le_of_mul_le_mul_left u pos⟩

private theorem gap_cost (e : Nat) (he : 1 ≤ e) (h : t ≤ D+e)
    (big : (D+1)*a < n) : t*a < e*n := by
  have l : t ≤ e*(D+1) := by
    have := Nat.le_mul_of_pos_left D he
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have le := Nat.mul_le_mul_right a l
  rw [Nat.mul_assoc] at le
  exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left big he)

private theorem rigid_ratio (hd : d ≤ D)
    (near : Near (b*n) (d*n) ((b+d)*a)) (big : (2*D+1)*a < n) : b = d := by
  rcases Nat.lt_trichotomy b d with lt|eq|gt
  · have e := gap_cost (d-b) (by omega) (by omega) big (t := b+d)
    rw [Nat.mul_sub_right_distrib] at e
    have := near.2
    omega
  · exact eq
  have e := gap_cost (b-d) (by omega) (by omega) big (t := b+d)
  rw [Nat.mul_sub_right_distrib] at e
  have := near.1
  omega

private theorem sums (ha : a ≤ D) :
    t*b*D + a*b*(t*40000000000000) + a*D ≤ (t*b+a)*(40000000000001*D) := by
  have m := Nat.mul_le_mul_right (b*(t*40000000000000)) ha
  rw [show D*(b*(t*40000000000000)) = 40000000000000*(t*b*D) by ac_rfl,
    ← Nat.mul_assoc a] at m
  rw [Nat.add_mul,Nat.mul_left_comm (t*b) 40000000000001,
    Nat.mul_left_comm a 40000000000001]
  omega

private theorem small_error (hd : 1 ≤ D) (big : 1000000000000000000*(D*D) ≤ n) :
    (2*D+1)*(40000000000001*D) < n := by
  have up : 2*D+1 ≤ 3*D := by omega
  have left := Nat.mul_le_mul_right (40000000000001*D) up
  rw [show 3*D*(40000000000001*D) = 40000000000001*3*(D*D) by ac_rfl] at left
  have pos : 0 < D*D := Nat.mul_pos hd hd
  omega

private theorem denom (dap : 1 ≤ a) (da : a ≤ D)
    (hx : Near (a*x) n D) (hy : Near (b*y) n D)
    (close : Near (t*x) y (t*40000000000000))
    (big : 1000000000000000000*(D*D) ≤ n) : t*b = a := by
  have f := hx.symm.mul (t*b)
  have g := close.mul (a*b)
  have h := hy.mul a
  rw [show t*b*(a*x) = a*b*(t*x) by ac_rfl] at f
  rw [Nat.mul_assoc a b y] at g
  have pair := ((f.trans g).trans h).widen (sums da)
  exact rigid_ratio da pair (small_error (Nat.le_trans dap da) big)

private theorem exponents {i j k l : Nat} (eq : 3^t*(2^i*3^j) = 2^k*3^l) : i = k := by
  have cp : Nat.Coprime 2 3 := by decide
  rw [show 3^t*(2^i*3^j) = 2^i*3^(t+j) by rw [Nat.pow_add];ac_rfl] at eq
  have ha : 2^i ∣ 2^k := (cp.pow_left i |>.pow_right l).dvd_of_dvd_mul_right
    (by rw [← eq];exact Nat.dvd_mul_right _ _)
  have hb : 2^k ∣ 2^i := (cp.pow_left k |>.pow_right (t+j)).dvd_of_dvd_mul_right
    (by rw [eq];exact Nat.dvd_mul_right _ _)
  have he := Nat.dvd_antisymm ha hb
  apply Nat.le_antisymm
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq he.symm)

/-- Approximating a ratio by any power of three is impossible
at this precision for two samples of the same type. -/
theorem Seed.no_ratio {s r : Seed} (hs : s.Good P n D) (hr : r.Good P n D)
    (eq : s.a = r.a) (diff : s.Apart r ∨ r.Apart s)
    (big : 1000000000000000000*(D*D) ≤ n) (j : Nat) :
    ¬Near (3^j*s.x) r.x (3^j*40000000000000) := by
  intro close
  obtain ⟨ha,sd,_,sx⟩ := hs
  obtain ⟨_,_,_,rx⟩ := hr
  rw [← eq] at rx
  have mult : n ≤ s.a*n := Nat.le_mul_of_pos_left _ (by omega)
  have relation := denom s.pos sd sx rx close
    (Nat.le_trans big mult)
  have height : r.i = s.i := exponents relation
  have dd : s.d = r.d ∧
      (s.x+100000000000000 ≤ r.x ∨ r.x+100000000000000 ≤ s.x) := by
    unfold Apart at diff
    omega
  rw [dd.1] at relation
  have unit : 3^j = 1 := Nat.eq_of_mul_eq_mul_right r.pos
    (by rw [Nat.one_mul];exact relation)
  rw [unit,Nat.one_mul,Nat.one_mul] at close
  unfold Near at close
  omega

private theorem error_sum (r u : Nat) (one : 1 ≤ r) (small : u ≤ 256) :
    r*((2*(78732*52388480))) + u + (2*(78732*52388480)) ≤ r*40000000000000 := by
  omega

/-- Compare two transported centres after cancelling the smaller
power of three. The endpoint error is small on the original scale. -/
theorem undo {p q i j u H : Nat} (he : j ≤ i) (small : u ≤ 256) (hi : H ≤ 3^j)
    (f : Near (3^i*(5*x)) (u*p) (3^i*((2*(78732*52388480)))))
    (g : Near (3^j*(5*y)) (u*q) (3^j*((2*(78732*52388480)))))
    (h : Near p q H) : Near (3^(i-j)*x) y (3^(i-j)*40000000000000) := by
  let T := 3^(i-j)
  let Q := 3^j
  have tp : 1 ≤ T := Nat.pow_pos (by decide)
  have qp : 0 < Q := Nat.pow_pos (by decide)
  have eq : 3^i = Q*T := by
    unfold Q T
    rw [← Nat.pow_add,Nat.add_sub_of_le he]
  have short := (h.widen hi).mul u
  rw [Nat.mul_comm u (3^j)] at short
  have e := (f.trans short).trans g.symm
  rw [eq,Nat.mul_assoc Q T,Nat.mul_assoc Q T,← Nat.mul_add,← Nat.mul_add] at e
  have z := (e.cancel qp).widen (error_sum T u tp small)
  rw [Nat.mul_left_comm T 5 x] at z
  change Near (T*x) y (T*40000000000000)
  unfold Near at *
  omega

end IMark.Long.Cascade
