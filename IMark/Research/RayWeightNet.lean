import IMark.Research.PhaseScale

/-!
# Approximating a large target in prescribed exponent classes

For any fixed positive r, products 2^(ri) 3^(rj) have arbitrarily
small relative gaps far out. For a prescribed accuracy the exponent
i can even be restricted to a fixed bounded set, independently of
the target. Only division by 3^r is used to reduce large targets.
-/

namespace IMark.Long.OffsetGrid.WeightNet

variable {r k a b m n x y : Nat}

private def Product (r d : Nat) := ∃ i j, d = 2^(r*i)*3^(r*j)

private theorem Product.pos (h : Product r x) : 0 < x := by
  obtain ⟨i,j,rfl⟩ := h
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem Product.mul (h : Product r x) (h' : Product r y) : Product r (x*y) := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := h'
  refine ⟨i+u,j+v,?_⟩
  rw [Nat.mul_add,Nat.mul_add,Nat.pow_add,Nat.pow_add]
  ac_rfl

private theorem Product.pow (h : Product r x) (n : Nat) : Product r (x^n) := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih => rw [Nat.pow_succ]; exact ih.mul h

private theorem powered (h : PhaseScale.Smooth x) (r : Nat) : Product r (x^r) := by
  obtain ⟨i,j,rfl⟩ := h
  refine ⟨2*i,j,?_⟩
  rw [Nat.mul_pow,show 4=2^2 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    show 2*(i*r) = r*(2*i) by ac_rfl,Nat.mul_comm j r]

private theorem close (k r : Nat) (hk : 0 < k) (hr : 0 < r) :
    ∃ a b, Product r a ∧ Product r b ∧ a < b ∧ k*b ≤ (k+1)*a := by
  let q := r*k
  have pos : 0 < q := Nat.mul_pos hr hk
  obtain ⟨x,y,hx,hy,lt,approx,_⟩ := PhaseScale.close (q+r) (by omega)
  have grow (i : Nat) (hi : i ≤ r) : q*y^i ≤ (q+i)*x^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (q+i)*y ≤ (q+i+1)*x := by
        have t := Nat.mul_le_mul_right (y-x) (show q+i ≤ q+r by omega)
        rw [Nat.mul_sub,Nat.mul_sub] at t
        rw [Nat.succ_mul] at approx ⊢
        omega
      calc
        _ = q*y^i*y := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (q+i)*x^i*y := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (q+i)*y*x^i := by ac_rfl
        _ ≤ (q+i+1)*x*x^i := Nat.mul_le_mul_right _ step
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨x^r,y^r,powered hx _,powered hy _,Nat.pow_lt_pow_left lt (Nat.ne_of_gt hr),?_⟩
  have e := grow r (Nat.le_refl _)
  unfold q at e
  rw [← Nat.mul_succ,Nat.mul_assoc,Nat.mul_assoc] at e
  exact Nat.le_of_mul_le_mul_left e hr

private def Near (r k m n : Nat) :=
  ∃ d, Product r d ∧ d*m ≤ n ∧ k*(n+1) ≤ (k+1)*(d*m)

private theorem bridge (ha : Product r a) (hb : Product r b)
    (h : k*b ≤ (k+1)*a) (p : Nat)
    (hl : a^p*m ≤ n) (hu : n < b^p*m) : Near r k m n := by
  induction p generalizing m with
  | zero => simp at hl hu; omega
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at hl hu
    by_cases he : a^p*(b*m) ≤ n
    · obtain ⟨d,hd,lo,up⟩ := ih he hu
      exact ⟨d*b,hd.mul hb,by rwa [Nat.mul_assoc],by rwa [Nat.mul_assoc]⟩
    refine ⟨a^p*a, (ha.pow _).mul ha, by rwa [Nat.mul_assoc], ?_⟩
    calc
      _ ≤ k*(a^p*(b*m)) := Nat.mul_le_mul_left _ (by omega)
      _ = k*b*(a^p*m) := by ac_rfl
      _ ≤ (k+1)*a*(a^p*m) := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl

theorem dense (k r m : Nat) (hk : 0 < k) (hr : 0 < r) (hm : 0 < m) :
    ∃ B N, ∀ n, N ≤ n → ∃ i j, 2^(r*i) ≤ B ∧
      2^(r*i)*3^(r*j)*m ≤ n ∧ k*(n+1) ≤ (k+1)*(2^(r*i)*3^(r*j)*m) := by
  obtain ⟨a,b,ha,hb,lt,h⟩ := close k r hk hr
  obtain ⟨t,_,grow,_⟩ := PhaseScale.overtakes ha.pos lt
  let D := 3^r
  let p := (t+1)*D
  have wide : D*a^p ≤ b^p := by
    have e := Nat.pow_le_pow_left grow D
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at e
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_pow_self (by decide)))) e
  let L := a^p*m
  have dpos : 1 < D := Nat.one_lt_pow (Nat.ne_of_gt hr) (by decide)
  have pos : 0 < L := Nat.mul_pos (Nat.pow_pos ha.pos) hm
  refine ⟨D*L,L,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases short : n < D*L
    · have cap := Nat.mul_le_mul_right m wide
      rw [Nat.mul_assoc] at cap
      obtain ⟨d,⟨i,j,eq⟩,lo,hi⟩ := bridge ha hb h p hn (Nat.lt_of_lt_of_le short cap)
      rw [eq] at lo hi
      have lower := Nat.le_mul_of_pos_right (2^(r*i))
        (Nat.pow_pos (n := r*j) (by decide : 0 < 3))
      have large := Nat.le_mul_of_pos_right (2^(r*i)*3^(r*j)) hm
      exact ⟨i,j,by omega,lo,hi⟩
    have lt' : n/D < n := Nat.div_lt_self (by omega) dpos
    have inside : L ≤ n/D := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr
      (by rw [Nat.mul_comm]; omega)
    obtain ⟨i,j,lim,lo,hi⟩ := ih (n/D) lt' inside
    have eq : 2^(r*i)*3^(r*(j+1))*m = D*(2^(r*i)*3^(r*j)*m) := by
      unfold D
      rw [Nat.mul_succ,Nat.pow_add]
      ac_rfl
    refine ⟨i,j+1,lim,?_,?_⟩
    · rw [eq]
      exact Nat.le_trans (Nat.mul_le_mul_left D lo) (Nat.mul_div_le _ _)
    rw [eq]
    calc
      _ ≤ k*(D*(n/D+1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n (by omega))
      _ = D*(k*(n/D+1)) := by ac_rfl
      _ ≤ D*((k+1)*(2^(r*i)*3^(r*j)*m)) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl

end IMark.Long.OffsetGrid.WeightNet
