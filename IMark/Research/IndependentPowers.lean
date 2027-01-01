import IMark.Research.PhaseScale
import IMark.Research.ComplexityGapGraph

/-!
# Integer intervals dilated by two multiplicatively independent bases

A finite pigeonhole argument produces close products of powers of a
and b. An overlapping chain of intervals bridges one whole factor a.
Thereafter division by a reduces the coverage problem to that chain.
This is the elementary density argument for the multiplicative
semigroup, stated with half-open integer intervals and no limits.
-/

namespace IMark.Gaps

variable {a b i j x y p : Nat}

def Independent (a b : Nat) :=
  ∀ i j : Nat, 0 < i → 0 < j → a^i ≠ b^j

theorem Independent.of_coprime (ha : 1 < a) (cop : Nat.Coprime a b) : Independent a b := by
  intro i j hi _ eq
  have e := (cop.pow i j).eq_one_of_dvd (by rw [eq]; exact Nat.dvd_refl _)
  have bigger : 1 < a^i := Nat.pow_lt_pow_right ha hi
  omega

theorem Independent.powers (h : Independent a b) (hi : 0 < i) (hj : 0 < j) :
    Independent (a^i) (b^j) := by
  intro u v hu hv
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact h _ _ (Nat.mul_pos hi hu) (Nat.mul_pos hj hv)

namespace Independent

def Product (a b n : Nat) := ∃ i j : Nat, n = a^i*b^j

theorem Product.mul (hx : Product a b x) (hy : Product a b y) : Product a b (x*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  exact ⟨i+k,j+l,by rw [Nat.pow_add,Nat.pow_add]; ac_rfl⟩

theorem Product.pow (hx : Product a b x) (k : Nat) : Product a b (x^k) := by
  obtain ⟨i,j,rfl⟩ := hx
  exact ⟨i*k,j*k,by rw [Nat.mul_pow,Nat.pow_mul,Nat.pow_mul]⟩

private theorem distinct (h : Independent a b) (ha : 1 < a) (hb : 1 < b)
    (ij : i < j) (r s : Nat) : a^i*b^r ≠ a^j*b^s := by
  intro eq
  have same : b^r = a^(j-i)*b^s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a^i from Nat.pow_pos (by omega))
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega : i ≤ j)]
    exact eq
  have sr : s < r := by
    apply (Nat.pow_lt_pow_iff_right hb).mp
    rw [same]
    have big : 1 < a^(j-i) := Nat.pow_lt_pow_right ha (by omega : 0 < j-i)
    simpa using Nat.mul_lt_mul_of_pos_right big (show 0 < b^s from Nat.pow_pos (by omega))
  apply h (j-i) (r-s) (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < b^s from Nat.pow_pos (by omega))
  rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : s ≤ r),same]

private theorem normalize (hb : 1 < b) (hp : 0 < p) (le : p ≤ x) :
    ∃ r, x ≤ p*b^r ∧ p*b^r < b*x := by
  have top : x ≤ p*b^x :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hb)) (Nat.le_mul_of_pos_left _ hp)
  suffices go : ∀ k, x ≤ p*b^k → ∃ r, x ≤ p*b^r ∧ p*b^r < b*x from go x top
  intro k
  induction k with
  | zero =>
    intro h
    refine ⟨0,h,?_⟩
    have big := Nat.mul_lt_mul_of_pos_right hb (by omega : 0 < x)
    simp only [Nat.pow_zero,Nat.mul_one,Nat.one_mul] at *
    omega
  | succ k ih =>
    intro h
    by_cases e : x ≤ p*b^k
    · exact ih e
    refine ⟨k+1,h,?_⟩
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm b x]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem close (h : Independent a b) (ha : 1 < a) (hb : 1 < b) (hp : 0 < p) :
    ∃ x y, 0 < x ∧ Product a b x ∧ Product a b y ∧ x < y ∧ p*y < (p+1)*x := by
  let m := p*b
  let T := a^m
  have mt : 0 < m := Nat.mul_pos hp (by omega)
  have pos : 0 < T := Nat.pow_pos (by omega)
  have ex (i : Nat) : ∃ r, i ≤ m → T ≤ a^i*b^r ∧ a^i*b^r < b*T := by
    by_cases lo : i ≤ m
    · obtain ⟨r,fit⟩ := normalize hb (Nat.pow_pos (by omega : 0 < a))
        (Nat.pow_le_pow_right (by omega : 0 < a) lo)
      exact ⟨r,fun _ => fit⟩
    exact ⟨0,fun hi => (lo hi).elim⟩
  obtain ⟨r,inRange⟩ := Classical.skolem.mp ex
  let v := fun i => a^i*b^(r i)
  let q := fun i => p*v i/T
  have bound (i : Nat) (le : i ≤ m) : q i < m := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold m
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (inRange i le).2 hp
  let bin := fun i => if le : i ≤ m then (⟨q i,bound i le⟩ : Fin m) else ⟨0,mt⟩
  obtain ⟨i,j,ij,hj,eq⟩ := collision bin
  have hi : i ≤ m := by omega
  have same : q i = q j := by
    simpa only [bin,dite_eq_left hi,dite_eq_left hj] using congrArg Fin.val eq
  have near {s t : Nat} (hs : s ≤ m) (e : q s = q t) : p*v t < (p+1)*v s := by
    have lo : q s*T ≤ p*v s := Nat.div_mul_le_self _ _
    have high : p*v t < (q t+1)*T := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have low : T ≤ v s := (inRange s hs).1
    rw [← e,Nat.succ_mul] at high
    rw [Nat.succ_mul]
    omega
  have member (s) : Product a b (v s) := ⟨_,_,rfl⟩
  rcases Nat.lt_or_gt_of_ne (h.distinct ha hb ij (r i) (r j)) with lt|lt
  · exact ⟨v i,v j,Nat.lt_of_lt_of_le pos (inRange i hi).1,member _,member _,lt,near hi same⟩
  · exact ⟨v j,v i,Nat.lt_of_lt_of_le pos (inRange j hj).1,member _,member _,lt,near hj same.symm⟩

private theorem bridge (hx : Product a b x) (hy : Product a b y)
    (near : p*y < (p+1)*x) (k : Nat) {d n : Nat} (hd : Product a b d)
    (lo : p*d*x^k ≤ n) (hi : n < p*d*y^k) :
    ∃ z, Product a b z ∧ p*z ≤ n ∧ n < (p+1)*z := by
  induction k generalizing d with
  | zero => simp only [Nat.pow_zero,Nat.mul_one] at lo hi; omega
  | succ k ih =>
    by_cases edge : p*(d*y)*x^k ≤ n
    · apply ih (hd.mul hy) edge
      rw [Nat.pow_succ] at hi
      exact Nat.lt_of_lt_of_eq hi (by ac_rfl)
    refine ⟨d*x^(k+1),hd.mul (hx.pow _),by rwa [← Nat.mul_assoc],?_⟩
    calc
      _ < p*(d*y)*x^k := Nat.lt_of_not_ge edge
      _ = p*y*(d*x^k) := by ac_rfl
      _ ≤ (p+1)*x*(d*x^k) := Nat.mul_le_mul_right _ (Nat.le_of_lt near)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Every large integer has the prescribed quotient by a product of
powers of the two bases. -/
theorem cover (h : Independent a b) (ha : 1 < a) (hb : 1 < b) (hp : 0 < p) :
    ∃ T, ∀ n, T ≤ n → ∃ d, Product a b d ∧ p*d ≤ n ∧ n < (p+1)*d := by
  obtain ⟨x,y,pos,hx,hy,lt,near⟩ := h.close ha hb hp
  obtain ⟨r,_,big,_⟩ := Long.PhaseScale.overtakes pos lt
  let k := (r+1)*a
  have enough : a*x^k ≤ y^k := by
    unfold k
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_pow_self (n := a) (by decide : 1 < 2))))
      (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left big a)
  let T := p*x^k
  have posT : 0 < T := Nat.mul_pos hp (Nat.pow_pos pos)
  have posa : 0 < a := by omega
  refine ⟨T,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases low : n < a*T
    · apply bridge hx hy near k (d := 1) ⟨0,0,rfl⟩ (by simpa using hn)
      rw [Nat.mul_one]
      apply Nat.lt_of_lt_of_le low
      unfold T
      rw [Nat.mul_left_comm a p]
      exact Nat.mul_le_mul_left _ enough
    have le : T ≤ n/a := (Nat.le_div_iff_mul_le posa).mpr (by rw [Nat.mul_comm]; omega)
    obtain ⟨d,hd,lo,hi⟩ := ih _ (Nat.div_lt_self (by omega : 0 < n) ha) le
    have ma : Product a b a := ⟨1,0,by simp⟩
    refine ⟨d*a,hd.mul ma,?_,?_⟩
    · rw [← Nat.mul_assoc]
      exact (Nat.le_div_iff_mul_le posa).mp lo
    rw [← Nat.mul_assoc]
    exact (Nat.div_lt_iff_lt_mul posa).mp hi

end Independent

end IMark.Gaps
