import IMark.Research.TernaryDefs
import IMark.Research.PhaseScale

/-!
# A finite transfer principle on ternary scales

If every interval contains a ternary gap, we can find an interval that
is a gap simultaneously for any finite number of dyadic dilations.
A transfer to strict subintervals suffices to propagate one such gap
through every power of two. We then overlap finitely many smooth
dilations to cover a full factor of three, and hence an entire tail.

Only the transfer step depends on the application. The covering uses
exact integer inequalities, including at the endpoints.
-/

namespace IMark.Ternary

variable {P : Nat → Prop} {K d a b l h : Nat}

private theorem Gap.inside (g : Gap P d a b) (hl : a ≤ l) (hh : h ≤ b) :
    Gap P d l h := by
  obtain ⟨N,f⟩ := g
  exact ⟨N, fun k hk m lo hi => f k hk m
    (Nat.le_trans (Nat.mul_le_mul_right _ hl) lo)
    (Nat.le_trans hi (Nat.mul_le_mul_right _ hh))⟩

private theorem Gap.pow3 (g : Gap P d a b) (r : Nat) :
    Gap P d (a*3^r) (b*3^r) := by
  obtain ⟨N,f⟩ := g
  refine ⟨N, ?_⟩
  intro k hk m lo hi
  apply f (r+k) (by omega) m
  · simpa only [Nat.pow_add, Nat.mul_assoc] using lo
  · simpa only [Nat.pow_add, Nat.mul_assoc] using hi

private theorem Gap.double (g : Gap P d a b) :
    Gap P (d*2) (a*2) (b*2) := by
  obtain ⟨N,f⟩ := g
  refine ⟨N, ?_⟩
  intro k hk m lo hi
  rw [Nat.mul_right_comm a 2, Nat.mul_right_comm d 2] at lo
  rw [Nat.mul_right_comm b 2, Nat.mul_right_comm d 2] at hi
  exact f k hk m (Nat.le_of_mul_le_mul_right lo (by decide))
    (Nat.le_of_mul_le_mul_right hi (by decide))

/-- Adding a dyadic level shifts every old level up by one. Apply ND
inside the doubled interval to fill in the new level zero. -/
theorem ND.simultaneous (nd : ND P) (K : Nat) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ ∀ i, i ≤ K → Gap P (2^i) a b := by
  induction K with
  | zero =>
    obtain ⟨r,l,h,hl,lh,_,g⟩ := nd 1 2 (by decide) (by decide)
    refine ⟨l,h,by omega,lh,?_⟩
    intro i hi
    simpa [show i = 0 by omega] using g
  | succ K ih =>
    obtain ⟨a,b,ha,hab,g⟩ := ih
    obtain ⟨r,l,h,hl,lh,hh,f⟩ := nd (a*2) (b*2) (by omega) (by omega)
    refine ⟨l,h,by omega,lh,?_⟩
    intro i hi
    cases i with
    | zero => exact f
    | succ i =>
      rw [Nat.pow_succ]
      exact ((g i (by omega)).double.pow3 r).inside (by omega) (by omega)

/-- A margin of two at each end costs one unit when passing to a
strict subinterval. Doubling restores both margins exactly. -/
private theorem iterated (step : Transfer P K) (ha : 0 < a) (hab : a+2 < b)
    (g : ∀ i, 1 ≤ i → i ≤ K → Gap P (2^i) a (b+2)) (n : Nat) :
    ∃ l, 0 < l ∧ l+2 = (a+2)*2^n ∧
      ∀ i, i ≤ K → Gap P (2^i) (l+1) (b*2^n+1) := by
  have transfer (x y : Nat) (hx : 0 < x) (hxy : x+2 < y)
      (u : ∀ i, 1 ≤ i → i ≤ K → Gap P (2^i) x (y+2)) :
      ∀ i, i ≤ K → Gap P (2^i) (x+1) (y+1) := by
    intro i hi
    cases i with
    | zero => exact step x (y+2) hx (by omega) u (x+1) (y+1) (by omega) (by omega) (by omega)
    | succ i => exact (u _ (by omega) hi).inside (by omega) (by omega)
  induction n with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    exact ⟨a,ha,rfl,transfer a b ha hab g⟩
  | succ n ih =>
    obtain ⟨x,hx,ex,f⟩ := ih
    have lt := Nat.mul_lt_mul_of_pos_right hab (show 0 < 2^n from Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    refine ⟨(x+1)*2,by omega,by omega,transfer _ _ (by omega) (by omega) ?_⟩
    intro i hi hk
    cases i with
    | zero => omega
    | succ i =>
      rw [Nat.pow_succ, show b*2^n*2+2 = (b*2^n+1)*2 by omega]
      exact (f i (by omega)).double

/-- Find a fixed interval that avoids P at every dyadic dilation,
with the threshold on the ternary exponent allowed to vary. -/
theorem dyadic_gaps (nd : ND P) (step : Transfer P K) :
    ∃ a b : Nat, 0 < a ∧ a < b ∧ ∀ n : Nat, Gap P 1 (a*2^n) (b*2^n) := by
  obtain ⟨a,b,ha,hab,g⟩ := nd.simultaneous K
  have gg (i : Nat) (_hi : 1 ≤ i) (hk : i ≤ K) : Gap P (2^i) (a*9) (b*9-2+2) := by
    rw [show b*9-2+2 = b*9 by omega]
    exact (g i hk).pow3 2
  refine ⟨a*9+2,b*9-2,by omega,by omega,?_⟩
  intro n
  obtain ⟨l,_,el,f⟩ := iterated step (by omega) (by omega) gg n
  exact (f 0 (by omega)).inside (by omega) (by omega)

private theorem Gap.join (f : Gap P d a b) (g : Gap P d l h) (overlap : l ≤ b) :
    Gap P d a h := by
  obtain ⟨N,u⟩ := f
  obtain ⟨M,v⟩ := g
  refine ⟨N+M,?_⟩
  intro k hk m lo hi
  by_cases t : d*m ≤ b*3^k
  · exact u k (by omega) m lo t
  · have := Nat.mul_le_mul_right (3^k) overlap
    exact v k (by omega) m (by omega) hi

/-- Once a gap spans a factor of three, its consecutive ternary
dilations cover every integer in a tail. -/
theorem Gap.tail (g : Gap P 1 a b) (ha : 0 < a) (wide : 3*a ≤ b) :
    ∃ N, ∀ m, N ≤ m → ¬ P m := by
  obtain ⟨N,f⟩ := g
  have cover (u : Nat) : ∃ k, N ≤ k ∧ a*3^k ≤ a*3^N+u ∧ a*3^N+u < a*3^(k+1) := by
    induction u with
    | zero =>
      refine ⟨N,Nat.le_refl _,Nat.le_refl _,?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) ha
    | succ u ih =>
      obtain ⟨k,hk,lo,hi⟩ := ih
      by_cases t : a*3^N+u+1 < a*3^(k+1)
      · exact ⟨k,hk,by omega,t⟩
      · have lt : a*3^(k+1) < a*3^(k+1+1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) ha
        exact ⟨k+1,by omega,by omega,by omega⟩
  refine ⟨a*3^N,?_⟩
  intro m hm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨k,hk,lo,hi⟩ := cover u
  have up : a*3^(k+1) ≤ b*3^k := by
    rw [Nat.pow_succ, show a*(3^k*3) = 3*a*3^k by ac_rfl]
    exact Nat.mul_le_mul_right _ wide
  exact f k hk _ (by omega) (by omega)

open Long.PhaseScale

private theorem smooth_mul {x y : Nat} (hx : Smooth x) (hy : Smooth y) :
    Smooth (x*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  exact ⟨i+k,j+l,by rw [Nat.pow_add, Nat.pow_add]; ac_rfl⟩

/-- For smooth x < y whose ratio fits inside the interval, the
n + 1 factors x^n, x^(n-1)*y, ..., y^n give overlapping gaps. -/
private theorem chain {x y : Nat} (hx : Smooth x) (hy : Smooth y) (xy : x < y)
    (fits : a*y ≤ b*x) (g : ∀ c, Smooth c → Gap P 1 (a*c) (b*c)) (n : Nat) :
    ∀ c, Smooth c → Gap P 1 (a*c*x^n) (b*c*y^n) := by
  induction n with
  | zero => simpa using g
  | succ n ih =>
    intro c hc
    have left := ih (c*x) (smooth_mul hc hx)
    have right := ih (c*y) (smooth_mul hc hy)
    have middle : a*(c*y)*x^n ≤ b*(c*x)*y^n := by
      calc
        _ = a*y*c*x^n := by ac_rfl
        _ ≤ b*x*c*y^n := Nat.mul_le_mul (Nat.mul_le_mul_right _ fits)
          (Nat.pow_le_pow_left (Nat.le_of_lt xy) _)
        _ = _ := by ac_rfl
    rw [Nat.pow_succ, Nat.pow_succ, show a*c*(x^n*x) = a*(c*x)*x^n by ac_rfl,
      show b*c*(y^n*y) = b*(c*y)*y^n by ac_rfl]
    exact left.join right middle

/-- Every fixed dyadic dilation may have its own ternary threshold.
Only finitely many dilations are needed to exclude an entire tail. -/
theorem finite_of_dyadic (ha : 0 < a) (hab : a < b)
    (g : ∀ n : Nat, Gap P 1 (a*2^n) (b*2^n)) :
    ∃ N, ∀ m, N ≤ m → ¬ P m := by
  have smooth (c : Nat) (hc : Smooth c) : Gap P 1 (a*c) (b*c) := by
    obtain ⟨i,j,rfl⟩ := hc
    have h := (g (2*i)).pow3 j
    rw [Nat.pow_mul, show (2:Nat)^2 = 4 by rfl, Nat.mul_assoc a, Nat.mul_assoc b] at h
    exact h
  obtain ⟨x,y,hx,hy,xy,near,_⟩ := close a ha
  have pos : 0 < x := by
    obtain ⟨i,j,rfl⟩ := hx
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have fits := Nat.le_trans (Nat.le_of_lt near) (Nat.mul_le_mul_right x hab)
  obtain ⟨k,_,big,_⟩ := overtakes pos xy
  let n := (k+1)*2
  have wide : 4*x^n ≤ y^n := by
    unfold n
    rw [Nat.pow_mul x, Nat.pow_mul y, show 4 = 2^2 by rfl, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left big 2
  have gap := chain hx hy xy fits smooth n 1 ⟨0,0,rfl⟩
  rw [Nat.mul_one, Nat.mul_one] at gap
  apply gap.tail (Nat.mul_pos ha (Nat.pow_pos pos))
  calc
    3*(a*x^n) = a*(3*x^n) := by ac_rfl
    _ ≤ b*y^n := Nat.mul_le_mul (Nat.le_of_lt hab) (by omega)

/-- A nowhere dense set of ternary limit points and a finite transfer
rule force eventual emptiness. No common scale threshold is assumed. -/
theorem finite_of_nd (nd : ND P) (step : Transfer P K) :
    ∃ N, ∀ m, N ≤ m → ¬ P m := by
  obtain ⟨a,b,ha,hab,g⟩ := dyadic_gaps nd step
  exact finite_of_dyadic ha hab g

end IMark.Ternary
