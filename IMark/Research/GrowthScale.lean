import IMark.Research.GrowthApprox

/-!
# Forward transport forces interior in an independent base

For arbitrarily high targets, transport sends each marked point to
another one at a bounded multiplicative distance from the target.
Its projection back to the initial scale is within an additive E.
The numerator is a power of three and the denominator ranges over
a fixed finite family of powers of two.

First absorb the bounded uncertainty at the target into a finite
union of integer dilations. A gap for that union then excludes all
sufficiently large ternary dilations of the original set, with the
threshold on the base-b exponent allowed to depend on the dilation.
Finally a finite chain of overlapping intervals covers one entire
base-b period. All coordinates and estimates are integral.
-/

namespace IMark.GrowthScale

variable {P Q : Nat → Prop} {a b c d h l U D : Nat}

def Gap (b : Nat) (P : Nat → Prop) (l h : Nat) : Prop :=
  ∃ N, ∀ k, N ≤ k → ∀ x, l*b^k ≤ x → x ≤ h*b^k → ¬ P x

def ND (b : Nat) (P : Nat → Prop) : Prop :=
  ∀ l h : Nat, 0 < l → l < h → ∃ r x y : Nat,
    l*b^r < x ∧ x < y ∧ y < h*b^r ∧ Gap b P x y

/-- The transport interface, with U bounding the exponent of two. -/
def Climb (P : Nat → Prop) (U : Nat) : Prop :=
  ∃ B E M : Nat, ∀ x n : Nat, B ≤ x → x ≤ n → P x →
    ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ P y ∧ u ≤ U ∧
      2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E

/-- Union of the first D positive dilations of a predicate. -/
def Expanded (P : Nat → Prop) (D z : Nat) :=
  ∃ d x, 0 < d ∧ d ≤ D ∧ P x ∧ z = d*x

private theorem ND.dilate (nd : ND b P) (hb : 1 < b) (hd : 0 < d) :
    ND b (fun z => ∃ x, P x ∧ z = d*x) := by
  intro l h hl lh
  let s := 2*d+2
  let x := l*b^s/d+1
  have lo : l*b^s < d*x := by
    have := Nat.div_add_mod (l*b^s) d
    have := Nat.mod_lt (l*b^s) hd
    unfold x
    rw [Nat.mul_succ]
    omega
  have hi : d*(x+1) < h*b^s := by
    have e := Nat.mul_le_mul_right (b^s) lh
    rw [Nat.succ_mul] at e
    have := Nat.lt_pow_self (n := s) hb
    have := Nat.div_add_mod (l*b^s) d
    unfold x
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  obtain ⟨r,a,c,ha,ac,hc,N,g⟩ := nd x (x+1) (Nat.succ_pos _) (by omega)
  refine ⟨s+r,d*a,d*c,?_,Nat.mul_lt_mul_of_pos_left ac hd,?_,N,?_⟩
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (by omega)))
      (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ha hd)
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hc hd)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by omega)))
  · rintro k hk z lo hi ⟨y,hy,rfl⟩
    rw [Nat.mul_assoc] at lo hi
    exact g k hk y (Nat.le_of_mul_le_mul_left lo hd) (Nat.le_of_mul_le_mul_left hi hd) hy

/-- Finite positive dilations preserve nowhere density at base b. -/
theorem ND.expanded (nd : ND b P) (hb : 1 < b) (D : Nat) :
    ND b (Expanded P D) := by
  induction D with
  | zero =>
    intro l h hl lh
    have big : 3 < b^3 := Nat.lt_pow_self hb
    have := Nat.mul_le_mul_right (b^3) lh
    rw [Nat.succ_mul] at this
    refine ⟨3,l*b^3+1,l*b^3+2,by omega,by omega,by omega,0,?_⟩
    rintro _ _ _ _ _ ⟨d,_,hd,dh,_⟩
    omega
  | succ D ih =>
    intro l h hl lh
    obtain ⟨r,a,c,ha,ac,hc,T,g⟩ := ih l h hl lh
    obtain ⟨s,x,y,hx,xy,hy,N,f⟩ := nd.dilate hb (Nat.succ_pos D) a c (by omega) ac
    refine ⟨r+s,x,y,?_,xy,?_,N+T,?_⟩
    · rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by omega))) hx
    · rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.lt_trans hy (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by omega)))
    · rintro k hk z lo hi ⟨d,w,hd,dh,hw,rfl⟩
      by_cases e : d = D+1
      · subst d
        exact f k (by omega) _ lo hi ⟨w,hw,rfl⟩
      apply g (s+k) (by omega) (d*w) _ _ ⟨d,w,hd,by omega,hw,rfl⟩
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hx)) lo
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_of_lt hy))

/-- Choose the target 2*x*3^s. The returned exponent lies between s
and s+J, where J depends only on the permitted multiplicative span.
Multiplication by the missing power of three aligns the target. -/
private theorem Climb.aligned (climb : Climb P U) :
    ∃ B E D J : Nat, ∀ x, B ≤ x → P x → ∀ v, J ≤ v →
      ∃ z, Expanded P D z ∧ 3^v*x ≤ z+3^v*E ∧ z ≤ 3^v*(x+E) := by
  obtain ⟨B,E,M,up⟩ := climb
  let J := 4*2^U*M
  refine ⟨B+2*E+1,E,2^U*3^J,J,?_⟩
  intro x hx px v hv
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le hv
  let n := 3^s*(2*x)
  have ps : 0 < 3^s := Nat.pow_pos (by decide)
  have xn : x ≤ n := Nat.le_trans (by omega : x ≤ 2*x) (Nat.le_mul_of_pos_left _ ps)
  obtain ⟨y,i,r,lo,hi,py,hu,big,small⟩ := up x n (by omega) xn px
  have pi : 0 < 2^i := Nat.pow_pos (by decide)
  have sr : s ≤ r := by
    by_cases e : s ≤ r
    · exact e
    have h₁ := Nat.le_mul_of_pos_left y pi
    have h₂ := Nat.mul_le_mul_right (x+E)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ s by omega))
    have h₃ : 3^s*(x+E) < n := Nat.mul_lt_mul_of_pos_left (by omega) ps
    omega
  have rv : r ≤ v := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
    have e := Nat.mul_le_mul_left (3^r) (show 2*E ≤ x by omega)
    rw [Nat.mul_left_comm] at e
    calc
      _ ≤ 2*(2^i*y) := by omega
      _ ≤ 2*(2^U*(M*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) hu) (Nat.le_of_lt hi))
      _ = J*3^s*x := by unfold J n; rw [show 4=2*2 by decide]; ac_rfl
      _ ≤ 3^J*3^s*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.le_of_lt (Nat.lt_pow_self (by decide))))
      _ = _ := by rw [← Nat.pow_add,eq]
  have power : 3^(v-r)*3^r = 3^v := by rw [← Nat.pow_add,Nat.sub_add_cancel rv]
  have bound : 2^i*3^(v-r) ≤ 2^U*3^J :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
      (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨3^(v-r)*(2^i*y),⟨_,y,Nat.mul_pos pi (Nat.pow_pos (by decide)),bound,py,by ac_rfl⟩,?_,?_⟩
  · have h := Nat.mul_le_mul_left (3^(v-r)) small
    rwa [Nat.mul_add,← Nat.mul_assoc,power,← Nat.mul_assoc (3^(v-r)) (3^r),power] at h
  · have h := Nat.mul_le_mul_left (3^(v-r)) big
    rwa [← Nat.mul_assoc (3^(v-r)) (3^r),power] at h

/-- A gap for all large ternary dilations. The inner threshold on k
is deliberately chosen after the exponent v is fixed. -/
private def Stable (b : Nat) (P : Nat → Prop) (a c : Nat) : Prop :=
  ∃ J, ∀ v, J ≤ v → ∃ N, ∀ k, N ≤ k → ∀ x,
    a*b^k ≤ 3^v*x → 3^v*x ≤ c*b^k → ¬ P x

private theorem stable_of_nd (climb : Climb P U) (hb : 1 < b) (nd : ND b P) :
    ∃ a c, 0 < a ∧ a < c ∧ Stable b P a c := by
  obtain ⟨B,E,D,J,aligned⟩ := climb.aligned
  obtain ⟨_,l,h,_,lh,_,T,g⟩ := nd.expanded hb D 1 2 (by decide) (by decide)
  have wide := Nat.mul_le_mul_right (b^3) lh
  rw [Nat.succ_mul] at wide
  have big : 3 < b^3 := Nat.lt_pow_self hb
  refine ⟨l*b^3+1,h*b^3-1,by omega,by omega,J,?_⟩
  intro v hv
  refine ⟨T+3^v*B+3^v*E,?_⟩
  intro k hk x lo hi px
  have size := Nat.lt_pow_self (n := k) hb
  rw [Nat.succ_mul] at lo
  have lower : B ≤ x := Nat.le_of_mul_le_mul_left (by omega : 3^v*B ≤ 3^v*x)
    (Nat.pow_pos (by decide))
  obtain ⟨z,hz,low,high⟩ := aligned x lower px v hv
  have top : (h*b^3-1)*b^k+b^k = h*b^3*b^k := by
    rw [← Nat.succ_mul,show Nat.succ (h*b^3-1) = h*b^3 by omega]
  rw [Nat.mul_add] at high
  apply g (3+k) (by omega) z _ _ hz
  · rw [Nat.pow_add,← Nat.mul_assoc]; omega
  · rw [Nat.pow_add,← Nat.mul_assoc]; omega

private theorem Stable.dilate (g : Stable b P a c) (hd : Smooth b d) :
    Stable b P (a*d) (c*d) := by
  obtain ⟨i,j,rfl⟩ := hd
  obtain ⟨J,h⟩ := g
  refine ⟨J+i,?_⟩
  intro v hv
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show i ≤ v by omega)
  obtain ⟨N,t⟩ := h r (by omega)
  refine ⟨N,?_⟩
  intro k hk x lo hi
  have scale (z : Nat) : z*(3^i*b^j)*b^k = 3^i*(z*b^(j+k)) := by
    rw [Nat.pow_add]
    ac_rfl
  rw [hr,Nat.pow_add,scale, Nat.mul_assoc (3^i) (3^r)] at lo hi
  exact t (j+k) (by omega) x
    (Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide)))
    (Nat.le_of_mul_le_mul_left hi (Nat.pow_pos (by decide)))

private theorem Stable.join (f : Stable b P a c) (g : Stable b P l h) (overlap : l ≤ c) :
    Stable b P a h := by
  obtain ⟨I,s⟩ := f
  obtain ⟨J,t⟩ := g
  refine ⟨I+J,?_⟩
  intro v hv
  obtain ⟨M,u⟩ := s v (by omega)
  obtain ⟨N,w⟩ := t v (by omega)
  refine ⟨M+N,?_⟩
  intro k hk x lo hi
  by_cases e : 3^v*x ≤ c*b^k
  · exact u k (by omega) x lo e
  · have := Nat.mul_le_mul_right (b^k) overlap
    exact w k (by omega) x (by omega) hi

private theorem Stable.chain {x y : Nat} (g : Stable b P a c)
    (hx : Smooth b x) (hy : Smooth b y) (xy : x < y) (fits : a*y ≤ c*x) (n : Nat) :
    ∀ d, Smooth b d → Stable b P (a*d*x^n) (c*d*y^n) := by
  induction n with
  | zero => simpa using (fun d hd => g.dilate (d := d) hd)
  | succ n ih =>
    intro d hd
    have left := ih (d*x) (hd.mul hx)
    have right := ih (d*y) (hd.mul hy)
    have middle : a*(d*y)*x^n ≤ c*(d*x)*y^n := by
      calc
        _ = a*y*d*x^n := by ac_rfl
        _ ≤ c*x*d*y^n := Nat.mul_le_mul (Nat.mul_le_mul_right _ fits)
          (Nat.pow_le_pow_left (Nat.le_of_lt xy) _)
        _ = _ := by ac_rfl
    rw [Nat.pow_succ,Nat.pow_succ,show a*d*(x^n*x) = a*(d*x)*x^n by ac_rfl,
      show c*d*(y^n*y) = c*(d*y)*y^n by ac_rfl]
    exact left.join right middle

private theorem Stable.tail (g : Stable b P a c) (hb : 1 < b) (ha : 0 < a)
    (wide : b*a ≤ c) : ∃ N, ∀ x, N ≤ x → ¬ P x := by
  obtain ⟨J,f⟩ := g
  obtain ⟨T,h⟩ := f J (Nat.le_refl _)
  have grow (k : Nat) : a*b^k < a*b^(k+1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb (by omega)) ha
  have bracket (z : Nat) (hz : a*b^T ≤ z) :
      ∃ k, T ≤ k ∧ a*b^k ≤ z ∧ z < a*b^(k+1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hz
    clear hz
    induction u with
    | zero => exact ⟨T,Nat.le_refl _,Nat.le_refl _,grow T⟩
    | succ u ih =>
      obtain ⟨k,hk,h₁,h₂⟩ := ih
      by_cases e : a*b^T+u+1 < a*b^(k+1)
      · exact ⟨k,hk,by omega,e⟩
      · have := grow (k+1)
        exact ⟨k+1,by omega,by omega,by omega⟩
  refine ⟨a*b^T,?_⟩
  intro x hx
  obtain ⟨k,hk,lo,hi⟩ := bracket (3^J*x) (Nat.le_trans hx
    (Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide))))
  apply h k hk x lo
  have top := Nat.mul_le_mul_right (b^k) wide
  rw [Nat.pow_succ,show a*(b^k*b) = b*a*b^k by ac_rfl] at hi
  omega

/-- For any base b greater than one which is not a power of three,
the normalized limit positions of an infinite transported set contain
an open interval. Equivalently, nowhere density forces finiteness. -/
theorem finite_of_nd (climb : Climb P U) (hb : 1 < b)
    (free : ¬ ∃ k : Nat, b = 3^k) (nd : ND b P) :
    ∃ N, ∀ x, N ≤ x → ¬ P x := by
  obtain ⟨a,c,ha,ac,g⟩ := stable_of_nd climb hb nd
  obtain ⟨x,y,pos,hx,hy,xy,near⟩ := close hb free a ha
  have fits := Nat.le_trans (Nat.le_of_lt near) (Nat.mul_le_mul_right x ac)
  obtain ⟨k,_,big,_⟩ := Long.PhaseScale.overtakes pos xy
  let n := (k+1)*b
  have enough : b*x^n ≤ y^n := by
    unfold n
    rw [Nat.pow_mul x,Nat.pow_mul y]
    exact Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_pow_self (n := b) (by decide : 1 < 2))))
      (by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left big b)
  have gap := g.chain hx hy xy fits n 1 ⟨0,0,rfl⟩
  rw [Nat.mul_one,Nat.mul_one] at gap
  apply gap.tail hb (Nat.mul_pos ha (Nat.pow_pos pos))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_of_lt ac) enough

theorem not_nd_of_climb (climb : Climb P U) (inf : ∀ N, ∃ x, N ≤ x ∧ P x)
    (hb : 1 < b) (free : ¬ ∃ k : Nat, b = 3^k) : ¬ ND b P := by
  intro nd
  obtain ⟨N,no⟩ := finite_of_nd climb hb free nd
  obtain ⟨x,hx,hit⟩ := inf N
  exact no x hx hit

/-- In a fixed positive interval each smaller interval meets marked
points at arbitrarily late base-b scales. -/
def Interior (b : Nat) (P : Nat → Prop) : Prop :=
  ∃ l h : Nat, 0 < l ∧ l < h ∧ ∀ r x y : Nat,
    l*b^r < x → x < y → y < h*b^r →
      ∀ N, ∃ k, N ≤ k ∧ ∃ m, x*b^k ≤ m ∧ m ≤ y*b^k ∧ P m

theorem interior_iff : Interior b P ↔ ¬ ND b P := by
  constructor
  · rintro ⟨a,c,ha,ac,hit⟩ nd
    obtain ⟨r,l,h,hl,lh,hr,N,miss⟩ := nd a c ha ac
    obtain ⟨k,hk,m,hm,hm',p⟩ := hit r l h hl lh hr N
    exact miss k hk m hm hm' p
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro a c ha ac
    apply Classical.byContradiction
    intro full
    apply no
    refine ⟨a,c,ha,ac,?_⟩
    intro r l t hl lt ht N
    apply Classical.byContradiction
    intro miss
    apply full
    refine ⟨r,l,t,hl,lt,ht,N,?_⟩
    exact fun k hk m lo hi p => miss ⟨k,hk,m,lo,hi,p⟩

/-- A gap for finitely many dilations at grouped depths rules out
marks at the intermediate depths as well. -/
theorem ND.of_power (nd : ND (b^d) P) (hb : 1 < b) (hd : 0 < d) : ND b P := by
  have high : 1 < b^d := Nat.pow_lt_pow_right hb hd
  intro l h hl lh
  obtain ⟨r,x,y,hx,xy,hy,N,g⟩ := nd.expanded high (b^d) l h hl lh
  refine ⟨d*r,x,y,by rwa [Nat.pow_mul],xy,by rwa [Nat.pow_mul],N*d,?_⟩
  intro k hk m lo hi hm
  let i := d-k%d
  have le : i ≤ d := Nat.sub_le _ _
  have eq : i+k = d*(k/d+1) := by
    have := Nat.mod_lt k hd
    have := Nat.mod_add_div k d
    unfold i
    rw [Nat.mul_succ]
    omega
  have align (z : Nat) : b^i*(z*b^k) = z*(b^d)^(k/d+1) := by
    rw [Nat.mul_left_comm,← Nat.pow_add,eq,Nat.pow_mul]
  have ge := (Nat.le_div_iff_mul_le hd).mpr hk
  apply g (k/d+1) (by omega) (b^i*m) _ _
    ⟨b^i,m,Nat.pow_pos (by omega),Nat.pow_le_pow_right (by omega) le,hm,rfl⟩
  · rw [← align]
    exact Nat.mul_le_mul_left _ lo
  · rw [← align]
    exact Nat.mul_le_mul_left _ hi

/-- Passing to a power of the base preserves interior of the set
of normalized limit positions. -/
theorem Interior.power (full : Interior b P) (hb : 1 < b) (hd : 0 < d) :
    Interior (b^d) P :=
  interior_iff.mpr fun nd => interior_iff.mp full (nd.of_power hb hd)

/-- Send a marked point x to d*x. Two adjacent integer coordinates
strictly inside the resulting interval are enough to pull back a gap. -/
theorem Interior.dilate (full : Interior b P) (hb : 1 < b) (hd : 0 < d)
    (map : ∀ x, P x → Q (d*x)) : Interior b Q := by
  apply interior_iff.mpr
  intro nd
  apply interior_iff.mp full
  intro a c ha ac
  obtain ⟨r,l,h,hl,lh,hh,N,g⟩ := nd (d*a) (d*c) (Nat.mul_pos hd ha)
    (Nat.mul_lt_mul_of_pos_left ac hd)
  let s := 2*d+2
  let x := l*b^s/d+1
  have lo : l*b^s < d*x := by
    have := Nat.div_add_mod (l*b^s) d
    have := Nat.mod_lt (l*b^s) hd
    unfold x
    rw [Nat.mul_succ]
    omega
  have hi : d*(x+1) < h*b^s := by
    have e := Nat.mul_le_mul_right (b^s) lh
    rw [Nat.succ_mul] at e
    have := Nat.lt_pow_self (n := s) hb
    have := Nat.div_add_mod (l*b^s) d
    unfold x
    rw [Nat.mul_succ,Nat.mul_succ]
    omega
  refine ⟨r+s,x,x+1,?_,by omega,?_,N,?_⟩
  · apply (Nat.mul_lt_mul_left hd).mp
    rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by omega))) lo
  · apply (Nat.mul_lt_mul_left hd).mp
    rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_trans hi (Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by omega)))
  · intro k hk m ml mh hit
    apply g (s+k) (by omega) (d*m) _ _ (map m hit)
    · rw [Nat.pow_add,← Nat.mul_assoc]
      have step := Nat.mul_le_mul_left d ml
      rw [← Nat.mul_assoc] at step
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt lo)) step
    · rw [Nat.pow_add,← Nat.mul_assoc]
      have step := Nat.mul_le_mul_left d mh
      rw [← Nat.mul_assoc] at step
      exact Nat.le_trans step (Nat.mul_le_mul_right _ (Nat.le_of_lt hi))

end IMark.GrowthScale
