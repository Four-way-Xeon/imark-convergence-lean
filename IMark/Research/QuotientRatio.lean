import IMark.Research.QuotientFrontier

/-!
# A linear or at least quadratic count of exact-depth divisor products

For finite positive divisor lists, a linear-size cover exists exactly
when one common positive power puts the divisors on a finite geometric
progression with rational ratio. Without such a progression every list
covering the products at depth k has at least (k+1)(k+2)/2 entries.
Three divisors already witness this obstruction, and the lower bound
is sharp at every k for the list [2,3,4].

This is the elementary small-dimension case of growth of iterated sumsets,
in multiplicative notation. See A. G. Khovanskii, *Sums of finite sets,
orbits of commutative semigroups, and Hilbert functions* (1995), and
M. J. Curran and L. Goldmakher, arXiv:2009.02140. The proofs here use
only products, powers and counting, with no asymptotic threshold.

The linear case gives polynomial joint factor complexity for i-Mark
assuming a uniform bound. The lower bound is on denominator products
alone. Different products need not produce different game factors.
-/

namespace IMark.Driven.Rules.QuotientFrontier

open QuotientCode (factorCount)

variable {R : Rules} {D : List Nat} {x y a b m t E i j k p s c L : Nat}

/-- After one common positive power, every divisor lies on the same
finite geometric progression with rational ratio b/m. -/
def PowerRatio (R : Rules) (t a b m E : Nat) : Prop :=
  0 < t ∧ 0 < m ∧ ∀ x ∈ R.D, ∃ j ≤ E, x^t*m^j = a*b^j

/-- There is at most one natural t-th root. The chosen value on
non-powers is immaterial to the cardinality bound. -/
private theorem invert (ht : 0 < t) (z : Nat) :
    ∃ n, ∀ x : Nat, x^t = z → x = n := by
  by_cases h : ∃ x : Nat, x^t = z
  · obtain ⟨n,rfl⟩ := h
    exact ⟨n,fun _ eq => (Nat.pow_left_inj (by omega)).mp eq⟩
  exact ⟨0,fun x hx => False.elim (h ⟨x,hx⟩)⟩

theorem PowerRatio.cover (h : PowerRatio R t a b m E) (k : Nat) :
    ∃ ds : List Nat, ds.length = E*k+1 ∧ ∀ d, Reach R.D k d → d ∈ ds := by
  have product (k d) (hd : Reach R.D k d) :
      ∃ j ≤ E*k, d^t*m^j = a^k*b^j := by
    induction k generalizing d with
    | zero =>
      rw [Reach] at hd
      exact ⟨0,by omega,by simp [hd]⟩
    | succ k ih =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hd
      obtain ⟨i,hi,xx⟩ := h.2.2 _ hx
      obtain ⟨j,hj,yy⟩ := ih y hy
      refine ⟨i+j,by rw [Nat.mul_succ]; omega,?_⟩
      rw [Nat.mul_pow,Nat.pow_add m,Nat.pow_add b,Nat.pow_succ a]
      calc
        _ = x^t*m^i*(y^t*m^j) := by ac_rfl
        _ = _ := by rw [xx,yy]; ac_rfl
  let root := fun z => Classical.choose (invert h.1 z)
  refine ⟨(List.range (E*k+1)).map (fun j => root ((a^k*b^j)/m^j)),by simp,?_⟩
  intro d hd
  obtain ⟨j,hj,eq⟩ := product k d hd
  refine List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  exact (Classical.choose_spec (invert h.1 _) d
    (by rw [← eq,Nat.mul_div_cancel _ (Nat.pow_pos h.2.1)])).symm

theorem PowerRatio.linear (h : PowerRatio R t a b m E) : LinearCover R (E+1) := by
  intro k
  obtain ⟨ds,len,cover⟩ := h.cover k
  exact ⟨ds,by rw [len,Nat.mul_succ,Nat.succ_mul]; omega,cover⟩

theorem PowerRatio.polynomial (h : PowerRatio R t a b m E) (hc : R.PaperBound c)
    (hL : 0 < L) :
    factorCount R L ≤ linearBase R c (E+1) ^ 2 * L ^ ((linearBase R c (E+1)).log2+1) :=
  polynomial_of_linear hc h.linear hL

theorem rational_ratio (hm : 0 < m) (h : ∀ x ∈ R.D, ∃ j ≤ E, x*m^j = a*b^j) :
    PowerRatio R 1 a b m E := by
  exact ⟨by decide,hm,by simpa using h⟩

namespace Ratio

/-- The ratios x/a and b/a have equal powers, allowing x = a. -/
def Related (a b x : Nat) := ∃ t, 0 < t ∧ ∃ i, x^t*a^i = a^t*b^i

private theorem amplify {r : Nat} (h : x^t*a^i = a^t*b^i) :
    x^(t*r)*a^(i*r) = a^(t*r)*b^(i*r) := by
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow,h]

private theorem common (h : ∀ x ∈ D, Related a b x) :
    ∃ t, 0 < t ∧ ∃ E, ∀ x ∈ D, ∃ j ≤ E, x^t*a^j = a^t*b^j := by
  induction D with
  | nil => exact ⟨1,by decide,0,by simp⟩
  | cons x D ih =>
    obtain ⟨t,ht,i,eq⟩ := h x (by simp)
    obtain ⟨r,hr,E,rest⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨t*r,Nat.mul_pos ht hr,i*r+E*t,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hd
    · exact ⟨i*r,by omega,amplify eq⟩
    obtain ⟨j,hj,e⟩ := rest y hd
    rw [Nat.mul_comm t r]
    exact ⟨j*t,Nat.le_trans (Nat.mul_le_mul_right _ hj) (Nat.le_add_left _ _),amplify e⟩

private def row (a x k i : Nat) := x^i*a^(k-i)

private theorem pos (ha : 0 < a) (hx : a < x) : 0 < row a x k i :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos ha)

private theorem advance (lo : i ≤ p) (hi : p ≤ k) :
    row a x k p * a^(p-i) = row a x k i * x^(p-i) := by
  rw [row,row,Nat.mul_assoc,← Nat.pow_add,show k-p+(p-i) = k-i by omega]
  conv => rhs; rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le lo]

private theorem increasing (ha : 0 < a) (hx : a < x) (lo : i < p) (hi : p ≤ k) :
    row a x k i < row a x k p := by
  apply Nat.lt_of_mul_lt_mul_right (a := a^(p-i))
  rw [advance (by omega) hi]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hx (by omega)) (pos ha hx)

/-- If two cells collide and the first exponent increases, the second
must decrease. Cancellation supplies a nontrivial relation. -/
private theorem collision (ha : 0 < a) (hx : a < x) (hb : a < b)
    (ip : i < p) (pk : p ≤ k) (jk : j ≤ k) (sk : s ≤ k)
    (eq : row a x k i * row a b k j = row a x k p * row a b k s) :
    Related a b x := by
  have sj : s < j := by
    apply Nat.lt_of_not_ge
    intro js
    have le : row a b k j ≤ row a b k s := by
      by_cases same : j = s
      · rw [same]; exact Nat.le_refl _
      exact Nat.le_of_lt (increasing ha hb (by omega) sk)
    have lt := Nat.mul_lt_mul_of_pos_right (increasing ha hx ip pk) (pos ha hb (k := k) (i := j))
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left _ le))) eq
  refine ⟨p-i,by omega,j-s,?_⟩
  apply Nat.mul_left_cancel (Nat.mul_pos (pos ha hx (k := k) (i := i)) (pos ha hb (k := k) (i := s)))
  calc
    _ = (row a x k i*x^(p-i))*row a b k s*a^(j-s) := by ac_rfl
    _ = row a x k p*row a b k s*a^(p-i)*a^(j-s) := by
      rw [← advance (by omega) pk]; ac_rfl
    _ = row a x k i*(row a b k j*a^(j-s))*a^(p-i) := by rw [← eq]; ac_rfl
    _ = _ := by rw [advance (by omega) jk]; ac_rfl

private theorem unique (ha : 0 < a) (hx : a < x) (hb : a < b)
    (no : ¬ Related a b x) (ik : i ≤ k) (jk : j ≤ k) (pk : p ≤ k) (sk : s ≤ k)
    (eq : row a x k i * row a b k j = row a x k p * row a b k s) : i = p ∧ j = s := by
  have first : i = p := by
    have l : ¬ i < p := fun lt => no (collision ha hx hb lt pk jk sk eq)
    have r : ¬ p < i := fun lt => no (collision ha hx hb lt ik sk jk eq.symm)
    omega
  subst p
  have last := Nat.mul_left_cancel (pos ha hx) eq
  have l : ¬ j < s := fun lt => Nat.ne_of_lt (increasing ha hb lt sk) last
  have r : ¬ s < j := fun lt => Nat.ne_of_lt (increasing ha hb lt jk) last.symm
  exact ⟨rfl,by omega⟩

private theorem join (hx : Reach D i x) (hy : Reach D j y) : Reach D (i+j) (x*y) := by
  induction i generalizing x with
  | zero =>
    rw [Reach] at hx
    simpa [hx] using hy
  | succ i ih =>
    obtain ⟨d,hd,z,hz,rfl⟩ := hx
    rw [Nat.succ_add,Reach]
    exact ⟨d,hd,z*y,ih hz,Nat.mul_assoc _ _ _⟩

private theorem repeated (hx : x ∈ D) (k : Nat) : Reach D k (x^k) := by
  induction k with
  | zero => simp [Reach]
  | succ k ih => exact ⟨x,hx,_,ih,Nat.pow_succ'⟩

/-- One pair of exponents per product x^i b^j a^(k-i-j). -/
private def triangle : Nat → List (Nat × Nat)
  | 0 => [(0,0)]
  | k+1 => (List.range (k+2)).map (fun i => (i,0)) ++
      (triangle k).map (fun u => (u.1,u.2+1))

private theorem area (k : Nat) : 2*(triangle k).length = (k+1)*(k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [triangle,List.length_append,List.length_map,List.length_map,List.length_range,
      Nat.mul_add,ih,Nat.succ_mul (k+1),Nat.mul_succ (k+1) (k+2)]
    omega

private theorem bounds (u : Nat × Nat) (h : u ∈ triangle k) : u.1+u.2 ≤ k := by
  induction k generalizing u with
  | zero => simp [triangle] at h; simp [h]
  | succ k ih =>
    rw [triangle] at h
    rcases List.mem_append.mp h with l | r
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp l
      exact Nat.le_of_lt_succ (List.mem_range.mp hi)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp r
    exact Nat.succ_le_succ (ih _ hp)

private theorem distinct (k : Nat) : (triangle k).Nodup := by
  induction k with
  | zero => simp [triangle]
  | succ k ih =>
    rw [triangle,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp (fun h e => h (congrArg Prod.fst e)) List.nodup_range
    · apply List.Pairwise.imp _ ih
      intro u v ne eq
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      exact ne (Prod.ext fst (Nat.succ.inj snd))
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

private def cell (a b x k : Nat) (u : Nat × Nat) :=
  x^u.1*b^u.2*a^(k-(u.1+u.2))

private theorem expand (u : Nat × Nat) (h : u.1+u.2 ≤ k) :
    cell a b x k u * a^k = row a x k u.1 * row a b k u.2 := by
  rw [cell,row,row,Nat.mul_assoc (x^u.1*b^u.2),← Nat.pow_add,
    show k-(u.1+u.2)+k = k-u.1+(k-u.2) by omega,Nat.pow_add]
  ac_rfl

/-- Three divisors with independent ratios give all the compositions
of k into three nonnegative exponents as distinct products. -/
theorem triangle_lower (ma : a ∈ R.D) (mb : b ∈ R.D) (mx : x ∈ R.D)
    (hb : a < b) (hx : a < x) (no : ¬ Related a b x)
    (cover : ∀ d, Reach R.D k d → d ∈ D) : (k+1)*(k+2) ≤ 2*D.length := by
  have ha : 0 < a := Nat.lt_trans (by decide) (R.divs _ ma)
  have nodup : ((triangle k).map (cell a b x k)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (distinct k)
    intro u v hu hv ne eq
    have low := bounds u hu
    have high := bounds v hv
    have pair := congrArg (· * a^k) eq
    rw [expand u low,expand v high] at pair
    obtain ⟨i,j⟩ := unique ha hx hb no (by omega) (by omega) (by omega) (by omega) pair
    exact ne (Prod.ext i j)
  have subset : (triangle k).map (cell a b x k) ⊆ D := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    apply cover
    have h := join (join (repeated mx u.1) (repeated mb u.2)) (repeated ma (k-(u.1+u.2)))
    rwa [Nat.add_sub_of_le (bounds u hu)] at h
  have len := nodup.length_le_of_subset subset
  rw [List.length_map] at len
  rw [← area]
  exact Nat.mul_le_mul_left 2 len

private theorem index_mem (h : i+j ≤ k) : (i,j) ∈ triangle k := by
  induction k generalizing i j with
  | zero => simp [triangle,show i=0 by omega,show j=0 by omega]
  | succ k ih =>
    rw [triangle]
    cases j with
    | zero =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    | succ j =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),ih (by omega),rfl⟩)

/-- A matching upper bound when only these three divisors occur. -/
theorem triangle_upper (only : ∀ d ∈ R.D, d = a ∨ d = b ∨ d = x) (k : Nat) :
    ∃ ds : List Nat, 2*ds.length = (k+1)*(k+2) ∧ ∀ d, Reach R.D k d → d ∈ ds := by
  have represent (n d : Nat) (hd : Reach R.D n d) :
      ∃ i j, i+j ≤ n ∧ d = x^i*b^j*a^(n-(i+j)) := by
    induction n generalizing d with
    | zero => exact ⟨0,0,Nat.le_refl _,by simpa [Reach] using hd⟩
    | succ n ih =>
      obtain ⟨r,hr,y,hy,rfl⟩ := hd
      obtain ⟨i,j,hij,rfl⟩ := ih _ hy
      rcases only _ hr with rfl|rfl|rfl
      · exact ⟨i,j,by omega,by rw [show n+1-(i+j) = n-(i+j)+1 by omega,Nat.pow_succ]; ac_rfl⟩
      · exact ⟨i,j+1,by omega,by rw [show n+1-(i+(j+1)) = n-(i+j) by omega,Nat.pow_succ]; ac_rfl⟩
      · exact ⟨i+1,j,by omega,by rw [show n+1-(i+1+j) = n-(i+j) by omega,Nat.pow_succ]; ac_rfl⟩
  refine ⟨(triangle k).map (cell a b x k),by rw [List.length_map,area],?_⟩
  intro d hd
  obtain ⟨i,j,le,eq⟩ := represent _ _ hd
  exact List.mem_map.mpr ⟨(i,j),index_mem le,eq.symm⟩

/-- A finite divisor list either lies on a progression after taking
one common power, or already has three divisors with independent ratios. -/
theorem alternatives (R : Rules) :
    (∃ t a b m E, PowerRatio R t a b m E) ∨
    ∃ a ∈ R.D, ∃ b ∈ R.D, ∃ x ∈ R.D, a < b ∧ a < x ∧ ¬ Related a b x := by
  by_cases empty : R.D = []
  · exact Or.inl ⟨1,1,1,1,0,by decide,by decide,by simp [empty]⟩
  let a := R.D.min empty
  have ma : a ∈ R.D := List.min_mem empty
  have lo (x) (hx : x ∈ R.D) : a ≤ x := List.min_le_of_mem hx
  have ha : 0 < a := Nat.lt_trans (by decide) (R.divs _ ma)
  by_cases single : ∀ x ∈ R.D, x = a
  · refine Or.inl ⟨1,a,1,1,0,by decide,by decide,?_⟩
    intro x hx
    exact ⟨0,Nat.le_refl _,by simp [single x hx]⟩
  obtain ⟨b,bad⟩ := Classical.not_forall.mp single
  obtain ⟨mb,ne⟩ := Classical.not_imp.mp bad
  have hb := Nat.lt_of_le_of_ne (lo _ mb) (Ne.symm ne)
  by_cases all : ∀ x ∈ R.D, Related a b x
  · obtain ⟨t,ht,E,points⟩ := common all
    exact Or.inl ⟨t,a^t,b,a,E,ht,ha,points⟩
  obtain ⟨x,bad⟩ := Classical.not_forall.mp all
  obtain ⟨mx,no⟩ := Classical.not_imp.mp bad
  have xa : a ≠ x := by
    rintro rfl
    exact no ⟨1,by decide,0,by simp⟩
  exact Or.inr ⟨a,ma,b,mb,x,mx,hb,Nat.lt_of_le_of_ne (lo _ mx) xa,no⟩

end Ratio

/-- Every covering list at every depth must meet this lower bound. -/
def QuadraticFrontier (R : Rules) : Prop :=
  ∀ (k : Nat) (ds : List Nat), (∀ d, Reach R.D k d → d ∈ ds) → (k+1)*(k+2) ≤ 2*ds.length

theorem quadratic_of_no_ratio (h : ¬ ∃ t a b m E, PowerRatio R t a b m E) :
    QuadraticFrontier R := by
  obtain ⟨_,ma,_,mb,_,mx,hb,hx,no⟩ := (Ratio.alternatives R).resolve_left h
  exact fun _ _ cover => Ratio.triangle_lower ma mb mx hb hx no cover

theorem QuadraticFrontier.not_linear (h : QuadraticFrontier R) (small : LinearCover R E) :
    False := by
  let k := 2*E
  obtain ⟨ds,short,cover⟩ := small k
  have len := Nat.le_trans (h _ _ cover) (Nat.mul_le_mul_left 2 short)
  rw [← Nat.mul_assoc,Nat.mul_comm (2*E)] at len
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left
    (show 2*E < k+2 by unfold k; omega) (Nat.succ_pos _)) len

theorem linear_iff_ratio (R : Rules) :
    (∃ E, LinearCover R E) ↔ ∃ t a b m E, PowerRatio R t a b m E := by
  constructor
  · rintro ⟨E,small⟩
    exact Classical.byContradiction fun no => (quadratic_of_no_ratio no).not_linear small
  rintro ⟨_,_,_,_,_,h⟩
  exact ⟨_,h.linear⟩

theorem quadratic_iff_not_linear (R : Rules) :
    QuadraticFrontier R ↔ ¬ ∃ E, LinearCover R E :=
  ⟨fun h ⟨_,small⟩ => h.not_linear small,
    fun no => quadratic_of_no_ratio fun h => no ((linear_iff_ratio R).mpr h)⟩

/-- A nonintegral ratio 3/2. These divisors need at most 2k+1 entries. -/
theorem ratio_example (h : R.D = [4,6,9]) : PowerRatio R 1 4 3 2 2 := by
  apply rational_ratio (by decide)
  intro x member
  rw [h] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact ⟨0,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨2,by decide,by decide⟩

private theorem independent : ¬ Ratio.Related 2 4 3 := by
  have nonzero (n : Nat) : 2^n%3 ≠ 0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have := Nat.mod_lt (2^n) (by decide : 0 < 3)
      rw [Nat.pow_succ,Nat.mul_mod]
      omega
  rintro ⟨t,ht,i,e⟩
  have divides : 3 ∣ 3^t := by simpa using Nat.pow_dvd_pow 3 ht
  have h := Nat.dvd_mul_right_of_dvd divides (2^i)
  rw [e,show 4 = 2^2 by decide,← Nat.pow_mul,← Nat.pow_add] at h
  exact nonzero _ (Nat.mod_eq_zero_of_dvd h)

/-- For these three divisors the triangular lower bound is exact at every depth. -/
theorem triangle_example (h : R.D = [2,3,4]) :
    QuadraticFrontier R ∧ ∀ k, ∃ ds : List Nat, 2*ds.length = (k+1)*(k+2) ∧
      ∀ d, Reach R.D k d → d ∈ ds := by
  constructor
  · intro k ds cover
    exact Ratio.triangle_lower (by simp [h]) (by simp [h]) (by simp [h])
      (by decide) (by decide) independent cover
  intro k
  exact Ratio.triangle_upper (a := 2) (b := 3) (x := 4) (by simp [h]) k

end IMark.Driven.Rules.QuotientFrontier
