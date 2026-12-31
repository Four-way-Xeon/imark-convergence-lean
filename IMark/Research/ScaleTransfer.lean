import IMark.Research.GrowthScale

/-!
# Fractional coordinates, bounded errors and missing digits

All limit-set statements use integer cells after multiplication by a
power of the base. A visit can be moved a bounded distance or sent by
one of finitely many positive rational dilations. A second result
distinguishes the points that cannot be inherited from a parent cell.
-/

namespace IMark.GrowthScale

variable {P Q : Nat → Prop} {b d D E N : Nat}

/-- A map may choose a different point and a different positive
integer multiplier for every visit. A finite initial segment of P
does not need to satisfy the mapping condition. -/
theorem Interior.near (full : Interior b P) (hb : 1 < b)
    (map : ∀ x, N ≤ x → P x → ∃ d y, 0 < d ∧ d ≤ D ∧ Q y ∧
      x ≤ d*y+E ∧ d*y ≤ x+E) : Interior b Q := by
  obtain ⟨a,c,ha,hc,hit⟩ := full
  apply interior_iff.mpr
  intro nd
  obtain ⟨r,l,h,hl,lh,hh,M,gap⟩ := nd.expanded hb D a c ha hc
  have pad : l*b+2 < h*b ∨ l*b+2 = h*b := by
    have := Nat.mul_le_mul_right b lh
    rw [Nat.succ_mul] at this
    omega
  have outer : h*b < c*b^(r+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hh (by omega)
  have inner : a*b^(r+1) < l*b := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hl (by omega)
  -- One extra digit might leave no margin in base two. Two digits
  -- always leave room for the strict inner interval.
  have wide : l*b*b+3 ≤ h*b*b := by
    have := Nat.mul_le_mul_right b (by omega : l*b+2 ≤ h*b)
    rw [Nat.add_mul] at this
    omega
  have low : a*b^(r+2) < l*b*b+1 := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    have := Nat.mul_lt_mul_of_pos_right inner (show 0 < b by omega)
    omega
  have high : l*b*b+2 < c*b^(r+2) := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    have := Nat.mul_lt_mul_of_pos_right outer (show 0 < b by omega)
    omega
  obtain ⟨k,hk,x,lo,hi,px⟩ := hit (r+2) _ _ low (by omega : l*b*b+1 < l*b*b+2)
    high (N+M+E)
  have big : k < b^k := Nat.lt_pow_self hb
  rw [Nat.add_mul,Nat.one_mul] at lo
  rw [Nat.add_mul] at hi
  obtain ⟨d,y,hd,hD,qy,left,right⟩ := map x (by omega) px
  apply gap (2+k) (by omega) (d*y) _ _ ⟨d,y,hd,hD,qy,rfl⟩
  · rw [Nat.pow_add,Nat.pow_two,← Nat.mul_assoc,← Nat.mul_assoc]
    omega
  · rw [Nat.pow_add,Nat.pow_two,← Nat.mul_assoc,← Nat.mul_assoc]
    have w := Nat.mul_le_mul_right (b^k) wide
    rw [Nat.add_mul] at w
    omega

private theorem common (D : Nat) : ∃ L, 0 < L ∧ ∀ i, 0 < i → i ≤ D → i ∣ L := by
  induction D with
  | zero => exact ⟨1,by decide,fun _ _ _ => by omega⟩
  | succ D ih =>
    obtain ⟨L,hL,h⟩ := ih
    refine ⟨(D+1)*L,Nat.mul_pos (Nat.succ_pos _) hL,?_⟩
    intro i hi hi'
    by_cases eq : i = D+1
    · rw [eq]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (h i hi (by omega)) (Nat.dvd_mul_left _ _)

/-- The denominators may vary too. Clear them by a common multiple. -/
theorem Interior.rational (full : Interior b P) (hb : 1 < b)
    (map : ∀ x, N ≤ x → P x → ∃ s d y, 0 < s ∧ s ≤ D ∧ 0 < d ∧ d ≤ D ∧ Q y ∧
      s*x ≤ d*y+E ∧ d*y ≤ s*x+E) : Interior b Q := by
  obtain ⟨L,hL,div⟩ := common D
  let R := fun x => ∃ y, P y ∧ x = L*y
  have dense : Interior b R := full.dilate hb hL (fun x hx => ⟨x,hx,rfl⟩)
  apply dense.near (N := L*N) (D := L*D) (E := L*E) hb
  rintro _ hn ⟨x,px,rfl⟩
  obtain ⟨s,d,y,hs,sd,hd,hD,qy,lo,hi⟩ := map x (Nat.le_of_mul_le_mul_left hn hL) px
  obtain ⟨t,ht⟩ := div s hs sd
  have pos : 0 < t := by
    by_cases h : t = 0
    · rw [h,Nat.mul_zero] at ht;omega
    omega
  have le : t ≤ L := by rw [ht]; exact Nat.le_mul_of_pos_left _ hs
  have lt := Nat.mul_le_mul_left t lo
  have rt := Nat.mul_le_mul_left t hi
  have eq : t*(s*x) = L*x := by rw [← Nat.mul_assoc,Nat.mul_comm t s,← ht]
  rw [Nat.mul_add,eq,← Nat.mul_assoc] at lt rt
  have := Nat.mul_le_mul_right E le
  exact ⟨t*d,y,Nat.mul_pos pos hd,Nat.mul_le_mul le hD,qy,by omega,by omega⟩

/-- The points for which inheritance by the right endpoint fails.
A multiple of b is always a stopping point if it belongs to P. -/
def Stop (b : Nat) (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ¬ (n%b ≠ 0 ∧ P ((n+(b-1))/b))

private theorem stop_in_cell {j k n : Nat} (hb : 1 < b) (hj : 0 < j)
    (hd : j%b = 0) (lo : (j-1)*b^k < n) (hi : n ≤ j*b^k) (pn : P n) :
    ∃ h m, h ≤ k ∧ (j-1)*b^h < m ∧ m ≤ j*b^h ∧ Stop b P m := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at lo hi
    have eq : n = j := by omega
    subst n
    exact ⟨0,j,by decide,by simp;omega,by simp,pn,fun t => t.1 hd⟩
  | succ k ih =>
    by_cases h : n%b ≠ 0 ∧ P ((n+(b-1))/b)
    · rw [Nat.pow_succ,← Nat.mul_assoc] at lo hi
      have l : (j-1)*b^k < (n+(b-1))/b := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
        rw [Nat.succ_mul]
        omega
      have r : (n+(b-1))/b ≤ j*b^k := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
        rw [Nat.succ_mul]
        omega
      obtain ⟨t,m,tle,out⟩ := ih l r h.2
      exact ⟨t,m,by omega,out⟩
    exact ⟨k+1,n,Nat.le_refl _,lo,hi,pn,h⟩

/-- A normalized interval [a,c] all of whose open subintervals
are visited at arbitrarily large powers of b. -/
def Visits (b : Nat) (P : Nat → Prop) (a c : Nat) : Prop :=
  ∀ r x y : Nat, a*b^r < x → x < y → y < c*b^r →
    ∀ N, ∃ k, N ≤ k ∧ ∃ m, x*b^k ≤ m ∧ m ≤ y*b^k ∧ P m

/-- Every such interval survives restriction to the stopping points.
A cell ending at a multiple of b prevents indefinite inheritance. -/
theorem Visits.stop {a c : Nat} (hit : Visits b P a c) (hb : 1 < b) :
    Visits b (Stop b P) a c := by
  intro r l h hl lh hh M
  apply Classical.byContradiction
  intro absent
  have gap (k : Nat) (hk : M ≤ k) (n : Nat) (lo : l*b^k ≤ n) (hi : n ≤ h*b^k)
      (s : Stop b P n) : False := absent ⟨k,hk,n,lo,hi,s⟩
  let j := (l*b^M+1)*b
  have jp : 0 < j := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have jd : j%b = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
  have bl : l*b^(M+1) ≤ j-1 := by
    unfold j
    rw [Nat.succ_mul,Nat.pow_succ,← Nat.mul_assoc]
    omega
  have bh : j ≤ h*b^(M+1) := by
    have z := Nat.mul_lt_mul_of_pos_right lh (Nat.pow_pos (n := M) (by omega : 0 < b))
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right b z
  have a₀ : a*b^(r+(M+1)) < j-1 := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos (by omega))) bl
  have c₀ : j < c*b^(r+(M+1)) := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt bh (Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (by omega)))
  let z := (j-1)*b
  have small : a*b^(r+(M+1)+1) < z+1 := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt a₀))
  have right : z+2 ≤ j*b := by
    have e : z+b = j*b := by
      unfold z
      rw [← Nat.succ_mul, show (j-1).succ = j by omega]
    omega
  have large : z+2 < c*b^(r+(M+1)+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt right (Nat.mul_lt_mul_of_pos_right c₀ (by omega))
  obtain ⟨k,_,n,lo,hi,pn⟩ := hit _ _ _ small (show z+1 < z+2 by omega) large 0
  have low : (j-1)*b^(k+1) < n := by
    rw [Nat.pow_succ,Nat.mul_comm (b^k),← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self z)
      (Nat.pow_pos (by omega))) lo
  have high : n ≤ j*b^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (b^k),← Nat.mul_assoc]
    exact Nat.le_trans hi (Nat.mul_le_mul_right _ right)
  obtain ⟨t,m,_,ml,mh,ms⟩ := stop_in_cell hb jp jd low high pn
  apply gap (M+1+t) (by omega) m _ _ ms
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ bl) (Nat.le_of_lt ml)
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans mh (Nat.mul_le_mul_right _ bh)

theorem Interior.stop (full : Interior b P) (hb : 1 < b) :
    Interior b (Stop b P) := by
  obtain ⟨a,c,ha,hc,hit⟩ := full
  exact ⟨a,c,ha,hc,Visits.stop (a := a) (c := c) hit hb⟩

/-- A finite cover of a set with interior has a member with interior.
No effectiveness or regularity of the cover is needed. -/
theorem Interior.piece (full : Interior b P) (hb : 1 < b) (F : Nat → Nat → Prop)
    (cover : ∀ n, P n → ∃ i, i < D ∧ F i n) : ∃ i, i < D ∧ Interior b (F i) := by
  apply Classical.byContradiction
  intro bad
  have step (i : Nat) (hi : i ≤ D) : ND b (fun n => ∃ j, j < i ∧ F j n) := by
    induction i with
    | zero =>
      intro a c ha hc
      have wide := Nat.mul_le_mul_right (b^3) hc
      have big : 3 < b^3 := Nat.lt_pow_self hb
      rw [Nat.succ_mul] at wide
      refine ⟨3,a*b^3+1,a*b^3+2,by omega,by omega,by omega,0,?_⟩
      rintro _ _ _ _ _ ⟨j,hj,_⟩
      omega
    | succ i ih =>
      have last : ND b (F i) :=
        Classical.byContradiction fun h => bad ⟨i,hi,interior_iff.mpr h⟩
      intro a c ha hc
      obtain ⟨r,l,t,ll,lt,tt,M,f⟩ := ih (by omega) a c ha hc
      obtain ⟨s,x,y,lx,xy,yt,N,g⟩ := last l t (by omega) lt
      refine ⟨r+s,x,y,?_,xy,?_,M+N,?_⟩
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ll (Nat.pow_pos (by omega))) lx
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.lt_trans yt (Nat.mul_lt_mul_of_pos_right tt (Nat.pow_pos (by omega)))
      rintro k hk n lo hi ⟨j,hj,z⟩
      by_cases e : j = i
      · subst j;exact g k (by omega) n lo hi z
      apply f (s+k) (by omega) n _ _ ⟨j,by omega,z⟩
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt lx)) lo
      · rw [Nat.pow_add,← Nat.mul_assoc]
        exact Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.le_of_lt yt))
  obtain ⟨a,c,ha,hc,f⟩ := full
  obtain ⟨r,l,h,hl,lh,hh,N,g⟩ := step D (Nat.le_refl _) a c ha hc
  obtain ⟨k,hk,m,ml,mh,pm⟩ := f r l h hl lh hh N
  exact g k hk m ml mh (cover m pm)

end IMark.GrowthScale
