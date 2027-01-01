import IMark.Research.Transfer14CoprimeOrbit

/-!
# Counting hits in an orbit of residues

Within a progression, choose one subprogression of relative step six
whose indices after dividing by the common gcd are coprime to six.
Smooth rescaling is injective on these inputs. The translated alternative
is also injective, so any output can be counted at most twice.
-/

namespace IMark.Long.CoprimeSteps

open Rank (Star)

variable {u v D A a b δ r s h t n m N : Nat}

private theorem pick (co : Nat.Coprime s t) :
    ∃ r < 6, (s+t*r)%6 = 1 ∨ (s+t*r)%6 = 5 := by
  have aux : ∀ i j : Fin 6,
      ¬ (2 ∣ i.val ∧ 2 ∣ j.val) → ¬ (3 ∣ i.val ∧ 3 ∣ j.val) →
      ∃ k : Fin 6, (i.val+j.val*k.val)%6 = 1 ∨ (i.val+j.val*k.val)%6 = 5 := by
    decide +kernel
  have p (d : Nat) (e : d = 2 ∨ d = 3) : ¬ (d ∣ s%6 ∧ d ∣ t%6) := by
    rintro ⟨l,r⟩
    have z := Nat.dvd_gcd (m := s) (n := t) (k := d)
      (by rcases e with rfl|rfl <;> omega) (by rcases e with rfl|rfl <;> omega)
    rw [show s.gcd t = 1 from co] at z
    rcases e with rfl|rfl <;> omega
  obtain ⟨k,hk⟩ := aux ⟨s%6,by omega⟩ ⟨t%6,by omega⟩ (p 2 (by decide)) (p 3 (by decide))
  refine ⟨k.val,k.isLt,?_⟩
  have eq : (s+t*k.val)%6 = (s%6+t%6*k.val)%6 := by
    rw [Nat.add_mod s,Nat.mul_mod t,Nat.mod_eq_of_lt k.isLt,Nat.add_mod (s%6) (t%6*k.val)]
    simp only [Nat.mod_mod]
  rw [eq]
  exact hk

private theorem recover_unit (co : s.Coprime 6) (cp : t.Coprime 6)
    (e : 2^a*3^b*s = 2^r*3^h*t) : s = t := by
  have strip {x y i j : Nat} (c : x.Coprime 6) (d : x ∣ 2^i*3^j*y) : x ∣ y := by
    have l := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) c
    have w := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) c
    exact ((l.pow_right i).mul_right (w.pow_right j)).dvd_of_dvd_mul_left d
  exact Nat.dvd_antisymm
    (strip (i := r) (j := h) co (by rw [← e]; exact Nat.dvd_mul_left _ _))
    (strip (i := a) (j := b) cp (by rw [e]; exact Nat.dvd_mul_left _ _))

private structure Sources (D A : Nat) (f : Nat → Nat) : Prop where
  pos : ∀ i, 0 < f i
  upper : ∀ i, f i ≤ 6*D*(i+1)
  phase : ∀ i, f i%D = A%D
  cancel : ∀ i j a b r h, 2^a*3^b*f i = 2^r*3^h*f j → i = j

private theorem sources (ha : 0 < A) (lo : A ≤ D) : ∃ f, Sources D A f := by
  let g := Nat.gcd A D
  let s := A/g
  let t := D/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_left D ha
  have e : g*s = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have d : g*t = D := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have tpos : 0 < t := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at d; omega)
  obtain ⟨r,hr,unit⟩ := pick (s := s) (t := t) (Nat.coprime_div_gcd_div_gcd pg)
  let w (i : Nat) := s+t*(r+6*i)
  have cop (i : Nat) : (w i).Coprime 6 := by
    have q : w i%6 = 1 ∨ w i%6 = 5 := by
      unfold w
      rw [Nat.mul_add,show t*(6*i) = 6*(t*i) by ac_rfl]
      omega
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases q with p|p <;> rw [p] <;> decide
  have f (i : Nat) : g*w i = A+D*(r+6*i) := by
    unfold w
    rw [Nat.mul_add,e,← Nat.mul_assoc,d]
  refine ⟨fun i => g*w i,?_,?_,?_,?_⟩
  · intro i
    rw [f]
    omega
  · intro i
    rw [f,Nat.mul_add,Nat.mul_add,show D*(6*i) = 6*D*i by ac_rfl]
    have := Nat.mul_le_mul_left D (show r ≤ 5 by omega)
    omega
  · intro i
    rw [f,Nat.add_mul_mod_self_left]
  intro i j a b h l eq
  rw [Nat.mul_left_comm (2^a*3^b),Nat.mul_left_comm (2^h*3^l)] at eq
  have z := recover_unit (cop i) (cop j) (Nat.eq_of_mul_eq_mul_left pg eq)
  unfold w at z
  have := Nat.eq_of_mul_eq_mul_left tpos (Nat.add_left_cancel z)
  omega

private def Choice (a b δ n : Nat) (p : Bool × Nat) : Prop :=
  if p.1 then δ < 2^a*3^b*n ∧ p.2 = 2^a*3^b*n-δ
  else ∃ i j, p.2 = 2^i*3^j*n

private theorem Sources.unique {f : Nat → Nat} (s : Sources D A f) {i j : Nat}
    {p : Bool × Nat} (x : Choice a b δ (f i) p) (y : Choice a b δ (f j) p) : i = j := by
  unfold Choice at x y
  split at x
  · next e =>
    rw [ite_eq_left e] at y
    have z : 2^a*3^b*f i = 2^a*3^b*f j := by omega
    exact s.cancel _ _ _ _ _ _ z
  · next e =>
    rw [ite_eq_right e] at y
    obtain ⟨u,v,h⟩ := x
    obtain ⟨w,t,r⟩ := y
    exact s.cancel _ _ _ _ _ _ (h.symm.trans r)

private theorem OrbitCover.pick (h : OrbitCover u v D A a b δ)
    (p : 0 < n) (e : n%D = A%D) :
    ∃ y : Bool × Nat, Choice a b δ n y ∧ 0 < y.2 ∧ y.2 ≤ cap D*n ∧
      value u v y.2 = 0 ∧ Orbit D A y.2 := by
  rcases h.hits n p e with ⟨i,j,hi,hj,z⟩|⟨lt,z,o⟩
  · have upper := Nat.le_trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj)) h.bound
    refine ⟨(false,2^i*3^j*n),⟨i,j,rfl⟩,Nat.mul_pos
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) p,
      Nat.mul_le_mul_right _ upper,z,i,j,?_⟩
    change (2^i*3^j*n)%D = _
    rw [Nat.mul_mod,e,← Nat.mul_mod]
  exact ⟨(true,2^a*3^b*n-δ),⟨lt,rfl⟩,Nat.sub_pos_of_lt lt,
    Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ h.bound),z,o⟩

/-- Any decidable set containing a full forward orbit of a residue
prime to five receives a positive proportion of all indices. This
first version assumes the modulus is a multiple of five. -/
theorem orbit_count_five (g : Star u v) (hd : 5 ∣ D) (hD : 0 < D)
    (ha : ¬ 5 ∣ A) (le : A ≤ D) {P : Nat → Prop} [DecidablePred P]
    (incl : ∀ n, Orbit D A n → P n) (N : Nat) :
    N/(12*D*cap D) ≤ ShiftCover.count (fun n => value u v n = 0 ∧ P n) 1 N := by
  obtain ⟨a,b,δ,h⟩ := orbit_cover g hd hD ha
  obtain ⟨f,s⟩ := sources (by omega : 0 < A) le
  obtain ⟨y,hy⟩ := Classical.skolem.mp (fun i => h.pick (s.pos i) (s.phase i))
  let L := N/(6*D*cap D)
  let Z := (List.range (N+1)).filter (fun n =>
    decide (0 < n ∧ value u v (1*n) = 0 ∧ P (1*n)))
  have nd : ((List.range L).map y).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    exact Nat.ne_of_lt hij (s.unique (hy i).1 (by rw [eq]; exact (hy j).1))
  have sub : (List.range L).map y ⊆
      Z.map (fun n => (false,n)) ++ Z.map (fun n => (true,n)) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,pos,up,z,w⟩ := hy i
    have index : i+1 ≤ L := List.mem_range.mp hi
    have bound : (y i).2 ≤ N := by
      apply Nat.le_trans (Nat.le_trans up (Nat.mul_le_mul_left _ (s.upper i)))
      rw [show cap D*(6*D*(i+1)) = (i+1)*(6*D*cap D) by ac_rfl]
      exact Nat.le_trans (Nat.mul_le_mul_right _ index) (Nat.div_mul_le_self N _)
    have mem : (y i).2 ∈ Z := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (by simpa using And.intro pos (And.intro z (incl _ w)))⟩
    rw [List.mem_append]
    cases eq : (y i).1
    · exact Or.inl (List.mem_map.mpr ⟨_,mem,by rw [← eq]⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,mem,by rw [← eq]⟩)
  have cmp := nd.length_le_of_subset sub
  simp only [List.length_map,List.length_range,List.length_append] at cmp
  rw [show 12*D*cap D = 6*D*cap D*2 by rw [show 12 = 6*2 by decide]; ac_rfl,← Nat.div_div_eq_div_mul]
  change L/2 ≤ Z.length
  omega

/-- For arbitrary moduli, only the case where both A and D are
multiples of five is excluded. All hits may be required to avoid
multiples of five. -/
theorem orbit_count (g : Star u v) (hD : 0 < D) (unit : ¬ 5 ∣ A ∨ ¬ 5 ∣ D)
    {P : Nat → Prop} [DecidablePred P] (incl : ∀ n, Orbit D A n → ¬ 5 ∣ n → P n) (N : Nat) :
    N/(60*D*cap (5*D)) ≤ ShiftCover.count (fun n => value u v n = 0 ∧ P n) 1 N := by
  have choose : ∃ c, c ≤ 5*D ∧ ¬ 5 ∣ c ∧ c%D = A%D := by
    have p := Nat.mod_lt A hD
    by_cases m : 5 ∣ A%D
    · have nd : ¬ 5 ∣ D := by
        intro d
        have eq := Nat.mod_mod_of_dvd A d
        omega
      exact ⟨A%D+D,by omega,by omega,by simp⟩
    exact ⟨A%D,by omega,m,by simp⟩
  obtain ⟨c,le,nc,eq⟩ := choose
  rw [show 60*D = 12*(5*D) by omega]
  apply orbit_count_five g (Nat.dvd_mul_right 5 D) (by omega) nc le
  intro n o
  refine incl n ?_ (o.unit (Nat.dvd_mul_right 5 D) nc)
  obtain ⟨i,j,h⟩ := o
  have dv : D ∣ 5*D := Nat.dvd_mul_left D 5
  refine ⟨i,j,?_⟩
  rw [← Nat.mod_mod_of_dvd n dv,h,Nat.mod_mod_of_dvd _ dv,Nat.mul_mod,eq,← Nat.mul_mod]

/-- Count only those losing multiples of D which are not themselves
multiples of five. The denominator remains quadratic in D. -/
theorem away (g : Star u v) (hd : ¬ 5 ∣ D) (N : Nat) :
    N/(60*cap (5*D)) ≤
      ShiftCover.count (fun n => value u v n = 0 ∧ ¬ 5 ∣ n) D N := by
  have hD : 0 < D := by omega
  have q := orbit_count (D := D) (A := 0) g hD (Or.inr hd)
    (P := fun n => D ∣ n ∧ ¬ 5 ∣ n) (fun n h e => by
      obtain ⟨i,j,t⟩ := h
      exact ⟨Nat.dvd_iff_mod_eq_zero.mpr (by simpa using t),e⟩) (D*N)
  rw [show 60*D*cap (5*D) = D*(60*cap (5*D)) by ac_rfl,
    Nat.mul_div_mul_left _ _ hD] at q
  apply Nat.le_trans q
  let L := (List.range (D*N+1)).filter (fun n =>
    decide (0 < n ∧ value u v (1*n) = 0 ∧ D ∣ (1*n) ∧ ¬ 5 ∣ (1*n)))
  have info {m : Nat} (hm : m ∈ L) :
      0 < m ∧ m ≤ D*N ∧ value u v m = 0 ∧ D ∣ m ∧ ¬ 5 ∣ m := by
    obtain ⟨r,t⟩ := List.mem_filter.mp hm
    obtain ⟨p,h⟩ := of_decide_eq_true t
    exact ⟨p,Nat.le_of_lt_succ (List.mem_range.mp r),by simpa using h⟩
  have nd : (L.map (· / D)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have base : L.Pairwise (· ≠ ·) :=
      List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    apply List.Pairwise.imp_of_mem _ base
    intro i j hi hj ne eq
    have e := congrArg (fun m => D*m) eq
    apply ne
    simpa only [Nat.mul_div_cancel' (info hi).2.2.2.1,Nat.mul_div_cancel' (info hj).2.2.2.1] using e
  have sub : L.map (· / D) ⊆ (List.range (N+1)).filter
      (fun n => decide (0 < n ∧ value u v (D*n) = 0 ∧ ¬ 5 ∣ D*n)) := by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p,le,z,dv,w⟩ := info hm
    have eq := Nat.mul_div_cancel' dv
    have pos : 0 < m/D := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at eq; omega)
    have bound : m/D ≤ N := Nat.le_of_mul_le_mul_left (by rwa [eq]) hD
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨pos,by rw [eq]; exact ⟨z,w⟩⟩⟩
  simpa only [List.length_map,L,ShiftCover.count] using nd.length_le_of_subset sub

end IMark.Long.CoprimeSteps
