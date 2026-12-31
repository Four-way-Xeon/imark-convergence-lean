import IMark.Research.ComplexityDriverGame

/-!
# Quasipolynomial factor growth for arbitrary finite i-Mark rules

At scale 2^k, keep one record for each product of powers of the listed
divisors, with exponents between 0 and k. Division order is immaterial.
Each record stores a residue (with a separate zero marker) and w+1 digits
of the true play at the quotient. Thus d listed divisors require at most
(k+1)^d records, irrespective of the depth of a synchronization test.

The code determines both the true Grundy word and the list of division
inputs at every position of the block. No regularity, convergence or
independence assumptions are needed, including at the short initial heaps.
-/

namespace IMark.Driven.Rules

open IMark.Long.Complexity

namespace QuotientCode

variable {k a b i n d x y : Nat} {R : Rules} {D : List Nat}

/-- Repeated values in this list are harmless. -/
def products (k : Nat) : List Nat → List Nat
  | [] => [1]
  | d::ds => (List.range (k+1)).flatMap (fun i => (products k ds).map fun e => d^i*e)

theorem size (k : Nat) (D : List Nat) : (products k D).length = (k+1)^D.length := by
  induction D with
  | nil => simp [products]
  | cons d ds ih =>
    simp [products,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,
      Nat.pow_succ',Nat.mul_comm]

private theorem cons {ds : List Nat} {e : Nat} :
    e ∈ products k (d::ds) ↔ ∃ i ≤ k, ∃ t ∈ products k ds, d^i*t = e := by
  simp [products,Nat.lt_succ_iff]

private theorem one (k : Nat) (D : List Nat) : 1 ∈ products k D := by
  induction D with
  | nil => simp [products]
  | cons d ds ih => exact cons.mpr ⟨0,by omega,1,ih,by simp⟩

private theorem more (h : x ∈ products k D) : x ∈ products (k+1) D := by
  induction D generalizing x with
  | nil => exact h
  | cons a ds ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := cons.mp h
    exact cons.mpr ⟨i,by omega,t,ih ht,rfl⟩

private theorem extend (hd : d ∈ D) (h : x ∈ products k D) :
    d*x ∈ products (k+1) D := by
  induction D generalizing x with
  | nil => simp at hd
  | cons a ds ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := cons.mp h
    rcases List.mem_cons.mp hd with rfl|hm
    · exact cons.mpr ⟨i+1,by omega,t,more ht,by rw [Nat.pow_succ',Nat.mul_assoc]⟩
    exact cons.mpr ⟨i,by omega,d*t,ih hm ht,by ac_rfl⟩

theorem pos (R : Rules) : 0 < R.D.prod := by
  have aux (D : List Nat) (h : ∀ d ∈ D, 1 < d) : 0 < D.prod := by
    induction D with
    | nil => simp
    | cons d ds ih =>
      have := h d (by simp)
      exact Nat.mul_pos (by omega) (ih (fun x hx => h x (by simp [hx])))
  exact aux R.D R.divs

theorem divides (h : d ∈ D) : d ∣ D.prod := by
  induction D with
  | nil => simp at h
  | cons a ds ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|hm
    · exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (ih hm) _

def base (R : Rules) := (R.D.prod+1)*R.radix^(R.w+1)

private def flag (R : Rules) (x : Nat) := if x=0 then 0 else x%R.D.prod+1
private def record (R : Rules) (x : Nat) := flag R x + (R.D.prod+1) *
  pack R.radix (fun i => R.value (x+i)) (R.w+1)

private theorem flag_lt (R : Rules) (x : Nat) : flag R x < R.D.prod+1 := by
  have := Nat.mod_lt x (pos R)
  unfold flag
  split <;> omega

private theorem valid (R : Rules) (x i : Nat) : R.value (x+i) < R.radix :=
  R.digit_lt (R.true_legal 0) (Nat.zero_le _)

private theorem record_lt (R : Rules) (x : Nat) : record R x < base R :=
  pair_lt (flag_lt R x) (pack_lt (valid R x) _)

private def write (R : Rules) (a : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => record R (a/d) + base R * write R a ds

private theorem write_lt (R : Rules) (a : Nat) (ds : List Nat) :
    write R a ds < base R ^ ds.length := by
  induction ds with
  | nil => simp [write]
  | cons x ds ih =>
    rw [write,List.length_cons,Nat.pow_succ']
    exact pair_lt (record_lt _ _) ih

private theorem read {ds : List Nat} (h : write R a ds = write R b ds) (hx : x ∈ ds) :
    record R (a/x) = record R (b/x) := by
  induction ds with
  | nil => simp at hx
  | cons i ds ih =>
    rw [write,write] at h
    obtain ⟨e,f⟩ := pair_unique (record_lt _ _) (record_lt _ _) h
    rcases List.mem_cons.mp hx with rfl|hm
    · exact e
    exact ih f hm

def key (R : Rules) (k a : Nat) := write R a (products k R.D)
def volume (R : Rules) (k : Nat) := base R ^ ((k+1)^R.D.length)

theorem key_lt (R : Rules) (k a : Nat) : key R k a < volume R k := by
  have := write_lt R a (products k R.D)
  rwa [size] at this

private def Same (R : Rules) (k a b : Nat) :=
  ∀ t ∈ products k R.D, record R (a/t) = record R (b/t)

private theorem Same.here (h : Same R k a b) : record R a = record R b := by
  simpa using h 1 (one _ _)

private theorem Same.drop (h : Same R (k+1) a b) (hd : d ∈ R.D) :
    Same R k (a/d) (b/d) := by
  intro t ht
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  exact h _ (extend hd ht)

private theorem Same.head (h : Same R k a b) :
    (a=0 ↔ b=0) ∧ a%R.D.prod=b%R.D.prod ∧
      ∀ i ≤ R.w, R.value (a+i) = R.value (b+i) := by
  obtain ⟨e,f⟩ := pair_unique (flag_lt R a) (flag_lt R b) h.here
  have info : (a=0 ↔ b=0) ∧ a%R.D.prod=b%R.D.prod := by
    unfold flag at e
    split at e <;> split at e
    · rename_i ha hb
      simp [ha,hb]
    all_goals omega
  exact ⟨info.1,info.2,fun i hi => unpack (valid R a) (valid R b) f _ (by omega)⟩

private theorem filtered {f g : Nat → Option Nat} (h : ∀ d ∈ D, f d = g d) :
    D.filterMap f = D.filterMap g := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h d (by simp),
      ih fun i hi => h i (by simp [hi])]

private theorem div_step (x t : Nat) (hd : 0 < d) :
    (x+t)/d = x/d + (x%d+t)/d := by
  calc
    _ = (d*(x/d)+(x%d+t))/d :=
      congrArg (· / d) (by have := Nat.div_add_mod x d;omega)
    _ = _ := Nat.mul_add_div hd _ _

private theorem update (h : Same R (k+1) a b)
    (children : ∀ d ∈ R.D, ∀ i ≤ 2^k, R.value (a/d+i) = R.value (b/d+i))
    (hi : i ≤ 2^(k+1)) : R.inputs (a+i) = R.inputs (b+i) := by
  obtain ⟨hz,hr,_⟩ := h.head
  unfold inputs divisions
  rw [List.map_filterMap,List.map_filterMap]
  apply filtered
  intro d hd
  have hd' := R.divs d hd
  have hp : 0 < d := by omega
  have e : a%d=b%d := by
    rw [← Nat.mod_mod_of_dvd a (divides hd),← Nat.mod_mod_of_dvd b (divides hd),hr]
  have hm : (a+i)%d=(b+i)%d := by rw [Nat.add_mod,Nat.add_mod b,e]
  have eq : R.value ((a+i)/d) = R.value ((b+i)/d) := by
    rw [div_step _ _ hp,div_step b _ hp,e]
    apply children d hd
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul]
    rw [Nat.pow_succ] at hi
    have := Nat.mul_le_mul_left (2^k) hd'
    have := Nat.mod_lt b hp
    omega
  have posEq : 0 < a+i ↔ 0 < b+i := by omega
  simp only [Nat.dvd_iff_mod_eq_zero,hm,posEq]
  split <;> simp [eq]

private theorem values (h : Same R k a b) :
    ∀ i ≤ 2^k, R.value (a+i) = R.value (b+i) := by
  induction k generalizing a b with
  | zero =>
    have := R.positive
    exact fun i hi => h.head.2.2 i (by omega)
  | succ k ih =>
    intro t ht
    induction t using Nat.strongRecOn with
    | ind t smaller =>
      by_cases hw : t ≤ R.w
      · exact h.head.2.2 t hw
      rw [(R.true_legal 0).1 (a+t) (by omega),(R.true_legal 0).1 (b+t) (by omega),
        update h (fun _ hd => ih (h.drop hd)) ht]
      have steps : R.S.map (fun s => R.value (a+t-s)) =
          R.S.map (fun s => R.value (b+t-s)) := by
        apply List.map_congr_left
        intro s hs
        obtain ⟨_,_⟩ := R.steps_le s hs
        rw [Nat.add_sub_assoc (by omega : s ≤ t),Nat.add_sub_assoc (by omega : s ≤ t)]
        exact smaller (t-s) (by omega) (by omega)
      rw [steps]

/-- A single code specifies the whole true word and every driving input. -/
theorem determines (h : key R (k+1) a = key R (k+1) b) (hi : i ≤ 2^(k+1)) :
    R.value (a+i) = R.value (b+i) ∧ R.inputs (a+i) = R.inputs (b+i) := by
  have same : Same R (k+1) a b := fun _ ht => read h ht
  exact ⟨values same _ hi,update same (fun _ hd => values (same.drop hd)) hi⟩

/-! ## Distinct factors of the joint sequence -/

abbrev Word := List (Nat × List Nat)

def word (R : Rules) (L a : Nat) : Word :=
  (List.range L).map fun i => (R.value (a+i), R.inputs (a+i))

private def distinct : List Word → List Word
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem mem_distinct (x : Word) (xs : List Word) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y xs ih =>
    rw [distinct]
    split
    · rename_i h
      simp [ih,List.mem_cons]
      intro e
      exact e.symm ▸ h
    simp [ih]

private theorem nodup_distinct (xs : List Word) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    rename_i h
    exact List.nodup_cons.mpr ⟨fun hit => h ((mem_distinct _ _).mp hit),ih⟩

private noncomputable def select (R : Rules) (k z : Nat) : Nat := by
  classical
  exact if h : ∃ a, key R k a = z then Classical.choose h else 0

private theorem chose (R : Rules) (k a : Nat) :
    key R k (select R k (key R k a)) = key R k a := by
  classical
  have hw : ∃ b, key R k b = key R k a := ⟨a,rfl⟩
  unfold select
  rw [dite_eq_left hw]
  exact Classical.choose_spec hw

noncomputable def dictionary (R : Rules) (L : Nat) : List Word :=
  distinct ((List.range (volume R (L.log2+1))).map
    fun z => word R L (select R (L.log2+1) z))

/-- The dictionary contains every joint factor exactly once. -/
theorem dictionary_spec (R : Rules) (L : Nat) :
    (dictionary R L).Nodup ∧ ∀ z, z ∈ dictionary R L ↔ ∃ a, word R L a = z := by
  refine ⟨nodup_distinct _,?_⟩
  intro z
  rw [dictionary,mem_distinct,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨a,rfl⟩
  refine ⟨key R (L.log2+1) a,List.mem_range.mpr (key_lt _ _ _),?_⟩
  unfold word
  apply List.map_congr_left
  intro i hi
  have le := Nat.lt_trans (List.mem_range.mp hi) (Nat.lt_log2_self (n := L))
  obtain ⟨e,f⟩ := determines (chose R (L.log2+1) a) (Nat.le_of_lt le)
  exact Prod.ext e f

noncomputable def factorCount (R : Rules) (L : Nat) := (dictionary R L).length

/-- With d listed divisors, at most C^((floor(log₂ L)+2)^d) joint factors
occur. The constant C = (product(D)+1) · radix^(w+1) is independent of L. -/
theorem quasipolynomial (R : Rules) (L : Nat) :
    factorCount R L ≤ base R ^ ((L.log2+2)^R.D.length) := by
  have sub : dictionary R L ⊆ (List.range (volume R (L.log2+1))).map
      (fun z => word R L (select R (L.log2+1) z)) :=
    fun _ h => (mem_distinct _ _).mp h
  have h := (dictionary_spec R L).1.length_le_of_subset sub
  rwa [List.length_map,List.length_range] at h

private theorem square (h : 6 ≤ n) : (n+2)^2 ≤ 2^n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction t with
  | zero => decide
  | succ t ih =>
    rw [← Nat.add_assoc 6 t 1,Nat.pow_succ 2 (6+t)]
    have step (m : Nat) (hm : 3 ≤ m) : (m+1)^2 ≤ m^2*2 := by
      have := Nat.mul_le_mul_right m hm
      rw [Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add]
      omega
    rw [show 6+t+1+2=6+t+2+1 by omega]
    exact Nat.le_trans (step _ (by omega)) (Nat.mul_le_mul_right 2 ih)

/-- An explicit elementary cutoff, chosen for convenience. -/
theorem small (A d : Nat) (hn : 2^(A+d+6) ≤ n) : A*(n+2)^d ≤ 2^n := by
  let m := (n+2).log2
  have hm : A+d+6 ≤ m :=
    (Nat.le_log2 (by omega : n+2 ≠ 0)).mpr (by omega)
  have e : A+(m+1)*d ≤ n := by
    have h₁ := Nat.mul_le_mul_left (m+1) hm
    have h₂ := Nat.le_mul_of_pos_left A (by omega : 0 < m+1)
    have h₃ := Nat.le_trans (square (n := m) (by omega))
      (Nat.log2_self_le (by omega : n+2 ≠ 0))
    rw [Nat.mul_add,Nat.mul_add] at h₁
    rw [Nat.pow_two,Nat.add_mul m,Nat.mul_add m] at h₃
    rw [Nat.add_mul m 1 m] at h₁
    omega
  calc
    _ ≤ 2^A*(2^(m+1))^d :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)
    _ = 2^(A+(m+1)*d) := by rw [Nat.pow_add 2 A,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) e

def cutoff (R : Rules) (t : Nat) := 2^(2^(((base R).log2+1)*t+R.D.length+6))

theorem entropy_bound (R : Rules) (t : Nat) {L : Nat} (hL : cutoff R t ≤ L) :
    factorCount R L ^ t ≤ 2^L := by
  have hp : L ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hL)
  have h := small (((base R).log2+1)*t) R.D.length ((Nat.le_log2 hp).mpr hL)
  have e := Nat.le_trans h (Nat.log2_self_le hp)
  have hb : base R ≤ 2^((base R).log2+1) := Nat.le_of_lt Nat.lt_log2_self
  apply Nat.le_trans (Nat.pow_le_pow_left
    (Nat.le_trans (quasipolynomial R L) (Nat.pow_le_pow_left hb _)) t)
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc,Nat.mul_right_comm _ _ t]
  exact Nat.pow_le_pow_right (by decide) e

theorem zero_entropy (R : Rules) :
    ∀ t : Nat, ∃ N : Nat, ∀ L ≥ N, factorCount R L ^ t ≤ 2^L :=
  fun t => ⟨cutoff R t, fun _ hL => entropy_bound R t hL⟩

end QuotientCode
end IMark.Driven.Rules
