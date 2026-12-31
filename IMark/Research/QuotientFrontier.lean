import IMark.Research.QuotientCode
import IMark.Research.ComplexityDriverHistory

/-!
# Only the last quotient layer is needed under a uniform bound

Assuming a paper bound c, the general recent-history theorem reconstructs
every layer from the next one, without keeping internal boundaries. At
depth k, the exponent of the last divisor is fixed by the other exponents
and k. For d ≥ 1 listed divisors at most (k+1)^(d−1) records suffice.

The argument works for every finite nonempty subtraction set, allows
dependent divisors and counts both Grundy values and division-input lists.
It specializes to polynomial growth for any two divisors.
-/

namespace IMark.Driven.Rules.QuotientFrontier

open IMark.Long.Complexity (pack pack_lt pair_lt pair_unique unpack)
open QuotientCode (word dictionary dictionary_spec factorCount pos divides)

variable {R : Rules} {D : List Nat} {x y c a b d i k j r m t L : Nat}

/-- The denominator is a product of exactly k choices from D. -/
def Reach (D : List Nat) : Nat → Nat → Prop
  | 0,x => x = 1
  | k+1,x => ∃ d ∈ D, ∃ y, Reach D k y ∧ x = d*y

private theorem separate (h : Reach (d::D) m x) :
    ∃ i ≤ m, ∃ y, Reach D (m-i) y ∧ x = d^i*y := by
  induction m generalizing x with
  | zero =>
    exact ⟨0,by omega,1,rfl,by simpa [Reach] using h⟩
  | succ m ih =>
    obtain ⟨a,ha,z,hz,rfl⟩ := h
    obtain ⟨i,hi,y,hy,rfl⟩ := ih hz
    rcases List.mem_cons.mp ha with rfl|hm
    · exact ⟨i+1,by omega,y,by rwa [Nat.succ_sub_succ_eq_sub],by rw [Nat.pow_succ',Nat.mul_assoc]⟩
    refine ⟨i,by omega,a*y,?_,by ac_rfl⟩
    rw [show m+1-i=m-i+1 by omega,Reach]
    exact ⟨a,hm,y,hy,rfl⟩

/-- A padded list of all possible products at depth m ≤ k.
The final exponent is determined by the remaining depth. -/
def frontier (k : Nat) : List Nat → Nat → List Nat
  | [],_ => [1]
  | [d],m => [d^m]
  | d::e::ds,m => (List.range (k+1)).flatMap fun i =>
      (frontier k (e::ds) (m-i)).map fun x => d^i*x

theorem size (k m : Nat) (D : List Nat) :
    (frontier k D m).length = (k+1)^(D.length-1) := by
  induction D generalizing m with
  | nil => simp [frontier]
  | cons d ds ih =>
    cases ds with
    | nil => simp [frontier]
    | cons e ds =>
      simp [frontier,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat,Nat.pow_succ']

theorem mem (h : Reach D m x) (hm : m ≤ k) : x ∈ frontier k D m := by
  induction D generalizing m x with
  | nil =>
    cases m with
    | zero => simpa [Reach,frontier] using h
    | succ => simp [Reach] at h
  | cons d ds ih =>
    obtain ⟨i,hi,y,hy,rfl⟩ := separate h
    cases ds with
    | nil =>
      have hz : m-i=0 := by
        cases ht : m-i with
        | zero => rfl
        | succ => rw [ht,Reach] at hy; simp at hy
      rw [hz,Reach] at hy
      simp [frontier,hy,show m=i by omega]
    | cons e ds =>
      rw [frontier]
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨y,ih hy (by omega),rfl⟩⟩

/-- An exact common residue records all required division phases. -/
private theorem phase_drop (hd : d ∈ R.D) (h : x%R.D.prod^(k+1) = y%R.D.prod^(k+1)) :
    x%d=y%d ∧ x/d%R.D.prod^k = y/d%R.D.prod^k := by
  have dv : d*R.D.prod^k ∣ R.D.prod^(k+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_dvd_mul (divides hd) (Nat.dvd_refl _)
  have e : x%(d*R.D.prod^k)=y%(d*R.D.prod^k) := by
    rw [← Nat.mod_mod_of_dvd x dv,← Nat.mod_mod_of_dvd y dv,h]
  constructor
  · rw [← Nat.mod_mul_right_mod x d (R.D.prod^k),← Nat.mod_mul_right_mod y d (R.D.prod^k),e]
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self y,e]

private theorem div_behind (hp : 0 < d) (ht : t ≤ x) (h : d ∣ x-t) :
    (x-t)/d=x/d-t/d := by
  obtain ⟨q,hq⟩ := h
  have eq : x=t+d*q := by omega
  rw [hq,Nat.mul_div_cancel_left _ hp,eq,Nat.add_mul_div_left _ _ hp]
  omega

private theorem congruent {f g : Nat → Option Nat} (h : ∀ d ∈ D, f d = g d) :
    D.filterMap f = D.filterMap g := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h d (by simp),
      ih fun i hi => h i (by simp [hi])]

private theorem parents (hx : 2*c+2^(k+1) ≤ x) (hy : 2*c+2^(k+1) ≤ y)
    (phase : x%R.D.prod^(k+1) = y%R.D.prod^(k+1))
    (hits : ∀ d ∈ R.D, ∀ t < c+2^k, R.value (x/d-t) = R.value (y/d-t))
    (ht : t < 2*c+2^(k+1)) : R.inputs (x-t) = R.inputs (y-t) := by
  unfold inputs divisions
  rw [List.map_filterMap,List.map_filterMap]
  apply congruent
  intro d hd
  have hp := R.divs d hd
  have p : 0 < d := by omega
  obtain ⟨a,b,hm⟩ := Nat.mod_eq_mod_iff.mp (phase_drop hd phase).1
  have he : (x-t)%d=(y-t)%d := Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
  have dvd : d ∣ x-t ↔ d ∣ y-t := by rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,he]
  by_cases h : d ∣ x-t
  · have h' := dvd.mp h
    have bound : t/d < c+2^k := by
      rw [Nat.pow_succ] at ht
      apply (Nat.div_lt_iff_lt_mul p).mpr
      exact Nat.lt_of_lt_of_le (by omega : t < (c+2^k)*2)
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ d))
    rw [ite_eq_left ⟨hp,by omega,h⟩,ite_eq_left ⟨hp,by omega,h'⟩,
      div_behind p (by omega) h,div_behind p (by omega) h']
    exact congrArg some (hits d hd _ bound)
  have h' : ¬ d ∣ y-t := mt dvd.mpr h
  simp [h,h']

def guard (R : Rules) (c k : Nat) := (2*c+2)*(2*R.D.prod)^k

private theorem guard_large (R : Rules) (c k : Nat) : 2*c+2^k ≤ guard R c k := by
  have hp := pos R
  have hpow := Nat.pow_le_pow_left (by omega : 2 ≤ 2*R.D.prod) k
  have he := Nat.le_mul_of_pos_right (2*c) (Nat.pow_pos (n := k) (by omega : 0 < 2*R.D.prod))
  rw [guard,Nat.add_mul]
  omega

private theorem guard_drop (h : guard R c (k+1) ≤ x) (hd : d ∈ R.D) :
    guard R c k ≤ x/d := by
  apply (Nat.le_div_iff_mul_le (by have := R.divs _ hd;omega : 0 < d)).mpr
  have hd' := Nat.le_of_dvd (pos R) (divides hd)
  rw [guard,Nat.pow_succ,← Nat.mul_assoc] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : d ≤ 2*R.D.prod)) h

/-- Each exact depth-k quotient contributes only c+1 true digits. -/
def Leaves (R : Rules) (c k x y : Nat) :=
  ∀ d, Reach R.D k d → ∀ i < c+1, R.value (x/d-i) = R.value (y/d-i)

theorem reconstruct (hc : R.PaperBound c) (hx : guard R c k ≤ x)
    (hy : guard R c k ≤ y) (phase : x%R.D.prod^k=y%R.D.prod^k)
    (leaves : Leaves R c k x y) (hi : i < c+2^k) :
    R.value (x-i) = R.value (y-i) ∧
      (0 < k → R.inputs (x-i) = R.inputs (y-i)) := by
  induction k generalizing x y i with
  | zero =>
    have eq := leaves 1 rfl i (by omega)
    exact ⟨by simpa using eq,by omega⟩
  | succ k ih =>
    have bigX := Nat.le_trans (guard_large _ _ _) hx
    have bigY := Nat.le_trans (guard_large _ _ _) hy
    have eq (d) (hd : d ∈ R.D) (t) (ht : t < c+2^k) :
        R.value (x/d-t) = R.value (y/d-t) := by
      apply (ih (guard_drop hx hd) (guard_drop hy hd) (phase_drop hd phase).2 _ ht).1
      intro e he i hi
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
      exact leaves _ ⟨d,hd,e,he,rfl⟩ _ hi
    have same (t : Nat) (ht : t < 2*c+2^(k+1)) :=
      parents bigX bigY phase eq ht
    refine ⟨R.recent hc (by omega) (by omega) ?_,fun _ => same _ (by omega)⟩
    intro j hj
    rw [Nat.sub_sub,Nat.sub_sub]
    exact same _ (by omega)

/-! ## Counting joint factors by the final layer -/

def phaseCount (R : Rules) (c k : Nat) := (2*c+3)*(2*R.D.prod)^k

private def phase (R : Rules) (c k x : Nat) :=
  if x < guard R c k then x else guard R c k + x%R.D.prod^k

private theorem phase_lt (R : Rules) (c k x : Nat) : phase R c k x < phaseCount R c k := by
  have h := Nat.mod_lt x (Nat.pow_pos (n := k) (pos R))
  have e := Nat.pow_le_pow_left (by omega : R.D.prod ≤ 2*R.D.prod) k
  unfold phase phaseCount guard
  rw [Nat.succ_mul (2*c+2)]
  split <;> omega

private def digits (R : Rules) (c x d : Nat) :=
  pack R.radix (fun i => R.value (x/d-i)) (c+1)

private theorem digit_lt (R : Rules) (x d i : Nat) : R.value (x/d-i) < R.radix :=
  R.digit_lt (R.true_legal 0) (Nat.zero_le _)

private theorem digits_lt (R : Rules) (c x d : Nat) : digits R c x d < R.radix^(c+1) :=
  pack_lt (digit_lt R x d) _

private def layer (R : Rules) (c x : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => digits R c x d + R.radix^(c+1)*layer R c x ds

private theorem layer_lt (R : Rules) (c x : Nat) (ds : List Nat) :
    layer R c x ds < (R.radix^(c+1))^ds.length := by
  induction ds with
  | nil => simp [layer]
  | cons d ds ih =>
    rw [layer,List.length_cons,@Nat.pow_succ' (R.radix^(c+1)) ds.length]
    exact pair_lt (digits_lt _ _ _ _) ih

private theorem recorded {ds : List Nat} (h : layer R c x ds = layer R c y ds)
    (hd : d ∈ ds) : digits R c x d = digits R c y d := by
  induction ds with
  | nil => simp at hd
  | cons t ds ih =>
    rw [layer,layer] at h
    obtain ⟨e,g⟩ := pair_unique (digits_lt _ _ _ _) (digits_lt _ _ _ _) h
    rcases List.mem_cons.mp hd with rfl|hm
    · exact e
    exact ih g hm

def code (R : Rules) (c k : Nat) (ds : List Nat) (x : Nat) :=
  phase R c k x + phaseCount R c k * layer R c x ds

private theorem code_lt (R : Rules) (c k : Nat) (ds : List Nat) (x : Nat) :
    code R c k ds x < phaseCount R c k * (R.radix^(c+1))^ds.length :=
  pair_lt (phase_lt R c k x) (layer_lt R c x ds)

private theorem same_word {ds : List Nat} (hc : R.PaperBound c)
    (hk : 0 < k) (hL : L < 2^k) (cover : ∀ d, Reach R.D k d → d ∈ ds)
    (h : code R c k ds (a+L) = code R c k ds (b+L)) : word R L a = word R L b := by
  obtain ⟨p,e⟩ := pair_unique (phase_lt R c k (a+L)) (phase_lt R c k (b+L)) h
  unfold phase at p
  split at p <;> split at p
  · rw [show a=b by omega]
  · rename_i ha hb
    exact False.elim (Nat.not_le.mpr ha (by rw [p];exact Nat.le_add_right _ _))
  · rename_i ha hb
    exact False.elim (Nat.not_le.mpr hb (by rw [← p];exact Nat.le_add_right _ _))
  have leaves : Leaves R c k (a+L) (b+L) := by
    intro d hd
    exact unpack (digit_lt _ _ _) (digit_lt _ _ _) (recorded e (cover d hd))
  unfold word
  apply List.map_congr_left
  intro i hi
  have hit := List.mem_range.mp hi
  obtain ⟨value,input⟩ := reconstruct (k := k) hc (by omega) (by omega)
    (by omega) leaves (by omega : L-i < c+2^k)
  rw [show a+L-(L-i)=a+i by omega,show b+L-(L-i)=b+i by omega] at value input
  exact Prod.ext value (input hk)

/-- Any cover of the denominator products at *exactly* depth k can be
used. In particular equal products need not be counted more than once. -/
theorem count_by_cover {ds : List Nat} (hc : R.PaperBound c)
    (hk : 0 < k) (hL : L < 2^k) (cover : ∀ d, Reach R.D k d → d ∈ ds) :
    factorCount R L ≤ phaseCount R c k * (R.radix^(c+1))^ds.length := by
  classical
  let key := fun a => code R c k ds (a+L)
  let choose := fun z => if h : ∃ a, key a=z then Classical.choose h else 0
  have picked (a : Nat) : key (choose (key a)) = key a := by
    have hw : ∃ b, key b=key a := ⟨a,rfl⟩
    simp only [choose,dite_eq_left hw]
    exact Classical.choose_spec hw
  let count := phaseCount R c k * (R.radix^(c+1))^ds.length
  have sub : dictionary R L ⊆ (List.range count).map (fun z => word R L (choose z)) := by
    intro z hz
    obtain ⟨a,rfl⟩ := (dictionary_spec R L).2 _ |>.mp hz
    exact List.mem_map.mpr ⟨key a,List.mem_range.mpr (code_lt R c k ds (a+L)),
      same_word hc hk hL cover (picked a)⟩
  have h := (dictionary_spec R L).1.length_le_of_subset sub
  rwa [List.length_map,List.length_range] at h

/-- Concrete bound before absorbing the residue cost into the base. -/
theorem count (hc : R.PaperBound c) (hk : 0 < k) (hL : L < 2^k) :
    factorCount R L ≤ phaseCount R c k * (R.radix^(c+1))^((k+1)^(R.D.length-1)) := by
  have h := count_by_cover (ds := frontier k R.D k) hc hk hL
    (fun _ hd => mem hd (Nat.le_refl _))
  rwa [size] at h

def exponent (R : Rules) := max 1 (R.D.length-1)
def base (R : Rules) (c : Nat) := (2*c+3)*(2*R.D.prod)*R.radix^(c+1)

/-- A bound of C^((floor(log₂ L)+2)^max(1,d−1)) with d = D.length. -/
theorem growth (hc : R.PaperBound c) (L : Nat) :
    factorCount R L ≤ base R c ^ ((L.log2+2)^exponent R) := by
  have p := pos R
  let m := (L.log2+2)^exponent R
  have hm : L.log2+2 ≤ m := Nat.le_self_pow (by unfold exponent;omega) _
  have h := count hc (Nat.succ_pos L.log2) (Nat.lt_log2_self (n := L))
  apply Nat.le_trans h
  rw [base,Nat.mul_pow,Nat.mul_pow,phaseCount]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul (Nat.le_self_pow (by omega : m ≠ 0) _)
      (Nat.pow_le_pow_right (by omega) (by omega : L.log2+1 ≤ m))
  exact Nat.pow_le_pow_right (Nat.pow_pos R.radix_pos)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))

/-- For any finite subtraction list and at most two divisors, a paper
bound gives a polynomial bound on the joint factor count. -/
theorem polynomial (hc : R.PaperBound c) (hd : R.D.length ≤ 2) (hL : 0 < L) :
    factorCount R L ≤ base R c ^ 2 * L ^ ((base R c).log2+1) := by
  have h := growth hc L
  rw [show exponent R = 1 by unfold exponent;omega,Nat.pow_one,Nat.add_comm L.log2,
    Nat.pow_add] at h
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  have hb := Nat.le_of_lt (Nat.lt_log2_self (n := base R c))
  apply Nat.le_trans (Nat.pow_le_pow_left hb L.log2)
  rw [← Nat.pow_mul,Nat.mul_comm _ L.log2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

theorem polynomial_growth (hc : R.PaperBound c) (hd : R.D.length ≤ 2) :
    ∃ K, ∀ L, 2 ≤ L → factorCount R L ≤ L^K := by
  refine ⟨((base R c)^2).log2+1+((base R c).log2+1),?_⟩
  intro L hL
  rw [Nat.pow_add]
  apply Nat.le_trans (polynomial hc hd (by omega : 0 < L))
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_left hL _))

theorem no_bound_of_superpolynomial (hd : R.D.length ≤ 2)
    (h : ∀ K : Nat, ∃ L, 2 ≤ L ∧ L^K < factorCount R L) :
    ¬∃ c, R.PaperBound c := by
  rintro ⟨c,hc⟩
  obtain ⟨K,hK⟩ := polynomial_growth hc hd
  obtain ⟨L,hL,big⟩ := h K
  exact Nat.not_lt_of_ge (hK L hL) big

/-! ## Arbitrarily many divisors on one geometric progression -/

/-- At most E(k+1) denominator products suffice at each exact depth. -/
def LinearCover (R : Rules) (E : Nat) : Prop :=
  ∀ k, ∃ ds : List Nat, ds.length ≤ E*(k+1) ∧ ∀ d, Reach R.D k d → d ∈ ds

def linearBase (R : Rules) (c E : Nat) :=
  (2*c+3)*(2*R.D.prod)*(R.radix^(c+1))^E

theorem polynomial_of_linear {E : Nat} (hc : R.PaperBound c) (cover : LinearCover R E)
    (hL : 0 < L) :
    factorCount R L ≤ linearBase R c E ^ 2 * L ^ ((linearBase R c E).log2+1) := by
  obtain ⟨ds,sz,all⟩ := cover (L.log2+1)
  have estimate : factorCount R L ≤ linearBase R c E ^ (L.log2+2) := by
    apply Nat.le_trans (count_by_cover hc (Nat.succ_pos L.log2) Nat.lt_log2_self all)
    rw [linearBase,Nat.mul_pow,Nat.mul_pow,phaseCount,← Nat.pow_mul (R.radix^(c+1))]
    have hp := pos R
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (Nat.pow_pos R.radix_pos) sz)
  rw [Nat.add_comm L.log2,Nat.pow_add] at estimate
  apply Nat.le_trans estimate
  apply Nat.mul_le_mul_left
  have hb := Nat.le_of_lt (Nat.lt_log2_self (n := linearBase R c E))
  apply Nat.le_trans (Nat.pow_le_pow_left hb L.log2)
  rw [← Nat.pow_mul,Nat.mul_comm _ L.log2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

/-- For example, 6, 12, 24 and 48 all lie on the same progression.
The common factor and ratio need not be powers of a common integer. -/
def Geometric (R : Rules) (a b E : Nat) : Prop :=
  ∀ d ∈ R.D, ∃ j ≤ E, d = a*b^j

theorem Geometric.linear {E : Nat} (h : Geometric R a b E) : LinearCover R (E+1) := by
  have product (k d) (hd : Reach R.D k d) :
      ∃ j ≤ E*k, d = a^k*b^j := by
    induction k generalizing d with
    | zero =>
      rw [Reach] at hd
      exact ⟨0,by omega,by simp [hd]⟩
    | succ k ih =>
      obtain ⟨x,hx,y,hy,rfl⟩ := hd
      obtain ⟨i,hi,rfl⟩ := h x hx
      obtain ⟨j,hj,rfl⟩ := ih y hy
      exact ⟨i+j,by rw [Nat.mul_succ];omega,by rw [Nat.pow_add b i j,Nat.pow_succ a k];ac_rfl⟩
  intro k
  refine ⟨(List.range (E*k+1)).map (fun j => a^k*b^j),?_,?_⟩
  · rw [List.length_map,List.length_range,Nat.mul_succ,Nat.succ_mul]
    omega
  intro d hd
  obtain ⟨j,hj,rfl⟩ := product _ _ hd
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩

theorem geometric_polynomial {E : Nat} (hc : R.PaperBound c)
    (h : Geometric R a b E) (hL : 0 < L) :
    factorCount R L ≤ linearBase R c (E+1) ^ 2 * L ^ ((linearBase R c (E+1)).log2+1) :=
  polynomial_of_linear hc h.linear hL

end IMark.Driven.Rules.QuotientFrontier
