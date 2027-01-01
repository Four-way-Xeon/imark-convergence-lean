import IMark.Research.RayEnvelope14
import IMark.Research.RayActual14

/-!
# The largest primitive label bounds the last central zero

The transport theorem locates every sufficiently late exceptional zero
within a fixed error of a smooth multiple of a catalogue label.
Oddness of every label then supplies the eight-step obstruction in
RayEnvelope14. This argument applies to the true initial conditions.
-/

namespace IMark.Long.FirstEvent14.Drift

open OutcomeLoss SparseWaves.RayCode14

variable {S : Nat → Prop} {N r m x y j w k : Nat}

abbrev actual := value 1 4

/-- A convenient linear threshold for the transport estimate. -/
def entry (m : Nat) := 128*gap*m+gap

/-- No true central zero can reach this index if all labels are at most m. -/
def limit (m : Nat) := cut (entry m) 8

theorem limit_eq (m : Nat) : limit m = 150000^8 * ((128*m+2)*gap) := by
  unfold limit cut entry
  congr 1
  unfold gap
  omega

private theorem height (hr : r ≤ m) (hw : w ≤ 7) (hx : entry m ≤ x)
    (e : y+2=3^k*(45*r)) (lo : 3^j*x ≤ 2^w*(y+2)+3^j*radius) :
    j+34 ≤ k := by
  by_cases ok : j+34 ≤ k
  · exact ok
  have cap : 2^w*(y+2) ≤ 3^j*(128*gap*m) := by
    rw [e]
    calc
      _ ≤ 128*(3^(j+34)*(45*m)) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.mul_le_mul_left _ hr)
      _ = _ := by rw [gap_eq,Nat.pow_add]; ac_rfl
  have bound : x ≤ 128*gap*m+radius := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := j) (by decide : 0 < 3))
    rw [Nat.mul_add]
    omega
  unfold entry gap radius at *
  omega

private theorem dyadic (hr : ¬ 2 ∣ r) (hw : w ≤ 7) (q : Nat) :
    ¬ 2^8 ∣ 2^w*(3^q*(gap*r)) := by
  intro d
  have p := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : w+1 ≤ 8)) d
  rw [Nat.pow_succ] at p
  have t := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (n := w) (by decide : 0 < 2))).mp p
  have u := (Nat.Coprime.pow_right q (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left t
  exact hr ((by decide : Nat.Coprime 2 gap).dvd_of_dvd_mul_left u)

theorem locate (h : Catalog S m) (p : Models S Z) : Tube (entry m) := by
  intro x hx hit
  obtain ⟨b,model⟩ := p
  have large : start ≤ x := by unfold entry gap at hx; unfold start; omega
  obtain ⟨y,w,j,hy,_,⟨no,ey⟩,hw,hi,lo⟩ :=
    transport (Or.inl ⟨rfl,rfl⟩) x (b+x) large (by omega) hit
  have source : events S (y+2) := by
    have q := (model y (by omega)).mp ey
    unfold Matching.Ideal at no
    rcases q with ⟨d,_⟩ | ⟨_,e⟩ | ⟨d,_⟩
    · omega
    · exact e
    · omega
  obtain ⟨r,hr,k,e⟩ := source
  have pos : 0 < 3^j := Nat.pow_pos (by decide)
  have small : 2^w ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have l : 3^j*x ≤ 2^w*(y+2)+3^j*radius := by
    rw [Nat.mul_add]
    unfold error radius at *
    omega
  have u : 2^w*(y+2) ≤ 3^j*x+3^j*radius := by
    rw [Nat.mul_add] at hi ⊢
    unfold error radius at *
    omega
  obtain ⟨q,eq⟩ := Nat.exists_eq_add_of_le (height (h.bound r hr) hw hx e l)
  let a := 2^w*(3^q*(gap*r))
  have image : 2^w*(y+2)=3^j*a := by
    rw [e,eq,Nat.pow_add,Nat.pow_add]
    unfold a
    rw [gap_eq]
    ac_rfl
  rw [image,← Nat.mul_add] at l u
  refine ⟨a,?_,⟨Nat.le_of_mul_le_mul_left l pos,Nat.le_of_mul_le_mul_left u pos⟩,
    dyadic (h.odd _ hr) hw q⟩
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ r) _) _

/-- Reverse quantitative implication. A bound on primitive labels
controls the last true losing multiple of five. -/
theorem last (h : Catalog S m) (p : Models S Z) (hx : limit m ≤ x) (hd : 5 ∣ x) :
    ¬ Z x :=
  (locate h p).limit hx hd

/-- Conversely, any bound on the losing multiples of five controls
the labels in the unique representation. -/
theorem primitive_bound (h : Represents S actual)
    (no : ∀ x, N ≤ x → 5 ∣ x → ¬ Z x) : Catalog S (17*(N+200)) := by
  obtain ⟨⟨_,h⟩,p⟩ := h
  obtain ⟨q,w⟩ := (actual_tail N no).classification
  have e := h.identify q p w
  rwa [e]

/-- Each evaluation of the formula can use a bounded search for the
label and the exponent. -/
theorem finite_events (h : Catalog S m) (x : Nat) :
    events S x ↔ ∃ r, r ≤ m ∧ S r ∧ ∃ j, j ≤ x ∧ x=3^j*(45*r) := by
  constructor
  · rintro ⟨r,p,j,e⟩
    have := h.primitive _ p
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    have := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 45*r)
    exact ⟨r,h.bound _ p,p,j,by omega,e⟩
  · rintro ⟨r,_,p,j,_,e⟩
    exact ⟨r,p,j,e⟩

/-- Only this finite interval needs to be compared with one candidate
catalogue. The interval is linear in the largest permitted label. -/
def testStart (m : Nat) := 40000*(limit m+200)

def Check (S : Nat → Prop) (m : Nat) :=
  ∀ x, testStart m ≤ x → x < 3*testStart m →
    (Z x ↔ SparseWaves.Four.hit (events S) x)

theorem finite_test (h : Catalog S m) : Models S Z ↔ Check S m := by
  constructor
  · intro p
    have o : ∀ x, limit m ≤ x → 5 ∣ x → ¬ Z x := fun _ => last h p
    have t := actual_tail (limit m) o
    have e := h.identify t.catalog p t.classification.2
    rw [e]
    exact fun _ hx _ => t.recover hx
  · intro q
    have large : 45*m+4 ≤ testStart m := by
      have b : entry m+gap ≤ limit m :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := 8) (by decide : 0 < 150000))
      unfold entry gap at b
      unfold testStart
      omega
    refine ⟨testStart m,?_⟩
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases early : x < 3*testStart m
      · exact q x hx early
      have a : 4 ≤ x := by omega
      have u := updated a (value_eq 1 4 x)
      have v := h.family.response.law x a
      rw [and_iff_left (h.no_drop (by omega))] at v
      change value 1 4 x = 0 ↔ _
      rw [u,v]
      simp only [SparseWaves.Free]
      unfold Z at ih
      rw [ih (x-1) (by omega) (by omega),ih (x-4) (by omega) (by omega),
        ih (x/2) (by omega) (by omega),ih (x/3) (by omega) (by omega)]

private theorem maximum {P : Nat → Prop} (b : Nat) (lo : ∃ j, P j)
    (bound : ∀ j, P j → j ≤ b) : ∃ j, P j ∧ ∀ i, P i → i ≤ j := by
  induction b with
  | zero =>
    obtain ⟨j,p⟩ := lo
    exact ⟨j,p,fun i q => Nat.le_trans (bound i q) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases p : P (b+1)
    · exact ⟨_,p,bound⟩
    apply ih
    intro i q
    have := bound i q
    have ne : i ≠ b+1 := by intro e; exact p (e ▸ q)
    omega

/-- Both extrema are attained, and their sizes bound each other.
The two-sided estimate is conditional on the representation of the
actual game, including its prescribed initial conditions. -/
theorem extrema (p : Represents S actual) :
    ∃ r x, S r ∧ 5 ∣ x ∧ Z x ∧
      (∀ t, S t → t ≤ r) ∧ (∀ y, 5 ∣ y → Z y → y ≤ x) ∧
      x < limit r ∧ r ≤ 17*(x+201) := by
  obtain ⟨m,c⟩ := p.1
  obtain ⟨r,hr,maxr⟩ := maximum m (actual_nonempty p) c.bound
  have h : Catalog S r := ⟨maxr,c.primitive,c.odd⟩
  have b (x : Nat) (d : 5 ∣ x) (z : Z x) : x < limit r :=
    Nat.lt_of_not_ge fun e => last h p.2 e d z
  have existsCenter : ∃ x, 5 ∣ x ∧ Z x := by
    refine ⟨0,by decide,?_⟩
    unfold Z
    rw [value_eq]
    simp [moves,IMark.moves,divisions,mex_eq_zero_iff]
  obtain ⟨x,⟨d,z⟩,maxx⟩ := maximum (limit r) existsCenter
    (fun y e => Nat.le_of_lt (b y e.1 e.2))
  have o : ∀ y, x+1 ≤ y → 5 ∣ y → ¬ Z y := fun y e a q =>
    Nat.not_lt_of_ge (maxx y ⟨a,q⟩) e
  exact ⟨r,x,hr,d,z,maxr,fun y a q => maxx y ⟨a,q⟩,b _ d z,
    (primitive_bound p o).bound _ hr⟩

/-- Read a candidate label directly from the same finite interval
used for the final comparison. The bound on j makes the definition
a bounded search, even without logarithms. -/
def sampled (m r : Nat) :=
  r ≤ m ∧ ¬ 3 ∣ r ∧ ¬ 2 ∣ r ∧
    ∃ j, j ≤ testStart m+2 ∧ testStart m ≤ 3^j*(45*r)-2 ∧
      3^j*(45*r)-2 < 3*testStart m ∧ Z (3^j*(45*r)-2)

theorem sample_catalog (m : Nat) : Catalog (sampled m) m :=
  ⟨fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2.1⟩

private theorem sample_exists (hr : r ≤ m) (ok : ¬ 3 ∣ r) :
    ∃ j, j ≤ testStart m+2 ∧ testStart m ≤ 3^j*(45*r)-2 ∧
      3^j*(45*r)-2 < 3*testStart m := by
  let A := testStart m
  have d : 5 ∣ A := by unfold A testStart; omega
  have small : 45*r ≤ A := by
    have b : entry m+gap ≤ limit m :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := 8) (by decide : 0 < 150000))
    unfold entry gap at b
    unfold A testStart
    omega
  have find (k : Nat) (q : A+2 ≤ 3^k*(45*r)) :
      ∃ j, j ≤ k ∧ A ≤ 3^j*(45*r)-2 ∧ 3^j*(45*r)-2 < 3*A := by
    induction k with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at q
      omega
    | succ k ih =>
      by_cases prev : A+2 ≤ 3^k*(45*r)
      · obtain ⟨j,a,b,c⟩ := ih prev
        exact ⟨j,by omega,b,c⟩
      have mult : 5 ∣ 3^k*(45*r) := Nat.dvd_mul_left_of_dvd (by omega) _
      refine ⟨k+1,Nat.le_refl _,by omega,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  apply find (A+2)
  have := Nat.lt_pow_self (n := A+2) (by decide : 1 < 3)
  have := Nat.le_mul_of_pos_right (3^(A+2)) (by omega : 0 < 45*r)
  omega

/-- No enumeration of subsets is needed. If some admissible catalogue
with labels at most m represents the game, the sample reads exactly it. -/
theorem read_all (h : Catalog S m) (p : Models S Z) : sampled m = S := by
  have read := (finite_test h).mp p
  funext r
  apply propext
  constructor
  · rintro ⟨_,d,_,j,_,lo,hi,z⟩
    exact (h.read d j).mp ((read _ lo hi).mp z)
  · intro e
    have d := h.primitive _ e
    obtain ⟨j,a,b,c⟩ := sample_exists (h.bound _ e) d
    exact ⟨h.bound _ e,d,h.odd _ e,j,a,b,c,(read _ b c).mpr ((h.read d j).mpr e)⟩

theorem single_test (m : Nat) :
    (∃ S, Catalog S m ∧ Models S Z) ↔ Check (sampled m) m := by
  constructor
  · rintro ⟨S,h,p⟩
    rw [read_all h p]
    exact (finite_test h).mp p
  · intro q
    exact ⟨sampled m,sample_catalog m,(finite_test (sample_catalog m)).mpr q⟩

theorem pointwise_iff :
    Rank.Pointwise 1 4 ↔ ∀ m, ¬ Check (sampled m) m := by
  constructor
  · intro q m h
    obtain ⟨S,c,p⟩ := (single_test m).mpr h
    have u : Represents S actual := ⟨⟨m,c⟩,p⟩
    exact actual_iff.mpr ⟨S,u,actual_nonempty u,fun _ v =>
      (u.same_iff v).mp ⟨0,fun _ _ => Iff.rfl⟩⟩ q
  · intro q
    apply Classical.byContradiction
    intro fail
    obtain ⟨S,⟨⟨m,h⟩,p⟩,_⟩ := actual_iff.mp fail
    exact q m ((single_test m).mp ⟨S,h,p⟩)

end IMark.Long.FirstEvent14.Drift
