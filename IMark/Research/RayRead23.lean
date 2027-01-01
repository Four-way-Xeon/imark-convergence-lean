import IMark.Research.RayActual23
import IMark.Research.PulseAfterBound

/-!
# Reading all candidate labels of the second game in a single interval

This interface accepts any bound F m on the last central zero for a
catalogue whose primitive labels are at most m. The same window first
reads a unique candidate and then checks every position of its formula.
-/

namespace IMark.Long.SparseWaves.RayCode23.Read

open Sparse (LastFive)

variable {S : Nat → Prop} {m x N : Nat} {F : Nat → Nat}

abbrev actual := value 2 3
abbrev Z (x : Nat) := actual x = 0

def Bound (F : Nat → Nat) :=
  ∀ m S L, Catalog S m → Models S Z → LastFive 2 3 L → L < F m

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

theorem final_center (p : Represents S actual) : ∃ L, LastFive 2 3 L := by
  obtain ⟨b,q⟩ := p.off
  have ex : ∃ n, 5 ∣ n ∧ Z n := ⟨5,by decide,by decide +kernel⟩
  have cap (n : Nat) (h : 5 ∣ n ∧ Z n) : n ≤ b :=
    Nat.le_of_not_gt (fun e => q n (by omega) h.1 h.2)
  obtain ⟨x,⟨d,z⟩,last⟩ := maximum b ex cap
  exact ⟨x,d,z,fun y lt t hy => Nat.not_lt_of_ge (last y ⟨t,hy⟩) lt⟩

theorem Bound.off (b : Bound F) (h : Catalog S m) (p : Models S Z)
    (hx : F m ≤ x) (d : 5 ∣ x) : ¬ Z x := by
  obtain ⟨L,e⟩ := final_center (S := S) ⟨⟨m,h⟩,p⟩
  have := b m S L h p e
  exact e.2.2 x (by omega) d

theorem Bound.extrema (b : Bound F) (p : Represents S actual) :
    ∃ r L, S r ∧ LastFive 2 3 L ∧ (∀ t, S t → t ≤ r) ∧
      L < F r ∧ r ≤ 210*(L+201) := by
  obtain ⟨m,c⟩ := p.1
  obtain ⟨r,hr,maxr⟩ := maximum m (actual_nonempty p) c.bound
  have h : Catalog S r := ⟨maxr,c.primitive,c.apart⟩
  obtain ⟨L,e⟩ := final_center p
  have a := actual_tail (L+1) (fun x hx d => e.2.2 _ (by omega) d)
  have same := h.identify a.catalog p.2 a.classification.2
  exact ⟨r,L,hr,e,maxr,b _ _ _ h p.2 e,a.catalog.bound _ (same ▸ hr)⟩

/-- Each evaluation of the formula can use a bounded search for the
label and the exponent. -/
theorem finite_events (h : Catalog S m) (x : Nat) :
    events S x ↔ ∃ r, r ≤ m ∧ S r ∧ ∃ j, j ≤ x ∧ x=3^j*(90*r) := by
  constructor
  · rintro ⟨r,p,j,e⟩
    have := h.primitive _ p
    have := Nat.lt_pow_self (n := j) (by decide : 1 < 3)
    have := Nat.le_mul_of_pos_right (3^j) (by omega : 0 < 90*r)
    exact ⟨r,h.bound _ p,p,j,by omega,e⟩
  · rintro ⟨r,_,p,j,_,e⟩
    exact ⟨r,p,j,e⟩

/-- Only this finite interval needs to be compared with one candidate
catalogue. The interval is linear in the largest permitted label. -/
def testStart (F : Nat → Nat) (m : Nat) := 1000000*(F m+200)+90*m+10

def Check (F : Nat → Nat) (S : Nat → Prop) (m : Nat) :=
  ∀ x, testStart F m ≤ x → x < 3*testStart F m →
    (Z x ↔ hit (events S) x)

theorem Bound.finite_test (b : Bound F) (h : Catalog S m) : Models S Z ↔ Check F S m := by
  constructor
  · intro p
    have o : ∀ x, F m ≤ x → 5 ∣ x → ¬ Z x := fun _ => b.off h p
    have t := actual_tail (F m) o
    have e := h.identify t.catalog p t.classification.2
    rw [e]
    exact fun x hx _ => t.recover (by unfold testStart at hx; omega)
  · intro q
    have large : 90*m+10 ≤ testStart F m := by unfold testStart; omega
    refine ⟨testStart F m,?_⟩
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases early : x < 3*testStart F m
      · exact q x hx early
      have a : 3 ≤ x := by omega
      have u := updated a (value_eq 2 3 x)
      have v := h.family.law (n := x) (by omega)
      change value 2 3 x = 0 ↔ _
      rw [u,v]
      simp only [SparseWaves.Free]
      unfold Z actual at ih
      rw [ih (x-2) (by omega) (by omega),ih (x-3) (by omega) (by omega),
        ih (x/2) (by omega) (by omega),ih (x/3) (by omega) (by omega)]

/-- Read a candidate label directly from the same finite interval
used for the final comparison. The bound on j makes the definition
a bounded search, even without logarithms. -/
def sampled (F : Nat → Nat) (m r : Nat) :=
  r ≤ m ∧ ¬ 3 ∣ r ∧
    ∃ j, j ≤ testStart F m+1 ∧ testStart F m ≤ 3^j*(90*r)-1 ∧
      3^j*(90*r)-1 < 3*testStart F m ∧ Z (3^j*(90*r)-1)

def admissible (F : Nat → Nat) (m : Nat) := Catalog (sampled F m) m

theorem admissible_iff (F : Nat → Nat) (m : Nat) :
    admissible F m ↔ ∀ r, r ≤ m → sampled F m r → ¬ sampled F m (2*r) :=
  ⟨fun p r _ => p.apart r,
    fun q => ⟨fun _ v => v.1,fun _ v => v.2.1,fun r v => q r v.1 v⟩⟩

private theorem sample_exists (hr : r ≤ m) (ok : ¬ 3 ∣ r) :
    ∃ j, j ≤ testStart F m+1 ∧ testStart F m ≤ 3^j*(90*r)-1 ∧
      3^j*(90*r)-1 < 3*testStart F m := by
  let A := testStart F m
  have small : 90*r ≤ A := by unfold A testStart; omega
  have find (k : Nat) (q : A+1 ≤ 3^k*(90*r)) :
      ∃ j, j ≤ k ∧ A ≤ 3^j*(90*r)-1 ∧ 3^j*(90*r)-1 < 3*A := by
    induction k with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at q
      omega
    | succ k ih =>
      by_cases prev : A+1 ≤ 3^k*(90*r)
      · obtain ⟨j,a,b,c⟩ := ih prev
        exact ⟨j,by omega,b,c⟩
      refine ⟨k+1,Nat.le_refl _,by omega,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc]
      omega
  apply find (A+1)
  have := Nat.lt_pow_self (n := A+1) (by decide : 1 < 3)
  have := Nat.le_mul_of_pos_right (3^(A+1)) (by omega : 0 < 90*r)
  omega

/-- No enumeration of subsets is needed. If some admissible catalogue
with labels at most m represents the game, the sample reads exactly it. -/
theorem Bound.read_all (b : Bound F) (h : Catalog S m) (p : Models S Z) : sampled F m = S := by
  have read := (b.finite_test h).mp p
  funext r
  apply propext
  constructor
  · rintro ⟨_,d,j,_,lo,hi,z⟩
    exact (h.read d j).mp ((read _ lo hi).mp z)
  · intro e
    have d := h.primitive _ e
    obtain ⟨j,a,b,c⟩ := sample_exists (F := F) (h.bound _ e) d
    exact ⟨h.bound _ e,d,j,a,b,c,(read _ b c).mpr ((h.read d j).mpr e)⟩

/-- The compatibility check is essential here. Two labels differing
by a factor of two cannot belong to the same catalogue. -/
def passes (F : Nat → Nat) (m : Nat) :=
  admissible F m ∧ Check F (sampled F m) m

theorem Bound.single_test (b : Bound F) (m : Nat) :
    (∃ S, Catalog S m ∧ Models S Z) ↔ passes F m := by
  constructor
  · rintro ⟨S,h,p⟩
    unfold passes admissible
    rw [b.read_all h p]
    exact ⟨h,(b.finite_test h).mp p⟩
  · rintro ⟨h,q⟩
    exact ⟨sampled F m,h,(b.finite_test h).mpr q⟩

theorem Bound.pointwise_iff (b : Bound F) :
    Rank.Pointwise 2 3 ↔ ∀ m, ¬ passes F m := by
  constructor
  · intro q m h
    obtain ⟨S,c,p⟩ := (b.single_test m).mpr h
    have u : Represents S actual := ⟨⟨m,c⟩,p⟩
    exact actual_iff.mpr ⟨S,u,actual_nonempty u,fun _ v =>
      (u.same_iff v).mp ⟨0,fun _ _ => Iff.rfl⟩⟩ q
  · intro q
    apply Classical.byContradiction
    intro fail
    obtain ⟨S,⟨⟨m,h⟩,p⟩,_⟩ := actual_iff.mp fail
    exact q m ((b.single_test m).mp ⟨S,h,p⟩)

/-- The permanent pair theorem gives the concrete linear bound. -/
theorem linear : Bound (fun m => 90*m) :=
  fun _ _ _ h p e => Pulse.After.label_bound e ⟨⟨_,h⟩,p⟩ h.bound

theorem extrema (p : Represents S actual) :
    ∃ r L, S r ∧ LastFive 2 3 L ∧ (∀ t, S t → t ≤ r) ∧
      L < 90*r ∧ r ≤ 210*(L+201) := linear.extrema p

theorem single_test (m : Nat) :
    (∃ S, Catalog S m ∧ Models S Z) ↔ passes (fun n => 90*n) m :=
  linear.single_test m

theorem pointwise_iff :
    Rank.Pointwise 2 3 ↔ ∀ m, ¬ passes (fun n => 90*n) m :=
  linear.pointwise_iff

end IMark.Long.SparseWaves.RayCode23.Read
