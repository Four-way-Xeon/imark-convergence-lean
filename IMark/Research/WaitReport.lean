import IMark.Research.WaitFast
import IMark.Research.WaitGeometric

/-!
# A computable envelope for any synchronized function with one-step descent

The output contains two reduced fractions, both optimal constants at
each edge, and explicit cutoffs. A separate proof describes all
attainable rational limits and the geometric families realizing them.
-/

namespace IMark.Driven.Joint

open Height

structure Side where
  p : Nat
  q : Nat
  constants : Maxima
  deriving Repr, DecidableEq

structure Report where
  lower : Side
  upper : Side
  deriving Repr, DecidableEq

variable {b : Nat} {Q : Type} {A : Reader b Q} {F : Nat → Nat}
  {R : Rules} {M : Report}

/-- Both slopes in a report are in lowest terms. The global and
eventual additive constants need not agree. -/
def Side.Valid (s : Side) (b : Nat) (F : Nat → Nat) (hi : Bool) :=
  let L := Slope.edge hi (s.p,s.q)
  0<s.q ∧ Nat.Coprime s.p s.q ∧ s.constants.Valid F L ∧
  Geometric b F hi s.p s.q s.constants.eventual ∧
  ∀ z, Regular b (fun a c => F a=c ∧ value L a c=z)

def Report.Valid (M : Report) (b : Nat) (F : Nat → Nat) :=
  M.lower.Valid b F false ∧ M.upper.Valid b F true ∧
  M.lower.p*M.upper.q≤M.upper.p*M.lower.q ∧
  (∀ t v, LimitRatio F t v ↔
    0<v ∧ M.lower.p*v≤t*M.lower.q ∧ t*M.upper.q≤M.upper.p*v) ∧
  (∀ t v, LimitRatio F t v → ∃ z, Geometric b F true t v z) ∧
  (∀ t v, M.lower.p*v<t*M.lower.q → t*M.upper.q<M.upper.p*v →
    ∃ z : Int, 0≤z ∧ z<(t+v:Nat) ∧ Geometric b F true t v z) ∧
  ((∃ c, ∀ a, F a≤c) ↔ M.upper.p=0)

/-- No dependence on the (usually much larger) enumeration of loops. -/
def side (A : Reader b Q) [DecidableEq Q] (hi : Bool) : Side :=
  let r := Slope.fast A hi
  ⟨r.1,r.2,compute A (Slope.edge hi r) (2*A.states.length+1)⟩

def report (A : Reader b Q) [DecidableEq Q] : Report :=
  ⟨side A false,side A true⟩

theorem side_valid [DecidableEq Q] (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (hi : Bool) : (side A hi).Valid b F hi := by
  obtain ⟨pos,_,_,_,cop⟩ := Slope.fast_spec A hb read hi
  obtain ⟨ok,path⟩ := Slope.fast_exact A hb read hi
  refine ⟨pos,cop,ok,geometric (by omega) path,?_⟩
  exact fun z => Strip.regular ⟨Q,inferInstance,A,read⟩ _ z

theorem report_valid [DecidableEq Q] (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (drop : ∀ a, F a≤F (a+1)+1) : (report A).Valid b F := by
  have l := Slope.fast_lower A hb read
  have h := Slope.fast_upper A hb read
  have auto : Synchronized b F := ⟨_,inferInstance,_,read⟩
  refine ⟨side_valid hb read false,side_valid hb read true,l.le_upper h,interval drop l h,
    fun _ _ lim => rational_ray hb auto drop lim,?_,bounded_iff h⟩
  intro t v lo hi
  obtain ⟨z,nonneg,small,f⟩ := inner_ray hb read drop l h
    (t:=t) (v:=v) lo hi
  exact ⟨z,nonneg,small,geometric (by omega) f⟩

theorem Report.Valid.exact_bound (ok : M.Valid b F) (wait : R.ExactWait F) (c : Nat) :
    R.PaperBound c ↔ M.upper.p=0 ∧ M.upper.constants.anywhere.toNat≤c := by
  rw [wait.bound]
  have cap := ok.2.2.2.2.2.2
  have read (zero : M.upper.p=0) :
      M.upper.constants.anywhere.toNat≤c ↔ ∀ a, F a≤c := by
    obtain ⟨pos,cop,valid,_⟩ := ok.2.1
    have den : M.upper.q=1 := by
      rw [zero] at cop
      simpa [Nat.Coprime] using cop
    have h := (valid.least (c:Int)).1
    simp only [Slope.score_upper,zero,den,Nat.one_mul,Nat.zero_mul,
      Int.natCast_zero,Int.sub_zero,Int.ofNat_le] at h
    exact Iff.trans (by omega : M.upper.constants.anywhere.toNat≤c ↔
      M.upper.constants.anywhere≤(c:Int)) h
  exact ⟨fun h => ⟨cap.mp ⟨_,h⟩,(read (cap.mp ⟨_,h⟩)).mpr h⟩,
    fun h => (read h.1).mp h.2⟩

end IMark.Driven.Joint
