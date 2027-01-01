import IMark.Research.WaitCompute

/-!
# Two exact maximum algorithms for a bounded integer score

The first returns the largest value anywhere. Under a two-sided
promise on the upper limit, the second returns the largest value
occurring arbitrarily far out and a certified cutoff for it.
-/

namespace IMark.Driven.Joint.Height

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {u v w t : List (Letter b)} {B D : Int}

variable {P : Nat → Nat → Prop} {h k m : Nat} {need : Bool}

open DP

private theorem padded (hb : 0<b) (read : A.Reads P)
    (ok : accepts A w) (len : w.length≤k) (lo : Require m need w) (hi : D≤score L w) :
    Possible A L A.initial k m need D := by
  have pow := Nat.pow_le_pow_right hb len
  obtain ⟨t,l,x,y⟩ := pair_fixed hb (fst w) (snd w) k
    (Nat.lt_of_lt_of_le (fst_lt hb w) pow) (Nat.lt_of_lt_of_le (snd_lt hb w) pow)
  refine ⟨t,l,(read _).mpr ?_,?_,?_⟩
  · rw [x,y];exact (read _).mp ok
  · unfold Require; rw [x]; exact lo
  unfold score
  rw [x,y]
  exact hi

private theorem reaches_some {x z : Int} : Reaches (some x) z ↔ z≤x := by
  constructor
  · rintro ⟨y,eq,le⟩
    cases eq
    exact le
  exact fun h => ⟨x,rfl,h⟩

variable [DecidableEq Q]

/-- Global best, with an arbitrary default for an empty language. -/
def peak (A : Reader b Q) (L : Line) :=
  (optimum A L A.states.length 0 false).getD 0

/-- Long-term best in the certified band. -/
def late (A : Reader b Q) (L : Line) (h : Nat) :=
  (optimum A L (3*A.states.length+h) (A.states.length+h) true).getD 0

theorem peak_exact (hb : 0<b) (read : A.Reads P) (cap : Cap A L B)
    (nonempty : ∃ w, accepts A w) :
    Cap A L (peak A L) ∧ ∃ w, accepts A w ∧ w.length<A.states.length ∧
      score L w=peak A L := by
  have eq (z : Int) :
      Reaches (optimum A L A.states.length 0 false) z ↔ ∃ w, accepts A w ∧ z≤score L w := by
    rw [optimum_iff hb]
    constructor
    · rintro ⟨w,_,ok,_,hi⟩
      exact ⟨w,ok,hi⟩
    rintro ⟨w,ok,lo⟩
    obtain ⟨t,len,ac,e⟩ := short hb cap ok
    exact padded hb read ac (by omega) (by simp [Require]) (Int.le_trans lo e)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨z,hz,_⟩ := (eq (score L x)).mpr ⟨_,hx,Int.le_refl _⟩
  rw [hz] at eq
  simp only [reaches_some] at eq
  unfold peak
  rw [hz]
  have all : Cap A L z := fun a ha => (eq _).mpr ⟨a,ha,Int.le_refl _⟩
  obtain ⟨a,ok,hi⟩ := (eq z).mp (Int.le_refl _)
  obtain ⟨t,len,ac,e⟩ := short hb cap ok
  exact ⟨all,_,ac,len,Int.le_antisymm (all _ ac) (Int.le_trans hi e)⟩

theorem late_exact (hb : 1<b) (read : A.Reads P) (cap : Cap A L B)
    (many : Large A L D) (enough : B-D<(b^h:Nat)) :
    D≤late A L h ∧
    (∀ w, accepts A w → threshold A h≤fst w → score L w≤late A L h) ∧
    ∃ d, Circuit.Good A L d ∧ Circuit.mark L d=late A L h := by
  have pos : 0<b := by omega
  let items := optimum A L (3*A.states.length+h) (A.states.length+h) true
  have eq (z : Int) (lo : D≤z) : Reaches items z ↔ Large A L z := by
    unfold items
    rw [optimum_iff pos,← middle_iff (h:=h) hb cap (by omega : B-z<(b^h:Nat))]
    constructor
    · rintro ⟨w,len,ok,large,hi⟩
      exact ⟨w,ok,large rfl,Nat.le_of_eq len,hi⟩
    rintro ⟨w,ok,big,len,hi⟩
    exact padded pos read ok len (fun _ => big) hi
  obtain ⟨z,hz,l⟩ := (eq D (Int.le_refl _)).mpr many
  rw [hz] at eq
  simp only [reaches_some] at eq
  change D≤items.getD 0 ∧ _
  have ze : late A L h=z := by change items.getD 0=z;rw [hz];rfl
  rw [hz,ze]
  have all (w) (ok : accepts A w) (big : threshold A h≤fst w) : score L w≤z := by
    have rare : ¬Large A L (z+1) := fun h => by have := (eq (z+1) (by omega)).mpr h;omega
    have := exclude (h:=h) hb cap (by omega : B-(z+1)<(b^h:Nat)) rare ok big
    omega
  obtain ⟨d,ok,high⟩ := (frequently hb cap z).mp ((eq z l).mp (Int.le_refl _))
  obtain ⟨w,hw,e,_,v⟩ := Circuit.middle pos ok h
  have top := all _ hw e
  exact ⟨l,all,d,ok,by omega⟩

end IMark.Driven.Joint.Height
