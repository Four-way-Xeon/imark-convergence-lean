import IMark.Research.WaitStripReader
import IMark.Research.WaitConstants
import IMark.Research.WaitInterval

/-!
# A fixed score on a geometric family at every intermediate rate

The strip reader keeps both inequalities at once. A bounded signed
score on this new language has a repeatable circuit, even when it
is unbounded on the original graph.
-/

namespace IMark.Driven.Joint

open Height

variable {b : Nat} {Q : Type} {A : Reader b Q}
  {L : Line} {F : Nat → Nat} {B D : Int}

theorem strip_ray (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (hits : ∀ N, ∃ a, N≤a ∧ D≤value L a (F a) ∧ value L a (F a)≤B) :
    ∃ z, D≤z ∧ z≤B ∧ OnLine b F L z := by
  let h := Strip.mass L + D.natAbs+B.natAbs
  let f := fun e : Int => decide (D≤e ∧ e≤B)
  let M := Strip.reader A L h f
  have eq (w) : accepts M w ↔ F (fst w)=snd w ∧ D≤score L w ∧ score L w≤B := by
    have e := Strip.reads read (by unfold h;omega : Strip.mass L≤h) f w
    unfold accepts M
    rw [e]
    simp only [score,f,decide_eq_true_eq]
    refine ⟨fun g => ⟨g.1,g.2.2⟩,fun g => ⟨g.1,?_,g.2⟩⟩
    unfold h
    omega
  have cap : Cap M L B := fun w hw => ((eq w).mp hw).2.2
  have many : Large M L D := by
    intro N
    obtain ⟨a,lo,l,r⟩ := hits N
    obtain ⟨w,x,y⟩ := pair_word hb a (F a)
    have s : score L w=value L a (F a) := by unfold score;rw [x,y]
    exact ⟨w,(eq _).mpr ⟨by rw [x,y],by omega,by omega⟩,by omega,by omega⟩
  obtain ⟨d,ok,lo⟩ := (frequently hb cap D).mp many
  have pos : 0<b := by omega
  obtain ⟨ac,_,z⟩ := Circuit.repeatable pos ok 0
  refine ⟨_,lo,by rw [← z];exact cap _ ac,d,ok.1,Circuit.increases pos ok,?_⟩
  intro k
  obtain ⟨hit,_,e⟩ := Circuit.repeatable pos ok k
  exact ⟨((eq _).mp hit).1,e⟩

variable {p q r s t v m n : Nat}

theorem inner_ray (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (drop : ∀ a, F a≤F (a+1)+1)
    (low : Lower F p q m) (high : Upper F r s n)
    (left : p*v<t*q) (right : t*s<r*v) :
    ∃ z : Int, 0≤z ∧ z<(t+v:Nat) ∧ OnLine b F (Slope.edge true (t,v)) z := by
  have hits (N : Nat) : ∃ a, N≤a ∧ 0≤value (Slope.edge true (t,v)) a (F a) ∧
      value (Slope.edge true (t,v)) a (F a)≤((t+v:Nat):Int)-1 := by
    obtain ⟨a,ha,l,r⟩ := between drop low high left right N
    refine ⟨_,ha,?_⟩
    rw [Slope.score_upper]
    omega
  obtain ⟨z,l,u,onLine⟩ := strip_ray hb read hits
  exact ⟨z,l,by omega,onLine⟩

theorem closed_ray (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (drop : ∀ a, F a≤F (a+1)+1)
    (low : Lower F p q m) (high : Upper F r s n)
    (left : p*v≤t*q) (right : t*s≤r*v) :
    ∃ z : Int, z.natAbs≤t+v+v*m+v*n ∧ OnLine b F (Slope.edge true (t,v)) z := by
  let C := t+v+v*m+v*n
  have hits (N : Nat) : ∃ a, N≤a ∧ -(C:Int)≤value (Slope.edge true (t,v)) a (F a) ∧
      value (Slope.edge true (t,v)) a (F a)≤(C:Int) := by
    obtain ⟨a,ha,l,r⟩ := interval_hits drop low high left right N
    refine ⟨_,ha,?_⟩
    rw [Slope.score_upper]
    unfold C
    omega
  obtain ⟨z,l,u,onLine⟩ := strip_ray hb read hits
  exact ⟨z,by unfold C at *;omega,onLine⟩

end IMark.Driven.Joint
