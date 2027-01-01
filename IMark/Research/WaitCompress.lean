import IMark.Research.WaitHeight
import IMark.Research.WaitBasic

/-!
# Compression of accepted words

Repeatedly shorten the suffix along the reader graph. A minimal
witness to a first-coordinate and score threshold cannot contain
a loop that keeps the first coordinate unchanged.
-/

namespace IMark.Driven.Joint.Height

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {u v w t : List (Letter b)} {B D : Int}

/-- Shorten only the part following a fixed prefix. -/
theorem shorter (hb : 0<b) (cap : Cap A L B) (u t : List (Letter b))
    (ok : accepts A (u++t)) :
    ∃ r, r.length<A.states.length ∧ accepts A (u++r) ∧ score L (u++t)≤score L (u++r) := by
  by_cases short : t.length<A.states.length
  · exact ⟨t,short,ok,Int.le_refl _⟩
  obtain ⟨v,w,y,e,hw,_,loop⟩ := A.cut (A.run A.initial u) t (by omega)
  have lp : A.run A.initial ((u++v)++w)=A.run A.initial (u++v) := by
    rw [List.append_assoc,A.run_append,A.run_append A.initial u v,loop]
  have h : accepts A (((u++v)++w)++y) := by
    simpa only [e,List.append_assoc] using ok
  obtain ⟨ac,improve⟩ := erase hb cap lp h
  rw [List.append_assoc] at ac
  obtain ⟨r,hr,rc,le⟩ := shorter hb cap u (v++y) ac
  exact ⟨r,hr,rc,Int.le_trans (by simpa only [e,List.append_assoc] using improve) le⟩
termination_by t.length
decreasing_by rw [e];simp only [List.length_append];omega

theorem short (hb : 0<b) (cap : Cap A L B) (ok : accepts A t) :
    ∃ r, r.length<A.states.length ∧ accepts A r ∧ score L t≤score L r := by
  simpa using shorter hb cap [] t (by simpa using ok)

/-- Choose a witness of shortest length subject to a lower threshold
on the first coordinate and score. No canonical encoding is needed. -/
def Minimal (A : Reader b Q) (L : Line) (a : Nat) (D : Int) (w : List (Letter b)) :=
  accepts A w ∧ a≤fst w ∧ D≤score L w ∧
    ∀ z, accepts A z → a≤fst z → D≤score L z → w.length≤z.length

theorem minimize {a : Nat} (h : ∃ w, accepts A w ∧ a≤fst w ∧ D≤score L w) :
    ∃ w, Minimal A L a D w := by
  let P := fun m => ∃ w, accepts A w ∧ a≤fst w ∧ D≤score L w ∧ w.length=m
  have someP : ∃ m, P m := by
    obtain ⟨w,h₁,h₂,h₃⟩ := h
    exact ⟨w.length,w,h₁,h₂,h₃,rfl⟩
  obtain ⟨_,⟨w,h₁,h₂,h₃,rfl⟩,best⟩ := least someP
  exact ⟨w,h₁,h₂,h₃,fun z ok lo high => best _ ⟨z,ok,lo,high,rfl⟩⟩

theorem Minimal.active {a : Nat} (h : Minimal A L a D ((u++v)++t))
    (hb : 0<b) (cap : Cap A L B) (nv : 0<v.length)
    (loop : A.run A.initial (u++v)=A.run A.initial u) : fst u<fst (u++v) := by
  obtain ⟨ok,lo,hi,least⟩ := h
  obtain ⟨ac,e⟩ := erase hb cap loop ok
  by_cases fail : fst (u++v)≤fst u
  · have same := Nat.le_antisymm fail (fst_mono hb u v)
    rw [fst_append (u++v) t,same,← fst_append] at lo
    have len := least _ ac lo (Int.le_trans hi e)
    simp only [List.length_append] at len
    omega
  omega

end IMark.Driven.Joint.Height
