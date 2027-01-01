import IMark.Research.WaitCompress

/-!
# A bounded length certificate for the eventual sharp constant

Any late hit has a shortest witness. Its first short cycle must grow
the first coordinate. A strict score loss there would be amplified
by the length of the suffix, violating the threshold. Shortening
that suffix supplies an explicit repeatable certificate.
-/

namespace IMark.Driven.Joint.Height

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {u v w t : List (Letter b)} {B D : Int}

structure Circuit (b : Nat) where
  stem : List (Letter b)
  loop : List (Letter b)
  tail : List (Letter b)

namespace Circuit

variable {d : Circuit b}

def Good (A : Reader b Q) (L : Line) (d : Circuit b) : Prop :=
  0<d.loop.length ∧ (d.stem++d.loop).length≤A.states.length ∧
    d.tail.length<A.states.length ∧
    A.run A.initial (d.stem++d.loop)=A.run A.initial d.stem ∧
    fst d.stem<fst (d.stem++d.loop) ∧ score L (d.stem++d.loop)=score L d.stem ∧
    accepts A (d.stem++d.tail)

instance [DecidableEq Q] (A : Reader b Q) (L : Line) (d : Circuit b) :
    Decidable (Good A L d) := by unfold Good;infer_instance

def path (d : Circuit b) (k : Nat) := d.stem++(copies d.loop k++d.tail)
def mark (L : Line) (d : Circuit b) := score L (d.stem++d.tail)

theorem repeatable (hb : 0<b) (ok : Good A L d) (k : Nat) :
    accepts A (d.path k) ∧ k≤fst (d.path k) ∧ score L (d.path k)=mark L d := by
  obtain ⟨_,_,_,loop,active,e,ac⟩ := ok
  obtain ⟨matchScore,inc⟩ := copies_score hb e active d.tail k
  refine ⟨?_,Nat.le_trans (Nat.le_add_left _ _) inc,matchScore⟩
  unfold accepts path
  rw [A.pump A.initial d.stem d.loop d.tail loop k]
  exact ac

theorem increases (hb : 0<b) (ok : Good A L d) (k : Nat) :
    fst (d.path k)<fst (d.path (k+1)) := by
  unfold path
  conv => rhs;rw [copies,List.append_assoc,← List.append_assoc d.stem]
  exact jump hb ok.2.2.2.2.1

end Circuit

def threshold (A : Reader b Q) (h : Nat) := b^(A.states.length+h)

theorem large_power (hb : 1<b) (n : Nat) : n<b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left (b^n) (show 2≤b by omega)
    rw [Nat.pow_succ]
    omega

/-- One sufficiently late hit forces a short circuit at the same
threshold. The cutoff depends on a known integral upper bound. -/
theorem recover {h : Nat} (hb : 1<b) (cap : Cap A L B)
    (enough : B-D<(b^h:Nat))
    (hit : ∃ w, accepts A w ∧ threshold A h≤fst w ∧ D≤score L w) :
    ∃ d, Circuit.Good A L d ∧ D≤Circuit.mark L d := by
  have pos : 0<b := by omega
  obtain ⟨w,m⟩ := minimize hit
  have lo := m.2.1
  unfold threshold at lo
  have long : A.states.length+h<w.length := by
    by_cases short : w.length≤A.states.length+h
    · have z := Nat.pow_le_pow_right pos short
      have := fst_lt pos w
      omega
    omega
  obtain ⟨u,v,t,rfl,nv,early,loop⟩ := A.cut A.initial w (by omega)
  have active := m.active pos cap nv loop
  obtain ⟨ok,_,high,_⟩ := m
  obtain ⟨ac,imp⟩ := erase pos cap loop ok
  have eq : score L (u++v)=score L u := by
    have e := no_gain pos cap loop ac
    by_cases lt : score L (u++v)<score L u
    · have fall := falls (t:=t) pos lt
      have lim := cap _ ac
      rw [List.length_append (as:=u++v)] at long
      have := Nat.pow_le_pow_right pos (by omega : h≤t.length)
      omega
    omega
  obtain ⟨r,small,a,le⟩ := shorter pos cap u t ac
  exact ⟨⟨u,v,r⟩,⟨nv,early,small,loop,active,eq,a⟩,
    Int.le_trans (Int.le_trans high imp) le⟩

theorem frequently (hb : 1<b) (cap : Cap A L B) (D : Int) :
    Large A L D ↔ ∃ d, Circuit.Good A L d ∧ D≤Circuit.mark L d := by
  constructor
  · have size := large_power hb (B-D).toNat
    exact fun hit => recover (h:=(B-D).toNat) hb cap (by omega) (hit _)
  rintro ⟨d,ok,l⟩ k
  obtain ⟨ac,hi,e⟩ := Circuit.repeatable (by omega) ok k
  exact ⟨_,ac,hi,by rw [e];exact l⟩

end IMark.Driven.Joint.Height
