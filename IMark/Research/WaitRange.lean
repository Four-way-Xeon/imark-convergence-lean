import IMark.Research.WaitCircuit

/-!
# Finite windows capturing all extremal constants

For an n-state reader the global optimum has a word of length below n.
For every threshold D with B-D < b^h, infinitely many first coordinates
reach D precisely when some word of length at most 3n+h reaches D with
first coordinate at least b^(n+h).
-/

namespace IMark.Driven.Joint.Height

variable {b : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {u v w t : List (Letter b)} {B D : Int}

private theorem length_copies (v : List (Letter b)) (k : Nat) :
    (copies v k).length=k*v.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

/-- A circuit reaches the lower cutoff with a total length bounded by
3n+h. Only the suffix following the first loop must cover n+h digits. -/
theorem Circuit.middle {d : Circuit b} (hb : 0<b) (ok : Circuit.Good A L d)
    (h : Nat) :
    ∃ w, accepts A w ∧ threshold A h≤fst w ∧ w.length≤3*A.states.length+h ∧
      score L w=Circuit.mark L d := by
  have ⟨nv,short,small,_,active,_⟩ := ok
  let m := A.states.length+h-d.tail.length
  let k := m/d.loop.length+1
  have x := Nat.mod_lt m nv
  have y := Nat.div_add_mod m d.loop.length
  have len : m≤k*d.loop.length ∧ k*d.loop.length≤m+d.loop.length := by
    unfold k
    rw [Nat.succ_mul,Nat.mul_comm (m/d.loop.length)]
    omega
  obtain ⟨acc,_,eq⟩ := Circuit.repeatable hb ok (k+1)
  refine ⟨_,acc,?_,?_,eq⟩
  · rw [Circuit.path,copies,List.append_assoc,← List.append_assoc d.stem,fst_append]
    have size : A.states.length+h≤(copies d.loop k++d.tail).length := by
      rw [List.length_append,length_copies]
      unfold m at *
      omega
    apply Nat.le_trans (Nat.pow_le_pow_right hb size)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<fst (d.stem++d.loop)))
      (Nat.le_add_right _ _)
  rw [Circuit.path,copies,List.length_append,List.length_append,List.length_append,
    length_copies]
  rw [List.length_append] at short
  unfold m at *
  omega

def Middle (A : Reader b Q) (L : Line) (h : Nat) (D : Int) :=
  ∃ w, accepts A w ∧ threshold A h≤fst w ∧ w.length≤3*A.states.length+h ∧ D≤score L w

/-- The test uses a single finite band. No test on an arbitrary
continuation of a circuit is required. -/
theorem middle_iff {h : Nat} (hb : 1<b) (cap : Cap A L B)
    (enough : B-D<(b^h:Nat)) :
    Middle A L h D ↔ Large A L D := by
  rw [frequently hb cap]
  constructor
  · rintro ⟨w,ok,hi,_,e⟩
    exact recover hb cap enough ⟨_,ok,hi,e⟩
  rintro ⟨d,ok,l⟩
  obtain ⟨w,ac,high,bound,e⟩ := Circuit.middle (by omega) ok h
  exact ⟨_,ac,high,bound,by omega⟩

/-- The certified cutoff already excludes every larger value that
does not recur. -/
theorem exclude {h : Nat} (hb : 1<b) (cap : Cap A L B)
    (enough : B-D<(b^h:Nat)) (rare : ¬ Large A L D) (ok : accepts A w)
    (late : threshold A h≤fst w) : score L w<D := by
  apply Int.lt_of_not_ge
  intro le
  exact rare ((frequently hb cap D).mpr (recover hb cap enough ⟨_,ok,late,le⟩))

/-- An accepted linear relation with no ceiling cannot be handled by
this finite truncation. The upper hypothesis below is essential. -/
theorem global_iff (hb : 0<b) (cap : Cap A L B) (D : Int) :
    Cap A L D ↔ ∀ w, w.length≤A.states.length → accepts A w → score L w≤D := by
  refine ⟨fun all w _ => all w,?_⟩
  intro small w ok
  obtain ⟨r,len,ac,le⟩ := short hb cap ok
  exact Int.le_trans le (small _ (by omega) ac)

end IMark.Driven.Joint.Height
