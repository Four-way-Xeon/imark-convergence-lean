import IMark.Research.WaitStrip

/-!
# Recognizing linear equalities along an automatic relation

A single product with the bounded register records any desired finite
score test. Overflow can be rejected even before the word ends.
-/

namespace IMark.Driven.Joint.Height.Strip

variable {b h : Nat} {Q : Type} {A : Reader b Q} {L : Line}
  {z : Int} {f : Int → Bool} {P : Nat → Nat → Prop}

def codes (h : Nat) : List (Slot h) := none::(List.finRange (2*h+1)).map some

theorem all_codes (y : Slot h) : y ∈ codes h := by
  cases y with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_finRange x,rfl⟩)

def check (h : Nat) (f : Int → Bool) : Slot h → Bool
  | none => false
  | some s => f (recoverInt h s)

theorem test (h : Nat) (f : Int → Bool) (z : Int) :
    check h f (record h z)=true ↔ z.natAbs≤h ∧ f z=true := by
  by_cases small : z.natAbs≤h
  · cases e : record h z with
    | none => simp [record,small] at e
    | some s => rw [check,(decode e).2,and_iff_right small]
  simp [record,small,check]

def reader (A : Reader b Q) (L : Line) (h : Nat) (f : Int → Bool) :
    Reader b (Q × Slot h) where
  initial := (A.initial,record h 0)
  step := fun x d => (A.step x.1 d,advance L x.2 d)
  accept := fun x => A.accept x.1 && check h f x.2
  states := A.states.flatMap fun q => (codes h).map fun z => (q,z)
  complete := fun x => List.mem_flatMap.mpr
    ⟨_,A.complete x.1,List.mem_map.mpr ⟨_,all_codes x.2,rfl⟩⟩

private theorem after (A : Reader b Q) (f : Int → Bool) (enough : mass L≤h)
    (u t : List (Letter b)) :
    (reader A L h f).run (A.run A.initial u,record h (score L u)) t =
      (A.run A.initial (u++t),record h (score L (u++t))) := by
  induction t generalizing u with
  | nil => rw [List.append_nil];rfl
  | cons d t ih =>
    have e := ih (u++[d])
    rw [← advance_score (u:=u) d enough,List.append_assoc] at e
    rw [Reader.run_append A A.initial u [d]] at e
    exact e

theorem reads (read : A.Reads P) (enough : mass L≤h) (f : Int → Bool) :
    (reader A L h f).Reads (fun a c =>
      P a c ∧ (value L a c).natAbs≤h ∧ f (value L a c)=true) := by
  intro w
  have eq : (reader A L h f).run (reader A L h f).initial w =
      (A.run A.initial w,record h (score L w)) := by
    have e := after A f enough [] w
    simp only [List.nil_append,show score L ([] : List (Letter b))=0 by
      simp [score,value,fst,snd,number]] at e
    exact e
  rw [eq]
  change (A.accept (A.run A.initial w) && check h f (record h (score L w)))=true ↔ _
  rw [Bool.and_eq_true,read w,test]
  rfl

/-- Each prescribed offset has a regular set of attaining pairs. -/
theorem regular (reg : Regular b P) (L : Line) (z : Int) :
    Regular b (fun a c => P a c ∧ value L a c=z) := by
  obtain ⟨Q,inst,A,read⟩ := reg
  letI : DecidableEq Q := inst
  let h := mass L+z.natAbs
  have e := reads read (by unfold h;omega : mass L≤h) (fun y => decide (y=z))
  refine ⟨_,inferInstance,reader A L h (fun y => decide (y=z)),?_⟩
  intro w
  rw [e w]
  simp only [decide_eq_true_eq]
  refine ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,?_,p.2⟩⟩
  rw [p.2]
  exact Nat.le_add_left _ _

end IMark.Driven.Joint.Height.Strip
