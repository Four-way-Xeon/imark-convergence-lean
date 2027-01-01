import IMark.Research.RayExitLayers

/-!
# A nonsequential finite test using only the band P/3 < y ≤ P

All positions are queried independently. The first alert, when
there is one, identifies the next intrinsic exception exactly.
Later alerts need not be correct after that first return.
-/

namespace IMark.Long.Rank.Phase14.Exit

instance (P x : Nat) : Decidable (Probe P x) := by unfold Probe; infer_instance

variable {P N x : Nat} {t : Tape}

def clip (P : Nat) (t : Tape) : Tape :=
  fun y => if P < 3*y ∧ y ≤ P then t y else false

/-- One unmasked move check after five masked layers. -/
def alert (P : Nat) (t : Tape) (x : Nat) : Bool :=
  decide (P < x ∧ x ≤ 4*P+20 ∧ Probe P x ∧ Mask x ∧
    allowed (layer P (clip P t) 5) x = true)

def scan (P : Nat) (t : Tape) : Bool :=
  decide (10 ≤ P) && (List.range (3*P+20)).all fun i => !(alert P t (P+1+i))

def finalTest (P : Nat) (t : Tape) : Bool :=
  decide (P%10=7 ∨ P%30=28) && clip P t P && scan P t

theorem Band.clip (pre : Band P t) : Band P (Exit.clip P t) := by
  intro i lo hi
  simpa only [Exit.clip,ite_eq_left (And.intro lo hi)] using pre i lo hi

theorem Gap.alert_iff (h : Gap P x) (pre : Band P t) (size : 10 ≤ P) (lo : P < x) :
    alert P t x = true ↔ Bad x := by
  rw [alert,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hi,_,m,z⟩
    exact ⟨(h.forecast pre.clip (by omega) lo (by omega)).mp z,m⟩
  intro b
  obtain ⟨hi,q⟩ := first_probe b lo h
  exact ⟨lo,hi,q,b.2,(h.forecast pre.clip (by omega) lo (by omega)).mpr b.1⟩

theorem silent_iff (pre : Band P t) (size : 10 ≤ P) :
    (∀ y, y < N → alert P t y ≠ true) ↔ Gap P N := by
  constructor
  · intro none y
    induction y using Nat.strongRecOn with
    | ind y ih =>
      intro lo hi b
      have gap : Gap P y := fun z l u => ih _ u l (by omega)
      exact none y hi ((gap.alert_iff pre size lo).mpr b)
  intro h y hi a
  have lo := (of_decide_eq_true a).1
  have gap : Gap P y := fun z l u => h z l (by omega)
  exact h y lo hi ((gap.alert_iff pre size lo).mp a)

theorem first_alert (pre : Band P t) (size : 10 ≤ P) :
    (alert P t x = true ∧ ∀ y, y < x → alert P t y ≠ true) ↔
    (P < x ∧ Bad x ∧ Gap P x) := by
  rw [silent_iff pre size]
  constructor
  · rintro ⟨a,h⟩
    have lo := (of_decide_eq_true a).1
    exact ⟨lo,(h.alert_iff pre size lo).mp a,h⟩
  rintro ⟨lo,b,h⟩
  exact ⟨(h.alert_iff pre size lo).mpr b,h⟩

/-- An interval test for an infinite statement. The input tape is
only assumed correct on the indicated band, even for the converse. -/
theorem scan_iff (pre : Band P t) : scan P t = true ↔ Clear P := by
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨size,none⟩
    have gap : Gap P (4*P+21) := by
      apply (silent_iff pre size).mp
      intro y hi a
      have lo := (of_decide_eq_true a).1
      have no := none (y-(P+1)) (by omega)
      rw [show P+1+(y-(P+1))=y by omega,a] at no
      contradiction
    exact interval_test.mpr (fun x l u => gap _ l (by omega))
  intro h
  have size : 10 ≤ P := by
    apply Nat.le_of_not_gt
    intro lt
    exact h _ (by omega : P < 2250025) ⟨SparseWaves.Sample.first_value,.inl (by decide)⟩
  refine ⟨size,?_⟩
  intro i hi
  have gap : Gap P (P+1+i) := fun y l _ => h y l
  rw [←Bool.not_eq_true,gap.alert_iff pre size (by omega)]
  exact h _ (by omega)

theorem finalTest_iff (pre : Band P t) : finalTest P t = true ↔ Last P := by
  rw [finalTest,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,scan_iff pre]
  constructor
  · rintro ⟨⟨r,z⟩,h⟩
    exact ⟨⟨(pre.clip P (by omega) (by omega)).mp z,by omega⟩,h⟩
  intro h
  have size := h.large
  exact ⟨⟨h.shape,(pre.clip _ (by omega) (by omega)).mpr h.hit.1⟩,h.clear⟩

end IMark.Long.Rank.Phase14.Exit
