import IMark.Research.FloorBridge
import IMark.Research.FloorSeparation

/-!
# Interpreting the prediction clauses

Assume that a trajectory fails a weighted comparison, or that equality
does not carry the proposed history. The assignment below uses the true
zero bits, the given trajectory, and the indicated tables. Its restriction
to the original game cells is handled by FloorBridge.
-/

namespace IMark.Long.Floor.Monitor

open Density Tracks Rank.Transfer.Check
open Diagram (bit ge state)

structure Failure (m : Monitor) where
  valid : m.Valid
  base : Nat
  aligned : 72 ∣ base
  prior : Nat
  p : Nat → Nat
  before : prior ≤ base
  runs : Follows m.game.u m.game.v prior p
  a : Nat
  f : Nat → Nat
  early : a+m.game.v ≤ base+144
  follows : Follows m.game.u m.game.v a f
  initial : Encodes m.game.v (m.seed.rating m.game p) f (base+144)
  fails : ¬ Sends m.game.v p
    (weighted (m.game.rating p) (m.grade.rating m.game p)) (m.seed.rating m.game p) f (base+144)

namespace Failure

variable {m : Monitor} (x : Failure m) {d i e n r j z k t : Nat}

abbrev N := x.base+144

def nextBit (k : Nat) : Bool := (m.seed.rating m.game x.p (x.N+72)).testBit k

def wrong (k : Nat) : Bool := decide (x.f (x.N+72-1-k) = 0) != x.nextBit k

def Low : Prop :=
  5*zeros x.p x.N 72+(m.game.rating x.p) (x.N+72) < 108+(m.game.rating x.p) x.N

open Classical in
noncomputable def extra (t : Nat) : Bool :=
  if t < 48 then decide (m.grade.rating m.game x.p (x.N+72*((t-32)/4)) = (t-32)%4)
  else if t < 128 then decide (x.f (x.N-4+(t-48)) = 0)
  else if t < 132 then x.nextBit (t-128)
  else if t < 136 then x.wrong (t-132)
  else if t = 136 then decide (Agree m.game.v x.p x.f (x.N+72))
  else decide x.Low

noncomputable def old : Diagram.Witness m.game :=
  ⟨x.valid.game,x.base,x.aligned,x.prior,x.p,x.before,x.runs,x.extra⟩

include x in
private theorem bounds : 0 < m.game.u ∧ m.game.u < m.game.v ∧ m.game.v ≤ 4 := by
  have h := x.valid.game.row
  unfold Density.Row at h
  omega

private theorem at_level (he : e < 2) (hz : z < 4) :
    x.old.env (level e z) = decide (m.grade.rating m.game x.p (x.N+72*e) = z) := by
  rw [level,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_left (by omega),show (32+4*e+z-32)/4=e by omega,
    show (32+4*e+z-32)%4=z by omega]

private theorem at_alt (hi : i < 76) :
    x.old.env (alt i) = decide (x.f (x.N-4+i) = 0) := by
  rw [alt,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_right (by omega),ite_eq_left (by omega),show 48+i-48=i by omega]

private theorem at_final (hk : k < 4) :
    x.old.env (final k) = x.nextBit k := by
  rw [final,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show 128+k-128=k by omega]

private theorem at_err (hk : k < 4) :
    x.old.env (err k) = x.wrong k := by
  rw [err,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),show 132+k-132=k by omega]

private theorem at_equal :
    x.old.env equal = true ↔ Agree m.game.v x.p x.f (x.N+72) := by
  rw [equal,x.old.at_extra (by decide) (by decide)]
  change x.extra 136 = true ↔ _
  simp only [extra,show ¬136 < 48 by decide,show ¬136 < 128 by decide,
    show ¬136 < 132 by decide,show ¬136 < 136 by decide,ite_false,ite_true,decide_eq_true_eq]

private theorem at_low : x.old.env low = true ↔ x.Low := by
  rw [low,x.old.at_extra (by decide) (by decide)]
  change x.extra 137 = true ↔ _
  simp only [extra,show ¬137 < 48 by decide,show ¬137 < 128 by decide,
    show ¬137 < 132 by decide,show ¬137 < 136 by decide,show ¬137 = 136 by decide,
    ite_false,decide_eq_true_eq]

private theorem probe_ok (l : Lookup) (hl : l.Valid m.game) (he : e < 2) (hi : i < l.width) :
    x.old.env (l.query e i) = l.scan m.game x.p (x.base+144+72*e) i := by
  have hh : m.game.Active (l.den i) ∧ l.dist i ≤ (144+72*e)/l.den i ∧
      (144+72*e)/l.den i < 256 := hl ⟨e,he⟩ ⟨i,hi⟩
  obtain ⟨hd,hl,hr⟩ := hh
  have hp := Nat.pos_of_dvd_of_pos hd.2.1 (by decide)
  obtain ⟨a,ha⟩ := Nat.dvd_trans hd.2.1 x.aligned
  rw [Lookup.query,x.old.at_bit hd (by omega),Lookup.scan,Diagram.Witness.heap,
    show x.old.base = x.base from rfl,show x.old.topRow = x.p from rfl,ha,Nat.mul_div_cancel_left _ hp,
    Nat.add_assoc (l.den i*a),Nat.add_comm (l.den i*a),
    Nat.add_mul_div_left _ _ hp,
    show a+((144+72*e)/l.den i-l.dist i) =
      (144+72*e)/l.den i+a-l.dist i by omega]

private theorem decode (l : Lookup) (hl : l.Valid m.game) (he : e < 2) (hi : i ≤ l.width) (h : ¬ Holds x.old.env (l.differs e z i)) :
    pack (l.scan m.game x.p (x.base+144+72*e)) i = z % 2^i := by
  induction i with
  | zero => simp [pack,Nat.mod_one]
  | succ i ih =>
    rw [Lookup.differs,holds_union,not_or] at h
    rw [pack,ih (by omega) h.1,Nat.pow_succ,Nat.mod_mul]
    have h' := h.2
    rw [Nat.testBit_eq_decide_div_mod_eq] at h'
    split at h'
    · rename_i hs
      rw [holds_neg,x.probe_ok l hl he (by omega),Bool.not_eq_false] at h'
      rw [decide_eq_true_eq] at hs
      rw [h',hs,ite_eq_left rfl,Nat.mul_one]
    rename_i hs
    rw [holds_pos,x.probe_ok l hl he (by omega),Bool.not_eq_true] at h'
    have hh : z/2^i%2 = 0 := by rw [decide_eq_true_eq] at hs;omega
    rw [h',hh,ite_eq_right (by decide : ¬ false = true),Nat.mul_zero]

private theorem read_table (l : Lookup) (hl : l.Valid m.game) (he : e < 2)
    (hz : z < 2^l.width) (hf : ¬ Holds x.old.env (l.differs e z l.width)) :
    l.rating m.game x.p (x.N+72*e) = l.table z := by
  rw [Lookup.rating,x.decode l hl he (Nat.le_refl _) hf,Nat.mod_eq_of_lt hz]

private theorem otherwise {P Q : Prop} (h : ¬P → Q) : P ∨ Q :=
  (Classical.em P).elim Or.inl fun e => .inr (h e)

private theorem record_ok (he : e < 2) (hz : z < 2^m.grade.width) :
    Holds x.old.env (m.record e z) := by
  rw [record,holds_union,holds_pos,x.at_level he (x.valid.small z),decide_eq_true_eq]
  exact otherwise (x.read_table _ x.valid.grade he hz)

private theorem seed_ok (he : e < 2) (hz : z < 2^m.seed.width) (hk : k < m.game.v) :
    Holds x.old.env (m.initial e z k) := by
  unfold Monitor.initial
  rw [holds_union]
  apply otherwise
  intro h
  have hs := x.read_table _ x.valid.seed he hz h
  have := x.bounds
  have ht : x.old.env (if e = 0 then alt (3-k) else final k) =
      (m.seed.table z).testBit k := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl|rfl
    · rw [Nat.mul_zero,Nat.add_zero] at hs
      rw [ite_eq_left rfl,x.at_alt (by omega),
        show x.N-4+(3-k) = x.N-1-k by unfold N;omega,←hs]
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      exact x.initial k hk
    rw [Nat.mul_one] at hs
    rw [ite_eq_right (by decide : ¬ (1 : Nat) = 0),x.at_final (by omega),nextBit,hs]
  split
  · rename_i h
    rw [holds_pos,ht,h]
  rename_i h
  rw [holds_neg,ht]
  rwa [← Bool.not_eq_true]

private theorem at_half (ht : t < 72) :
    x.old.env (bit 2 (72+t/2)) = decide (value m.game.u m.game.v ((x.N+t)/2) = 0) := by
  rw [x.old.at_bit x.valid.half (by omega),Diagram.Witness.heap,show x.old.base=x.base from rfl,readRow,ite_eq_right (by decide)]
  have := x.aligned
  rw [show x.base/2+(72+t/2)=(x.N+t)/2 by unfold N;omega]

private theorem at_third (ht : t < 72) :
    x.old.env (bit 3 (48+t/3)) = decide (value m.game.u m.game.v ((x.N+t)/3) = 0) := by
  rw [x.old.at_bit x.valid.third (by omega),Diagram.Witness.heap,show x.old.base=x.base from rfl,readRow,ite_eq_right (by decide)]
  have := x.aligned
  rw [show x.base/3+(48+t/3)=(x.N+t)/3 by unfold N;omega]

private theorem gate (hd : d = 2 ∨ d = 3) (hz : d ∣ t)
    (hp : x.f (x.N+t) = 0) : value m.game.u m.game.v ((x.N+t)/d) ≠ 0 := by
  have := x.early
  have hm : 0 < x.N+t := by unfold N;omega
  have h := ((zero_iff x.follows (m := x.N+t) (by unfold N;omega)).mp hp).2.2
  intro he
  have := x.aligned
  have hh : d ∣ x.N+t := by unfold N;rcases hd with rfl|rfl <;> omega
  exact h (List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨d,by simp [hd],by omega,hm,hh,rfl⟩,he⟩)

private theorem play_ok (t j : Nat) : Holds x.old.env (m.play t j) := by
  unfold Monitor.play
  split
  · rename_i ht
    have := x.bounds
    have := x.early
    have := x.aligned
    have hh := zero_iff x.follows (m := x.N+t) (by unfold N;omega)
    have out := x.at_alt (show 4+t < 76 by omega)
    have left := x.at_alt (show 4+t-m.game.u < 76 by omega)
    have right := x.at_alt (show 4+t-m.game.v < 76 by omega)
    rw [show x.N-4+(4+t)=x.N+t by unfold N;omega] at out
    rw [show x.N-4+(4+t-m.game.u)=x.N+t-m.game.u by unfold N;omega] at left
    rw [show x.N-4+(4+t-m.game.v)=x.N+t-m.game.v by unfold N;omega] at right
    split
    · simp only [holds_union,holds_pos,out,left,right,decide_eq_true_eq]
      by_cases hp : x.f (x.N+t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : x.f (x.N+t-m.game.u) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : x.f (x.N+t-m.game.v) = 0
      · exact .inl (.inl (.inr hv))
      have he : 0 ∈ divValues m.game.u m.game.v (x.N+t) := by
        exact Classical.byContradiction fun e => hp (hh.mpr ⟨hv,hu,e⟩)
      rcases gate_cases he with ⟨hd,hz⟩|⟨hd,hz⟩
      · left;right
        rwa [ite_eq_left (by unfold N at hd;omega : 2 ∣ t),holds_pos,x.at_half ht,decide_eq_true_eq]
      right
      rwa [ite_eq_left (by unfold N at hd;omega : 3 ∣ t),holds_pos,x.at_third ht,decide_eq_true_eq]
    split
    · rw [holds_union,holds_neg,holds_neg,out,left,decide_eq_false_iff_not,decide_eq_false_iff_not]
      exact otherwise (fun hp => (hh.mp (Classical.byContradiction hp)).2.1)
    split
    · rw [holds_union,holds_neg,holds_neg,out,right,decide_eq_false_iff_not,decide_eq_false_iff_not]
      exact otherwise (fun hp => (hh.mp (Classical.byContradiction hp)).1)
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,out,x.at_half ht,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      exact otherwise (fun hp => x.gate (.inl rfl) h.2 (Classical.byContradiction hp))
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,out,x.at_third ht,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      exact otherwise (fun hp => x.gate (.inr rfl) h.2 (Classical.byContradiction hp))
    exact holds_top
  exact holds_top

private theorem upper :
    20*zeros x.p x.N 72 + weighted (m.game.rating x.p) (m.grade.rating m.game x.p) (x.N+72) ≤
      432 + weighted (m.game.rating x.p) (m.grade.rating m.game x.p) x.N := by
  apply Nat.le_of_not_gt
  intro ht
  exact x.fails ⟨Nat.le_of_lt ht,fun e => False.elim (Nat.ne_of_lt ht e)⟩

private theorem focus_ok {b : Nat} (hi : i < 10) (hb : b < 10) :
    Holds x.old.env (focus i b) := by
  rw [focus,holds_union,holds_union,holds_neg,holds_neg,holds_neg,
    x.old.at_state (by decide) hi,x.old.at_state (by decide) hb,x.old.at_ge (by omega),
    decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_false_iff_not]
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show x.old.base = x.base from rfl,show x.old.topRow = x.p from rfl]
  have hg : m.grade.rating m.game x.p x.N < 4 := x.valid.small _
  have hu := x.upper
  unfold weighted N at *
  omega

private theorem strict_ok {b : Nat} (hi : i < 10) (hb : b < 10) :
    Holds x.old.env (strict i b) := by
  rw [strict,holds_union,holds_union,holds_union,holds_neg,holds_neg,holds_neg,holds_neg,
    x.old.at_state (by decide) hi,x.old.at_state (by decide) hb,x.old.at_ge (by omega),
    decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_false_iff_not]
  by_cases he : x.Low
  · simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,show x.old.base = x.base from rfl,show x.old.topRow = x.p from rfl]
    unfold Low N at he
    omega
  exact .inl (.inl (.inl (by rwa [← Bool.not_eq_true,x.at_low])))

private theorem reported (hk : k < i) (hi : i ≤ 4) (hh : x.wrong k = true) :
    Holds x.old.env (anyError i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [anyError,holds_union,holds_pos,x.at_err (by omega)]
    by_cases e : k = i
    · exact .inr (by rwa [← e])
    exact .inl (ih (by omega) (by omega))

private theorem no_error (he : ¬ Holds x.old.env (anyError m.game.v)) :
    Encodes m.game.v (m.seed.rating m.game x.p) x.f (x.N+72) := by
  intro k hk
  have h : ¬ x.wrong k = true := fun ht => he (x.reported hk x.bounds.2.2 ht)
  have e : decide (x.f (x.N+72-1-k) = 0) = x.nextBit k := by
    apply Classical.byContradiction
    exact fun e => h (by rw [wrong,bne_iff_ne]; exact e)
  rw [Bool.eq_iff_iff,decide_eq_true_eq] at e
  exact e

private theorem test_ok {b : Nat} (hi : i < 4) (hb : b < 4) :
    Holds x.old.env (m.test i b) := by
  unfold test
  split
  · rename_i h
    rw [holds_union,holds_union,holds_union,holds_neg,holds_neg,holds_pos,x.at_low,
      x.at_level (by decide) hi,x.at_level (by decide) hb,
      decide_eq_false_iff_not,decide_eq_false_iff_not,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    apply otherwise
    rw [not_or,not_or]
    rintro ⟨⟨hs₀,ht₀⟩,hl⟩
    have hs := Classical.byContradiction hs₀
    have ht := Classical.byContradiction ht₀
    have hu := x.upper
    unfold Low at hl
    unfold weighted at hu
    have he : i = b := by omega
    rw [ite_eq_left he,holds_union,holds_pos,x.at_equal]
    apply Classical.byContradiction
    intro bad
    refine x.fails ⟨?_,fun _ => ⟨x.no_error (fun h => bad (.inr h)),fun h => bad (.inl h)⟩⟩
    unfold N at *
    unfold weighted
    omega
  exact holds_top

private theorem at_truth (hk : k < 4) :
    x.old.env (bit 1 (215-k)) = decide (x.p (x.N+72-1-k) = 0) := by
  rw [x.old.at_bit (⟨by decide,by decide,.inl rfl⟩ : m.game.Active 1) (by omega),
    Diagram.Witness.heap,show x.old.base=x.base from rfl,Nat.div_one,
    show x.base+(215-k)=x.N+72-1-k by unfold N;omega,readRow,ite_eq_left rfl]
  rfl

private theorem mismatch_ok (hk : k < m.game.v) (j : Nat) :
    Holds x.old.env (mismatch k j) := by
  have ht : k < 4 := Nat.lt_of_lt_of_le hk x.bounds.2.2
  have ha := x.at_alt (show 75-k < 76 by omega)
  rw [show x.N-4+(75-k)=x.N+72-1-k by unfold N;omega] at ha
  have he : x.old.env equal = false ∨
      decide (x.f (x.N+72-1-k) = 0) = decide (x.p (x.N+72-1-k) = 0) := by
    rw [← Bool.not_eq_true,x.at_equal]
    exact otherwise fun e => by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      exact Classical.byContradiction e k hk
  unfold mismatch
  split <;> simp only [holds_union,holds_neg,holds_pos,ha,x.at_err ht,x.at_final ht,x.at_truth ht,wrong]
  · cases decide (x.f (x.N+72-1-k) = 0) <;> cases x.nextBit k <;> decide
  · cases decide (x.f (x.N+72-1-k) = 0) <;> cases x.nextBit k <;> decide
  · rcases he with h|h
    · exact .inl (.inl h)
    rw [h]
    cases decide (x.p (x.N+72-1-k) = 0) <;> simp
  · rcases he with h|h
    · exact .inl (.inl h)
    rw [h]
    cases decide (x.p (x.N+72-1-k) = 0) <;> simp

theorem models (r : Nat) : Holds x.old.env (m.input r) := by
  unfold input part
  split
  · rename_i h
    exact x.old.base_ok h _
  split
  · split
    · rename_i h
      exact x.record_ok (by omega) h
    exact holds_top
  split
  · split
    · rename_i h
      exact x.seed_ok (by omega) h.2 h.1
    exact holds_top
  split
  · exact x.play_ok _ _
  split
  · split
    · exact x.focus_ok (by omega) (by omega)
    exact holds_top
  split
  · split
    · exact x.strict_ok (by omega) (by omega)
    exact holds_top
  split
  · exact x.test_ok (by omega) (by omega)
  split
  · exact x.mismatch_ok (by omega) _
  exact holds_top

end Failure

/-- The top row can be any trajectory already active at the base. -/
theorem sends_of_check {m : Monitor} (hv : m.Valid)
    (check : ∀ {f}, (∀ i, Holds f (m.input i)) → False)
    {prior : Nat} {p : Nat → Nat} (hp : Follows m.game.u m.game.v prior p)
    {j a : Nat} {f : Nat → Nat} (hb : prior+144 ≤ 72*j) (ha : a+m.game.v ≤ 72*j)
    (hf : Follows m.game.u m.game.v a f) (hs : Encodes m.game.v (m.seed.rating m.game p) f (72*j)) :
    Sends m.game.v p (weighted (m.game.rating p) (m.grade.rating m.game p))
      (m.seed.rating m.game p) f (72*j) := by
  apply Classical.byContradiction
  intro h
  have he : 72*(j-2)+144 = 72*j := by omega
  let x : Failure m := {
    valid := hv
    base := 72*(j-2)
    aligned := Nat.dvd_mul_right _ _
    prior := prior
    p := p
    before := by omega
    runs := hp
    a := a
    f := f
    early := by rwa [he]
    follows := hf
    initial := by rwa [he]
    fails := by rwa [he]
  }
  exact check x.models

/-- Specializing to the real game recovers the unconditional comparison
and the proposed second legal history. -/
theorem separation_of_check {m : Monitor} (hv : m.Valid)
    (check : ∀ {f}, (∀ i, Holds f (m.input i)) → False) :
    Separation m.game.u m.game.v m.game.score
      (m.grade.read m.game) (m.seed.read m.game) := by
  refine ⟨hv.game.row,fun _ => Nat.le_of_lt_succ (hv.game.small _),
    fun _ => Nat.le_of_lt_succ (hv.small _),?_⟩
  intro j hj a f ha hf hs
  have hr := hv.game.row
  unfold Density.Row at hr
  have hp := real_follows (show 0 < m.game.u by omega) (show m.game.u < m.game.v by omega) 0
  have ht := sends_of_check hv check hp (by omega : 0+144 ≤ 72*j) ha hf
    (by rwa [Lookup.rating_real])
  rw [Diagram.rating_real,Lookup.rating_real,Lookup.rating_real] at ht
  exact ht

end IMark.Long.Floor.Monitor
