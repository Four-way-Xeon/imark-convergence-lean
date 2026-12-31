import IMark.Research.TilesClause
import IMark.Research.FloorBridge

/-!
# From the finite test to a phase rule

On a 72-step comparison with no gain, the auxiliary grade cannot drop.
If the grade does not rise either, all 72 positions follow the selected
phase and the next cut reads the continued phase.
-/

namespace IMark.Long.Tiles

open Floor Density Rank.Transfer.Check

def Segment (u : Nat) (p : Nat → Nat) (n r r' : Nat) : Prop :=
  r' = (r+3)%5 ∧ ∀ t, t < 72 → (kind u (residue r t)).allows p (n+t)

def Rule (u v : Nat) (s g r : Nat → Nat) : Prop :=
  ∀ j, 2 ≤ j → 108+s (72*j) = 5*count u v (72*j) 72+s (72*j+72) →
    g (72*j) ≤ g (72*j+72) ∧
    (g (72*j) = g (72*j+72) → Segment u (value u v) (72*j) (r (72*j)) (r (72*j+72)))

namespace Test

open Diagram (bit state ge)

structure Failure (m : Monitor) where
  valid : m.Valid
  short : ∀ x, m.seed.table x < 5
  base : Nat
  aligned : 72 ∣ base
  tight : 108+m.game.score (base+144) =
    5*count m.game.u m.game.v (base+144) 72+m.game.score (base+144+72)
  fails : ¬ (m.grade.read m.game (base+144) ≤ m.grade.read m.game (base+144+72) ∧
    (m.grade.read m.game (base+144) = m.grade.read m.game (base+144+72) →
      Segment m.game.u (value m.game.u m.game.v) (base+144)
        (m.seed.read m.game (base+144)) (m.seed.read m.game (base+144+72))))

namespace Failure

variable {m : Monitor} (x : Failure m) {d i e z r t n b : Nat}

abbrev N := x.base+144
abbrev R := m.seed.read m.game x.N
abbrev R' := m.seed.read m.game (x.N+72)

open Classical in
noncomputable def extra (t : Nat) : Bool :=
  if t < 40 then decide (m.grade.read m.game (x.N+72*((t-32)/4)) = (t-32)%4)
  else if t < 50 then decide (m.seed.read m.game (x.N+72*((t-40)/5)) = (t-40)%5)
  else if t = 50 then decide (x.R' ≠ (x.R+3)%5)
  else decide (¬ (kind m.game.u (residue x.R (t-64))).allows
    (value m.game.u m.game.v) (x.N+(t-64)))

noncomputable def old : Diagram.Witness m.game :=
  ⟨x.valid.game,x.base,x.aligned,0,value m.game.u m.game.v,Nat.zero_le _,
    real_follows (by have := x.valid.game.row;unfold Density.Row at this;omega)
      (by have := x.valid.game.row;unfold Density.Row at this;omega) _,x.extra⟩

private theorem at_level (he : e < 2) (hz : z < 4) :
    x.old.env (Monitor.level e z) = decide (m.grade.read m.game (x.N+72*e) = z) := by
  rw [Monitor.level,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_left (by omega),show (32+4*e+z-32)/4=e by omega,
    show (32+4*e+z-32)%4=z by omega]

private theorem at_phase (he : e < 2) (hz : z < 5) :
    x.old.env (phase e z) = decide (m.seed.read m.game (x.N+72*e) = z) := by
  rw [phase,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = _
  rw [extra,ite_eq_right (by omega),ite_eq_left (by omega),show (40+5*e+z-40)/5=e by omega,
    show (40+5*e+z-40)%5=z by omega]

private theorem at_off : x.old.env off = true ↔ x.R' ≠ (x.R+3)%5 := by
  rw [off,x.old.at_extra (by decide) (by decide)]
  change x.extra 50 = true ↔ _
  simp [extra]

private theorem at_error (ht : t < 72) :
    x.old.env (error t) = true ↔
    ¬ (kind m.game.u (residue x.R t)).allows (value m.game.u m.game.v) (x.N+t) := by
  classical
  rw [error,x.old.at_extra (by omega) (by omega)]
  change x.extra _ = true ↔ _
  rw [extra,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show 64+t-64=t by omega,decide_eq_true_eq]

private theorem cell (hd : m.game.Active d) (hi : i < 256) :
    x.old.env (bit d i) = decide (value m.game.u m.game.v (x.base/d+i) = 0) := by
  rw [x.old.at_bit hd hi,Diagram.Witness.heap,show x.old.base=x.base from rfl,
    show x.old.topRow=value m.game.u m.game.v from rfl]
  simp [readRow]

private theorem probe_ok (l : Lookup) (hl : l.Valid m.game) (he : e < 2) (hi : i < l.width) :
    x.old.env (l.query e i) = l.digit m.game (x.base+144+72*e) i := by
  have hh : m.game.Active (l.den i) ∧ l.dist i ≤ (144+72*e)/l.den i ∧
      (144+72*e)/l.den i < 256 := hl ⟨e,he⟩ ⟨i,hi⟩
  obtain ⟨hd,hl,hr⟩ := hh
  have hp := Nat.pos_of_dvd_of_pos hd.2.1 (by decide)
  obtain ⟨a,ha⟩ := Nat.dvd_trans hd.2.1 x.aligned
  rw [Lookup.query,x.cell hd (by omega),Lookup.digit,ha,Nat.mul_div_cancel_left _ hp,
    Nat.add_assoc (l.den i*a),Nat.add_comm (l.den i*a),
    Nat.add_mul_div_left _ _ hp,
    show a+((144+72*e)/l.den i-l.dist i) =
      (144+72*e)/l.den i+a-l.dist i by omega]

private theorem decode (l : Lookup) (hl : l.Valid m.game) (he : e < 2) (hi : i ≤ l.width) (h : ¬ Holds x.old.env (l.differs e z i)) :
    pack (l.digit m.game (x.base+144+72*e)) i = z % 2^i := by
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
    l.read m.game (x.N+72*e) = l.table z := by
  rw [Lookup.read,x.decode l hl he (Nat.le_refl _) hf,Nat.mod_eq_of_lt hz]

private theorem otherwise {P Q : Prop} (h : ¬P → Q) : P ∨ Q :=
  (Classical.em P).elim Or.inl fun e => .inr (h e)

private theorem record_ok (he : e < 2) (hz : z < 2^m.grade.width) :
    Holds x.old.env (m.record e z) := by
  rw [Monitor.record,holds_union,holds_pos,x.at_level he (x.valid.small z),decide_eq_true_eq]
  exact otherwise (x.read_table _ x.valid.grade he hz)

private theorem phases_ok (he : e < 2) (hz : z < 2^m.seed.width) :
    Holds x.old.env (phases m e z) := by
  rw [phases,holds_union,holds_pos,x.at_phase he (x.short z),decide_eq_true_eq]
  exact otherwise (x.read_table _ x.valid.seed he hz)

private theorem focus_ok (hi : i < 10) (hb : b < 10) : Holds x.old.env (focus i b) := by
  rw [focus,holds_union,holds_union,holds_neg,holds_neg,
    x.old.at_state (by decide) hi,x.old.at_state (by decide) hb,
    decide_eq_false_iff_not,decide_eq_false_iff_not,
    show x.old.topRow = value m.game.u m.game.v from rfl,
    Diagram.rating_real,show x.old.base = x.base from rfl,
    Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  have h := x.tight
  split
  · rw [holds_neg,x.old.at_ge (by omega),decide_eq_false_iff_not,
      show x.old.topRow = value m.game.u m.game.v from rfl,
      show x.old.base = x.base from rfl]
    change _ ∨ ¬ _ ≤ count m.game.u m.game.v (x.base+144) 72
    omega
  omega

private theorem mismatch_ok (hr : r < 5) : Holds x.old.env (mismatch r) := by
  rw [mismatch,holds_union,holds_union,holds_neg,holds_neg,holds_neg,
    ← Bool.not_eq_true,x.at_off,x.at_phase (by decide) hr,x.at_phase (by decide) (by omega),
    decide_eq_false_iff_not,decide_eq_false_iff_not,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  by_cases he : x.R = r
  · by_cases hn : x.R' = (r+3)%5
    · exact .inl (.inl (fun h => h (by rwa [he])))
    exact .inr hn
  exact .inl (.inr he)

private theorem reported (ht : t < i) (he : x.old.env (error t) = true) :
    Holds x.old.env (mistakes i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [mistakes,holds_union,holds_pos]
    by_cases e : t = i
    · exact .inr (by rwa [← e])
    exact .inl (ih (by omega))

private theorem grades_ok (hi : i < 4) (hb : b < 4) : Holds x.old.env (grades i b) := by
  unfold grades
  split
  · rename_i h
    rw [holds_union,holds_union,holds_neg,holds_neg,x.at_level (by decide) hi,
      x.at_level (by decide) hb,decide_eq_false_iff_not,decide_eq_false_iff_not,
      Nat.mul_zero,Nat.add_zero,Nat.mul_one]
    apply otherwise
    rw [not_or]
    rintro ⟨h₀,h₁⟩
    have h₀ := Classical.byContradiction h₀
    have h₁ := Classical.byContradiction h₁
    apply Classical.byContradiction
    intro bad
    apply x.fails
    refine ⟨h₀ ▸ h₁ ▸ h,fun he => ?_⟩
    change m.grade.read m.game x.N = m.grade.read m.game (x.N+72) at he
    rw [ite_eq_left (by omega : i=b),holds_union,holds_pos,x.at_off,not_or] at bad
    refine ⟨Classical.byContradiction bad.1,?_⟩
    intro t ht
    apply Classical.byContradiction
    exact fun em => bad.2 (x.reported ht ((x.at_error ht).mpr em))
  exact holds_top

private theorem violation_ok (ht : t < 72) (j : Nat)
    (h : ¬ (kind m.game.u z).allows (value m.game.u m.game.v) (x.N+t)) :
    Holds x.old.env (violation t j (kind m.game.u z)) := by
  have hd : m.game.Active 1 := ⟨by decide,by decide,.inl rfl⟩
  have hx := x.cell hd (show 144+t < 256 by omega)
  rw [Nat.div_one,← Nat.add_assoc] at hx
  unfold N at h
  cases he : kind m.game.u z with
  | free => rw [he,Kind.allows] at h; exact False.elim (h trivial)
  | present =>
    rw [he,Kind.allows] at h
    rwa [violation,holds_neg,hx,decide_eq_false_iff_not]
  | absent =>
    rw [he,Kind.allows] at h
    rw [violation,holds_pos,hx,decide_eq_true_eq]
    exact Classical.byContradiction h
  | opposite d =>
    rw [he,Kind.allows] at h
    have h₁ : d ≤ 4 := by
      unfold kind at he
      repeat' split at he
      all_goals cases he <;> decide
    have hy := x.cell hd (show 144+t-d < 256 by omega)
    rw [Nat.div_one,show x.base+(144+t-d)=x.base+144+t-d by omega] at hy
    rw [violation]
    split <;> simp only [holds_union,holds_pos,holds_neg,hx,hy,decide_eq_true_eq,
      decide_eq_false_iff_not] <;> omega

private theorem check_ok (hr : r < 5) (ht : t < 72) (j : Nat) :
    Holds x.old.env (check m r t j) := by
  rw [check,holds_union,holds_union,holds_neg,holds_neg,x.at_phase (by decide) hr,
    Nat.mul_zero,Nat.add_zero,decide_eq_false_iff_not,← Bool.not_eq_true,x.at_error ht]
  apply otherwise
  rw [not_or]
  rintro ⟨he,hh⟩
  have h : x.R = r := Classical.byContradiction he
  rw [← h]
  exact x.violation_ok ht j (Classical.byContradiction hh)

theorem models (r : Nat) : Holds x.old.env (input m r) := by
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
      exact x.phases_ok (by omega) h
    exact holds_top
  split
  · split
    · exact x.focus_ok (by omega) (by omega)
    exact holds_top
  split
  · exact x.grades_ok (by omega) (by omega)
  split
  · split
    · exact x.mismatch_ok (by omega)
    exact holds_top
  split
  · exact x.check_ok (by omega) (by omega) _
  exact holds_top

end Failure

theorem rule {m : Monitor} (hv : m.Valid) (hs : ∀ z, m.seed.table z < 5)
    (check : ∀ {f}, (∀ i, Holds f (input m i)) → False) :
    Rule m.game.u m.game.v m.game.score (m.grade.read m.game) (m.seed.read m.game) := by
  intro j hj h
  apply Classical.byContradiction
  intro bad
  have he : 72*(j-2)+144 = 72*j := by omega
  let x : Failure m := ⟨hv,hs,72*(j-2),Nat.dvd_mul_right _ _,by rwa [he],by rwa [he]⟩
  exact check x.models

end Test
end IMark.Long.Tiles
