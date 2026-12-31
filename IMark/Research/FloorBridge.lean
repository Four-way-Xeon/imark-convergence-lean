import IMark.Research.FloorSource
import IMark.Research.Floor

/-!
# Interpreting the local density test in the actual game

With N = base + 144, row d and column i denote heap base/d+i.
All eight rows divide 72. Row one may be any trajectory from a
start at or before the base, and all other rows use the true game. Input clauses about a division at column i
are used only when the corresponding quotient is aligned. The count
flags refer to prefixes of the 72 heaps starting at N.
-/

namespace IMark.Long.Floor.Diagram

open Rank.Transfer.Check Density Tracks

structure Witness (g : Diagram) where
  valid : g.Valid
  base : Nat
  aligned : 72 ∣ base
  prior : Nat
  topRow : Nat → Nat
  before : prior ≤ base
  follows : Follows g.u g.v prior topRow
  extra : Nat → Bool

namespace Witness

variable {g : Diagram} (x : Witness g) {d i e n r j z : Nat}

def heap (d i : Nat) := x.base/d+i

def env (a : Nat) : Bool :=
  let t := a-1
  if t < 256 then if t < 32 then decide (g.rating x.topRow (x.base+144+72*(t/16)) = t%16) else x.extra t
  else if t < 19*256 then decide (readRow g.u g.v x.topRow (t/256) (x.heap (t/256) (t%256)) = 0)
  else decide ((t-19*256)%32 ≤ zeros x.topRow (x.base+144) ((t-19*256)/32))

theorem at_extra (hl : 32 ≤ i) (hr : i < 256) : x.env (1+i) = x.extra i := by
  simp only [env,Nat.add_comm 1,Nat.add_sub_cancel,ite_eq_left hr,ite_eq_right (by omega : ¬ i < 32)]

theorem at_bit (hd : g.Active d) (hi : i < 256) :
    x.env (bit d i) = decide (readRow g.u g.v x.topRow d (x.heap d i) = 0) := by
  have hp := Nat.pos_of_dvd_of_pos hd.2.1 (by decide)
  have := hd.1
  simp only [env,bit,ite_eq_right (by omega : ¬1+256*d+i-1 < 256),
    ite_eq_left (by omega : 1+256*d+i-1 < 19*256), show (1+256*d+i-1)/256 = d by omega,
    show (1+256*d+i-1)%256 = i by omega]

theorem at_state (he : e < 2) (hz : z < 10) :
    x.env (state e z) = decide (g.rating x.topRow (x.base+144+72*e) = z) := by
  simp only [env,state,ite_eq_left (by omega : 1+16*e+z-1 < 256),
    ite_eq_left (by omega : 1+16*e+z-1 < 32),
    show (1+16*e+z-1)/16 = e by omega,show (1+16*e+z-1)%16 = z by omega]

theorem at_ge (hr : r < 32) (n : Nat) :
    x.env (ge n r) = decide (r ≤ zeros x.topRow (x.base+144) n) := by
  simp only [env,ge,ite_eq_right (by omega : ¬1+19*256+32*n+r-1 < 256),
    ite_eq_right (by omega : ¬1+19*256+32*n+r-1 < 19*256),
    show (1+19*256+32*n+r-1-19*256)/32 = n by omega,
    show (1+19*256+32*n+r-1-19*256)%32 = r by omega]

private theorem gate_ok (hr : g.resolved d i e) (hd : e ∣ x.heap d i) : g.need d i e := by
  have ha : d*e ∣ 72 := hr.elim (fun h => h.2.1) And.left
  have h := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans ha x.aligned)
  have hi := (Nat.dvd_add_right h).mp hd
  exact ⟨hr.resolve_right (fun bad => bad.2 hi),hi⟩

private theorem at_quotient (hi : i < 216) (h : g.need d i e) (he : e = 2 ∨ e = 3) :
    x.env (bit (d*e) (i/e)) = decide (value g.u g.v (x.heap d i/e) = 0) := by
  have ht := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans h.1.2.1 x.aligned)
  have hq : x.heap (d*e) (i/e) = x.heap d i/e := by
    unfold heap
    rw [← Nat.div_div_eq_div_mul]
    rcases he with rfl|rfl <;> omega
  have hd := Nat.pos_of_dvd_of_pos h.1.2.1 (by decide)
  have hh : d*e ≠ 1 := by rcases he with rfl|rfl <;> omega
  rw [x.at_bit h.1 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)),hq,
    readRow,ite_eq_right hh]

private theorem rule (d i : Nat) (hi : 4 ≤ i) :
    readRow g.u g.v x.topRow d (x.heap d i) = 0 ↔
      readRow g.u g.v x.topRow d (x.heap d i-g.v) ≠ 0 ∧
      readRow g.u g.v x.topRow d (x.heap d i-g.u) ≠ 0 ∧
      0 ∉ divValues g.u g.v (x.heap d i) := by
  have h := x.valid.row
  unfold Density.Row at h
  unfold readRow
  split
  · rename_i he
    have := x.before
    exact zero_iff x.follows (by rw [heap,he,Nat.div_one];omega)
  exact real_zero_iff (by omega) (by omega)
    (Nat.le_trans (show g.v ≤ i by omega) (Nat.le_add_left _ _))

private theorem excludes (hi : 4 ≤ i) (h : g.need d i e) (he : e = 2 ∨ e = 3)
    (hz : readRow g.u g.v x.topRow d (x.heap d i) = 0) : value g.u g.v (x.heap d i/e) ≠ 0 := by
  have hq := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans h.1.2.1 x.aligned)
  have hd : e ∣ x.heap d i := Nat.dvd_add hq h.2
  have hh : 4 ≤ x.heap d i := Nat.le_trans hi (Nat.le_add_left _ _)
  intro hb
  exact ((x.rule d i hi).mp hz).2.2
    (List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨e,by simp [he],by omega,by omega,hd,rfl⟩,hb⟩)

theorem play_ok (d i j : Nat) : Holds x.env (g.play d i j) := by
  unfold play
  split
  · rename_i h
    obtain ⟨hd,hl,hr⟩ := h
    have hh := x.valid.row
    unfold Density.Row at hh
    have e₂ : x.heap d (i-g.u) = x.heap d i-g.u := (Nat.add_sub_assoc (by omega) _).symm
    have e₃ : x.heap d (i-g.v) = x.heap d i-g.v := (Nat.add_sub_assoc (by omega) _).symm
    have hp := x.at_bit hd (show i < 256 by omega)
    split
    · rename_i h
      simp only [holds_union,holds_pos,hp,x.at_bit hd (by omega : i-g.u < 256),
        x.at_bit hd (by omega : i-g.v < 256),decide_eq_true_eq,e₂,e₃]
      by_cases ht : readRow g.u g.v x.topRow d (x.heap d i) = 0
      · exact .inl (.inl (.inl (.inl ht)))
      by_cases hu : readRow g.u g.v x.topRow d (x.heap d i-g.u) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : readRow g.u g.v x.topRow d (x.heap d i-g.v) = 0
      · exact .inl (.inl (.inr hv))
      have gate : 0 ∈ divValues g.u g.v (x.heap d i) :=
        Classical.byContradiction fun e => ht ((x.rule d i hl).mpr ⟨hv,hu,e⟩)
      rcases gate_cases gate with ⟨he,hz⟩|⟨he,hz⟩
      · have hn := x.gate_ok h.2.1 he
        left;right
        rwa [ite_eq_left hn,holds_pos,x.at_quotient hr hn (.inl rfl),decide_eq_true_eq]
      have hn := x.gate_ok h.2.2 he
      right
      rwa [ite_eq_left hn,holds_pos,x.at_quotient hr hn (.inr rfl),decide_eq_true_eq]
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.at_bit hd (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : readRow g.u g.v x.topRow d (x.heap d i) = 0
      · exact .inr ((x.rule d i hl).mp hz).2.1
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.at_bit hd (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : readRow g.u g.v x.topRow d (x.heap d i) = 0
      · exact .inr ((x.rule d i hl).mp hz).1
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient hr h.2 (.inl rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : readRow g.u g.v x.topRow d (x.heap d i) = 0
      · exact .inr (x.excludes hl h.2 (.inl rfl) hz)
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient hr h.2 (.inr rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : readRow g.u g.v x.topRow d (x.heap d i) = 0
      · exact .inr (x.excludes hl h.2 (.inr rfl) hz)
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem probe_ok (he : e < 2) (hi : i < 10) :
    x.env (g.probe e i) = g.scan x.topRow (x.base+144+72*e) i := by
  have hh : g.Active (g.denominator i) ∧ g.distance i ≤ (144+72*e)/g.denominator i ∧
      (144+72*e)/g.denominator i < 256 := x.valid.probes ⟨e,he⟩ ⟨i,hi⟩
  obtain ⟨hd,hl,hr⟩ := hh
  have hp := Nat.pos_of_dvd_of_pos hd.2.1 (by decide)
  obtain ⟨a,ha⟩ := Nat.dvd_trans hd.2.1 x.aligned
  rw [probe,x.at_bit hd (by omega),scan,heap,ha,Nat.mul_div_cancel_left _ hp,
    Nat.add_assoc (g.denominator i*a),Nat.add_comm (g.denominator i*a),
    Nat.add_mul_div_left _ _ hp,
    show a+((144+72*e)/g.denominator i-g.distance i) =
      (144+72*e)/g.denominator i+a-g.distance i by omega]

private theorem decode (he : e < 2) (hi : i ≤ 10) (h : ¬ Holds x.env (g.differs e z i)) :
    pack (g.scan x.topRow (x.base+144+72*e)) i = z % 2^i := by
  induction i with
  | zero => simp [pack,Nat.mod_one]
  | succ i ih =>
    rw [differs,holds_union,not_or] at h
    rw [pack,ih (by omega) h.1,Nat.pow_succ,Nat.mod_mul]
    have h' := h.2
    rw [Nat.testBit_eq_decide_div_mod_eq] at h'
    split at h'
    · rename_i hs
      rw [holds_neg,x.probe_ok he (by omega),Bool.not_eq_false] at h'
      rw [decide_eq_true_eq] at hs
      rw [h',hs,ite_eq_left rfl,Nat.mul_one]
    rename_i hs
    rw [holds_pos,x.probe_ok he (by omega),Bool.not_eq_true] at h'
    have hh : z/2^i%2 = 0 := by rw [decide_eq_true_eq] at hs;omega
    rw [h',hh,ite_eq_right (by decide : ¬ false = true),Nat.mul_zero]

theorem record_ok (he : e < 2) (hz : z < 1024) : Holds x.env (g.record e z) := by
  rw [record,holds_union,holds_pos,x.at_state he (x.valid.small z),decide_eq_true_eq]
  by_cases h : Holds x.env (g.differs e z 10)
  · exact .inl h
  right
  rw [rating,x.decode he (Nat.le_refl _) h,Nat.mod_eq_of_lt (by exact hz : z < 2^10)]

private theorem count_next (n : Nat) : zeros x.topRow (x.base+144) (n+1) =
    zeros x.topRow (x.base+144) n + flag x.topRow (x.base+144+n) := by
  rw [zeros,total_add,zeros]
  simp only [total,Nat.add_zero]

theorem accumulate_ok (n r j : Nat) : Holds x.env (accumulate n r j) := by
  unfold accumulate
  split
  · rename_i h
    have hh := x.count_next n
    split
    · rw [holds_union,holds_neg,holds_pos,x.at_ge (by omega),x.at_ge (by omega),
        decide_eq_false_iff_not,decide_eq_true_eq]
      omega
    have hp := x.at_bit (⟨by decide,by decide,.inl rfl⟩ : g.Active 1) (show 144+n < 256 by omega)
    rw [heap,Nat.div_one,← Nat.add_assoc,readRow,ite_eq_left rfl] at hp
    split
    · rw [holds_union,holds_neg,holds_pos,hp,x.at_ge (by omega),
        decide_eq_false_iff_not,decide_eq_true_eq]
      by_cases hz : x.topRow (x.base+144+n) = 0
      · have := flag_iff.mpr hz
        right;omega
      exact .inl hz
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,hp,
      x.at_ge (by omega),x.at_ge (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases hz : x.topRow (x.base+144+n) = 0
    · have := flag_iff.mpr hz
      omega
    exact .inl (.inl hz)
  exact holds_top

theorem base_ok {k : Nat} (hk : k < 3) (n : Nat) : Holds x.env (g.part k n) := by
  unfold part
  split
  · exact x.play_ok _ _ _
  split
  · exact x.record_ok (by omega) (by omega)
  rw [ite_eq_left (by omega : k = 2)]
  exact x.accumulate_ok _ _ _

end Witness
end IMark.Long.Floor.Diagram
