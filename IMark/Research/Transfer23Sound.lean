import IMark.Research.Transfer23Clause

/-!
# Soundness of the layer-transfer clauses for subtractions 2 and 3

A model of the local recurrences supplies a satisfying assignment for
every clause used in the resolution proof. All timing variables are
interpreted using the same start multiplier.
-/

namespace IMark.Long.Rank.Transfer.Local23

open Check

private def Known (n d : Nat) : Prop :=
  0 < d ∧ d ≤ 243 ∧ slot d < n ∧ den (slot d) = d

private instance (n d : Nat) : Decidable (Known n d) := by
  unfold Known
  infer_instance

private theorem Known.more {d : Nat} (hd : Known 15 d) : Known 21 d := by
  unfold Known at *
  omega

private def Good (k : Nat) : Prop :=
  let d := den k
  Known 21 d ∧ clockSlot k < 7 ∧ d ∣ 36 * period (clockSlot k) ∧
  (k < 15 → Known 15 d ∧ d ≤ 81 ∧ Known 21 (2*d) ∧ Known 21 (3*d)) ∧
  (k < 10 → d ≤ 27 ∧ Known 15 (2*d) ∧ Known 15 (3*d))

private instance (k : Nat) : Decidable (Good k) := by
  unfold Good
  infer_instance

private theorem good {k : Nat} (hk : k < 21) : Good k := by
  have h : ((List.range 21).all fun i => decide (Good i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem period_ok {k : Nat} (hk : k < 7) : 0 < period k ∧ period k ≤ 27 := by
  have h : ((List.range 7).all fun i => decide (0 < period i ∧ period i ≤ 27)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

namespace Model

variable (x : Model)

private def cell (t i : Nat) : Bool :=
  if t < 30 then x.read (den (t/2)) (t%2) i
  else if t = 30 then x.one i else x.different i

def env (a : Nat) : Bool :=
  if a < 27073 then x.cell ((a-1)/846) ((a-1)%846)
  else if a < 27469 then x.zero ((a-27073)/66) ((a-27073)%66)
  else if a < 32572 then x.active (den ((a-27469)/243)) ((a-27469)%243)
  else decide (x.start % period ((a-32572)/27) = (a-32572)%27)

variable {k d b t i j s : Nat}

private theorem env_addr (ht : t < 32) (hi : i < 846) :
    x.env (addr t i) = x.cell t i := by
  unfold env addr
  rw [ite_eq_left (by omega)]
  congr 1 <;> omega

private theorem env_src (hd : Known 15 d) (hb : b < 2) (hi : i < 846) :
    x.env (src d b i) = x.read d b i := by
  unfold src
  have hs := hd.2.2.1
  have h : 2 * slot d + b < 30 := by omega
  rw [x.env_addr (by omega) hi, cell, ite_eq_left h,
    show (2*slot d+b)/2 = slot d by omega, show (2*slot d+b)%2 = b by omega,
    hd.2.2.2]

private theorem env_alt (hi : i < 846) : x.env (alt i) = x.one i := by
  rw [alt, x.env_addr (by decide) hi]
  rfl

private theorem env_dif (hi : i < 846) : x.env (dif i) = x.different i := by
  rw [dif, x.env_addr (by decide) hi]
  rfl

private theorem env_cand (hs : s < 6) (hi : i < 66) :
    x.env (cand s i) = x.zero s i := by
  unfold env cand
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [show (27073+66*s+i-27073)/66 = s by omega,
    show (27073+66*s+i-27073)%66 = i by omega]

private theorem env_act (hd : Known 21 d) (i : Nat) :
    x.env (act d i) = x.active d i := by
  have hm := Nat.mod_lt i hd.1
  have hn := hd.2.1
  have hs := hd.2.2.1
  unfold env act
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [show (27469+243*slot d+i%d-27469)/243 = slot d by omega,
    show (27469+243*slot d+i%d-27469)%243 = i%d by omega, hd.2.2.2]
  unfold active
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem env_phase (hk : k < 7) (hj : j < 27) :
    x.env (phase k j) = decide (x.start % period k = j) := by
  unfold env phase
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (32572+27*k+j-32572)/27 = k by omega,
    show (32572+27*k+j-32572)%27 = j by omega]

private theorem read_active {d b i : Nat} (h : x.read d b i = true) :
    x.active d i = true := (Bool.and_eq_true_iff.mp h).1

private theorem active_shift (d i : Nat) : x.active d (i+3*d) = x.active d i := by
  unfold active
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, ← Nat.add_assoc]
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left d 3)).symm

private theorem blocked_active (h : x.blocked d b i = true) :
    x.active (2*d) i = true ∨ x.active (3*d) i = true := by
  rcases Bool.or_eq_true_iff.mp h with e | e
  · left
    have r := x.read_active e
    rwa [show 6*d = 3*(2*d) by omega, x.active_shift] at r
  · right
    have r := x.read_active e
    rwa [show 9*d = 3*(3*d) by omega, x.active_shift] at r

private theorem disj_ok {f : Env} (xs : List Nat) : Holds f (disj xs) ↔ xs.any f = true := by
  induction xs <;> simp_all [disj]

private theorem exclude_ok {f : Env} {y : Nat} {xs : List Nat}
    (h : f y = true → xs.any f = false) (j : Nat) : Holds f (exclude y xs j) := by
  unfold exclude
  split
  · exact holds_top
  · rename_i t he
    have ht : f t = true → xs.any f = true :=
      fun e => List.any_eq_true.mpr ⟨t, List.mem_of_getElem? he, e⟩
    rw [holds_union, holds_neg, holds_neg]
    cases a : f y
    · exact Or.inl rfl
    · right
      cases c : f t
      · rfl
      · have h' := ht c
        rw [h a] at h'
        contradiction

private theorem nor_ok {f : Env} {y : Nat} {xs : List Nat}
    (h : f y = !(xs.any f)) (j : Nat) : Holds f (norClause y xs j) := by
  unfold norClause
  split
  · rw [holds_union, holds_pos, disj_ok, h]
    cases xs.any f <;> decide
  · exact exclude_ok (by rw [h]; simp) j

private theorem sub_eq (hd : Known 15 d) (hn : d ≤ 81) (hb : b < 2)
    (hi : i < 603) : (sub d b i).any x.env =
      ((b == 1 && x.read d 0 (i+3*d)) || x.read d b (i+d) || x.read d b i) := by
  have bb : b = 0 ∨ b = 1 := by omega
  rcases bb with rfl | rfl <;>
    simp [sub, x.env_src hd (b := 0) (by decide) (i := i+3*d) (by omega),
      x.env_src hd (b := 0) (by decide) (i := i+d) (by omega),
      x.env_src hd (b := 0) (by decide) (i := i) (by omega),
      x.env_src hd (b := 1) (by decide) (i := i+d) (by omega),
      x.env_src hd (b := 1) (by decide) (i := i) (by omega), Bool.or_assoc]

private theorem div_eq (h₁ : Known 15 (2*d)) (h₂ : Known 15 (3*d)) (hn : d ≤ 27)
    (hb : b < 2) (hi : i < 603) : (divs d b i).any x.env = x.blocked d b i := by
  simp [divs, blocked, x.env_src h₁ hb (i := i+6*d) (by omega),
    x.env_src h₂ hb (i := i+9*d) (by omega)]


private theorem gate_ok (hk : k < 15) (hb : b < 2) (i : Nat) :
    Holds x.env (gate k b i) := by
  have hd := (good (by omega : k < 21)).2.2.2.1 hk |>.1
  unfold gate
  split
  · rename_i hi
    rw [holds_union, holds_neg, holds_pos, x.env_src hd hb hi, x.env_act hd.more]
    unfold read
    cases x.active (den k) i <;> simp
  · exact holds_top

private theorem occupancy_ok (k : Nat) : Holds x.env (occupancy k) := by
  unfold occupancy
  split
  · rename_i hk
    obtain ⟨hp,hu⟩ := period_ok hk
    have hm := Nat.mod_lt x.start hp
    rw [disj_ok, List.any_eq_true]
    refine ⟨phase k (x.start % period k), List.mem_map.mpr
      ⟨_, List.mem_range.mpr hm, rfl⟩, ?_⟩
    rw [x.env_phase hk (by omega), decide_eq_true_eq]
  · exact holds_top

private theorem active_period (hp : d ∣ 36*t) (i : Nat) :
    x.active d i = decide (d ∣ 36*(x.start%t)+i) := by
  have hd := Nat.dvd_trans hp (Nat.dvd_mul_right (36*t) (x.start/t))
  have eq : 36*x.start+i = 36*(x.start%t)+i+(36*t)*(x.start/t) := by
    have h := Nat.mod_add_div x.start t
    rw [Nat.mul_assoc]
    omega
  apply Bool.eq_iff_iff.mpr
  unfold active
  rw [decide_eq_true_eq, decide_eq_true_eq, eq]
  exact (Nat.dvd_add_iff_left hd).symm

private theorem timing_ok (hk : k < 21) (i j : Nat) :
    Holds x.env (timing k i j) := by
  obtain ⟨hd, hc, hp, _⟩ := good hk
  have hu := (period_ok hc).2
  simp only [timing]
  split
  · rename_i h
    rw [holds_union, holds_neg, x.env_phase hc (j := j) (by omega)]
    by_cases e : x.start % period (clockSlot k) = j
    · right
      have he := x.active_period hp i
      rw [e] at he
      split
      · rename_i hpos
        rw [holds_pos, x.env_act hd, he, decide_eq_true_eq]
        exact hpos
      · rename_i hneg
        rw [holds_neg, x.env_act hd, he, decide_eq_false_iff_not]
        exact hneg
    · exact Or.inl (decide_eq_false e)
  · exact holds_top

variable {x} (h : x.Laws)
include h

private theorem truth_ok (hk : k < 15) (hb : b < 2) (i j : Nat) :
    Holds x.env (truth k b i j) := by
  have gg := good (by omega : k < 21)
  obtain ⟨hd,hn,h₂,h₃⟩ := gg.2.2.2.1 hk
  unfold truth
  split
  · rename_i hi
    have hr := h.actual _ hd.1 hn b hb i hi
    have e := x.env_src hd hb (i := i + 3*den k) (by omega)
    have s := x.sub_eq hd hn hb hi
    split
    · rename_i hinner
      obtain ⟨hsmall,h₂',h₃'⟩ := gg.2.2.2.2 hinner
      have r := x.div_eq h₂' h₃' hsmall hb hi
      split
      · simp only [holds_union, holds_neg, holds_pos, disj_ok, List.any_append,
          x.env_act hd.more, e, hr, s, r]
        grind
      · apply exclude_ok
        rw [List.any_append, e, hr, s, r]
        grind
    · split
      · simp only [holds_union, holds_neg, holds_pos, disj_ok, x.env_act hd.more,
          x.env_act h₂, x.env_act h₃, e, hr, s]
        have := x.blocked_active (d := den k) (b := b) (i := i)
        grind
      · apply exclude_ok
        rw [e, hr, s]
        grind
  · exact holds_top

private theorem alternative_ok (i j : Nat) : Holds x.env (alternative i j) := by
  unfold alternative
  split
  · rename_i hi
    apply nor_ok
    have e := x.div_eq (d := 1) (b := 1) (by decide) (by decide) (by decide) (by decide) hi
    rw [x.env_alt (by omega), h.other i hi]
    simp only [List.any_cons, e, x.env_alt (i := i+1) (by omega),
      x.env_alt (i := i) (by omega), Bool.or_assoc,
      x.env_src (d := 1) (b := 0) (by decide) (by decide) (i := i+3) (by omega)]
  · exact holds_top

private theorem discrepancy_ok (i j : Nat) : Holds x.env (discrepancy i j) := by
  unfold discrepancy
  split
  · rename_i hi
    have e := x.env_alt (i := i+3) (by omega)
    have v := x.env_src (d := 1) (b := 1) (by decide) (by decide) (i := i+3) (by omega)
    have f := x.env_dif (i := i) (by omega)
    split
    · simp only [holds_union, holds_neg, holds_pos, e, f, v, different]
      cases x.one (i+3) <;> cases x.read 1 1 (i+3) <;> decide
    split
    · simp only [holds_union, holds_neg, e, f, v, different]
      cases x.one (i+3) <;> cases x.read 1 1 (i+3) <;> decide
    split
    · rename_i lo
      rw [holds_union, holds_union, holds_pos, holds_pos, holds_pos, f,
        x.env_dif (by omega), x.env_dif (by omega)]
      simpa only [Bool.or_eq_true] using h.different_in i lo hi
    · exact holds_top
  · exact holds_top

private theorem trial_ok (hs : s < 6) (i j : Nat) : Holds x.env (trial s i j) := by
  unfold trial
  split
  · rename_i hi
    split
    · rename_i hbit
      rw [holds_pos, x.env_cand hs (by omega), h.initial s hs i hi]
      exact hbit
    · rename_i hbit
      rw [holds_neg, x.env_cand hs (by omega), h.initial s hs i hi]
      exact Bool.eq_false_iff.mpr hbit
  rename_i lo
  split
  · rename_i hi
    have e := x.env_cand hs hi
    split
    · apply nor_ok
      rw [e, h.update s hs i (by omega) hi]
      simp only [List.any_cons, x.env_cand hs (i := i-2) (by omega),
        x.env_cand hs (i := i-3) (by omega), Bool.or_assoc,
        x.div_eq (d := 1) (b := 0) (by decide) (by decide) (by decide) (by decide)
          (i := 267+i) (by omega)]
    split
    · rename_i hm
      have hr := x.env_src (d := 1) (b := 0) (by decide) (by decide)
        (i := 270+i) (by omega)
      split <;> simp only [holds_union, holds_neg, holds_pos, hr, e, h.merged s hs i hm hi]
        <;> cases x.read 1 0 (270+i) <;> simp
    · exact holds_top
  · exact holds_top

theorem Laws.satisfies (r : Nat) : Holds x.env (input r) := by
  simp only [input]
  split
  · exact truth_ok h (by omega) (by omega) _ _
  split
  · exact alternative_ok h _ _
  split
  · exact discrepancy_ok h _ _
  split
  · exact trial_ok h (by omega) _ _
  split
  · exact x.gate_ok (by omega) (by omega) _
  split
  · exact x.occupancy_ok _
  split
  · exact x.timing_ok (by omega) _ _
  · exact holds_top

end Model
end IMark.Long.Rank.Transfer.Local23
