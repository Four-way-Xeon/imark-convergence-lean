import IMark.Research.Neighbours23Short

/-!
# Earlier three-block resets for the (2,3) game

Write f(d,t) for a zero at d*x-t. A missing progression of left
neighbours forces three consecutive blockers at 24*x-28 through
24*x-26 whenever x is a multiple of the step and x is not 2 modulo 3,
assuming bounded projection weights. The proof distinguishes the two
residues only when a move dividing by three can change the local rule.
-/

namespace IMark.Long.Neighbours23.Reverse

open OffsetGrid (Unbounded)

variable {x D n : Nat}

namespace Early

open Local (entry Rule rule)

variable {f : Nat → Nat → Prop} {d t : Nat}

/-- Outcomes of the subtraction moves and the possible halving move. -/
private def Clear (f : Nat → Nat → Prop) (d t : Nat) : Prop :=
  ¬ f d (t+3) ∧ ¬ f d (t+2) ∧ (2 ∣ t → ¬ f (d/2) (t/2))

private theorem options (hd : 2 ∣ d) (large : t+3 ≤ d*x) :
    entry x d t ↔ Clear (entry x) d t ∧ (3 ∣ d*x-t → ¬ Z ((d*x-t)/3)) := by
  have half := congrArg (· * x) (Nat.div_mul_cancel hd)
  rw [Nat.mul_right_comm] at half
  unfold Clear entry
  rw [zero_rule (by omega),show d*x-t-3 = d*x-(t+3) by omega,
    show d*x-t-2 = d*x-(t+2) by omega,
    show (2 ∣ d*x-t) = (2 ∣ t) by apply propext; omega]
  by_cases even : 2 ∣ t
  · rw [show (d*x-t)/2 = d/2*x-t/2 by omega]
    simp only [and_assoc]
  simp only [even,false_implies,and_true,true_and,and_assoc]

private theorem full (hd : 2 ∣ d) (large : t+3 ≤ d*x) (skip : ¬ 3 ∣ d*x-t) :
    entry x d t ↔ Clear (entry x) d t := by
  simp only [options hd large,skip,false_implies,and_true]

private theorem weak (hd : 2 ∣ d) (large : t+3 ≤ d*x) :
    entry x d t → Clear (entry x) d t :=
  fun hit => ((options hd large).mp hit).1

/-- The row at 24x first forces the hit at 8x-4. -/
private theorem eight_four (six : f 6 4) (twelve : f 12 4)
    (top : f 24 4) (miss : ¬ f 8 1) (a : Rule f 12 4)
    (b : Rule f 12 5) (c : Rule f 12 8) (d : Rule f 24 4)
    (e : Rule f 24 7) (g : Rule f 24 9) (h : Rule f 24 10)
    (i : f 8 1 ↔ Clear f 8 1) : f 8 4 := by
  simp [Rule,Clear] at a b c d e g h i
  grind only

/-- At residue 0 the first alternative holds. At residue 1 there is
no division by 3 from 4x-3, giving the second alternative. -/
private theorem four_five (six : f 6 4) (twelve : f 12 4)
    (miss : ¬ f 2 1) (low : ¬ f 4 2)
    (branch : f 2 4 ∨ (f 4 3 ↔ Clear f 4 3))
    (a : f 2 1 ↔ Clear f 2 1) (b : f 4 2 ↔ Clear f 4 2)
    (c : f 4 4 → Clear f 4 4) (d : f 4 5 ↔ Clear f 4 5)
    (e : f 4 8 → Clear f 4 8)
    (g : Rule f 6 4) (h : Rule f 6 5) (i : Rule f 6 7)
    (j : Rule f 6 8) (k : Rule f 6 9)
    (l : Rule f 12 4) (m : Rule f 12 7) (o : Rule f 12 9)
    (p : Rule f 12 10) : f 4 5 := by
  simp [Rule,Clear] at branch a b c d e g h i j k l m o p
  grind only

private theorem finish (six : f 6 4) (twelve : f 12 4)
    (five : f 4 5) (branch : f 4 6 ∨ f 4 9 ∨ f 2 3)
    (a : f 4 4 → Clear f 4 4) (b : f 4 5 → Clear f 4 5)
    (c : Rule f 6 4) (d : Rule f 6 5) (e : Rule f 6 7)
    (g : Rule f 6 8) (h : Rule f 6 9) (i : Rule f 6 10) (j : Rule f 6 11)
    (k : Rule f 12 4) (l : Rule f 12 7) (m : Rule f 12 9)
    (o : Rule f 12 10) (p : Rule f 12 11) (q : Rule f 12 12)
    (r : Rule f 12 13) (s : Rule f 12 14) (t : Rule f 12 15)
    (u : Rule f 12 16) (v : Rule f 12 17) (w : Rule f 12 18)
    (y : Rule f 12 19) (z : Rule f 12 20) (aa : Rule f 12 21)
    (ab : Rule f 12 22) (ac : Rule f 12 23) (ad : Rule f 12 24)
    (ae : Rule f 12 25) (af : Rule f 12 26) (ag : Rule f 12 27)
    (ah : Rule f 12 28) : f 12 14 ∧ f 12 13 := by
  simp [Rule,Clear] at a b c d e g h i j k l m o p q r s t u v w y z aa ab ac ad ae af ag ah
  grind only

/-- A move from 4x-6 to (4x-6)/3 is possible only at residue 0.
If this move lands on a zero, halving its destination excludes the
corresponding obstruction at 2x-3. -/
private theorem edge (hx : 4 ≤ x) (five : entry x 4 5)
    (low : 3 ∣ x → entry x 2 4) :
    entry x 4 6 ∨ entry x 4 9 ∨ entry x 2 3 := by
  by_cases nine : entry x 4 9
  · exact .inr (.inl nine)
  by_cases three : entry x 2 3
  · exact .inr (.inr three)
  have skip := weak (d := 4) (t := 5) (by decide) (by omega) five
  left
  refine (options (by decide) (by omega)).mpr ⟨⟨nine,skip.1,fun _ => three⟩,?_⟩
  intro hd hit
  have bad : ¬ Z ((2*x-3)/3) := by
    rw [show (4*x-6)/3 = 2*((2*x-3)/3) by omega] at hit
    exact Tracks.quotient_ne (.inl rfl) (by omega) hit
  have p := weak (d := 2) (t := 4) (by decide) (by omega) (low (by omega))
  have q := options (x := x) (d := 2) (t := 3) (by decide) (by omega)
  have r := full (x := x) (d := 4) (t := 7) (by decide) (by omega) (by omega)
  have s := weak (x := x) (d := 4) (t := 10) (by decide) (by omega)
  simp [Clear,bad] at p q r s skip
  grind only

/-- The local three-block test, with only the four left misses and
three hits at offset four as hypotheses. -/
theorem sparks (hx : 4 ≤ x) (res : x%3 ≠ 2)
    (one : ¬ entry x 1 1) (two : ¬ entry x 2 1)
    (four : ¬ entry x 4 1) (eight : ¬ entry x 8 1)
    (a : entry x 6 4) (b : entry x 12 4) (c : entry x 24 4) :
    Z (12*x-14) ∧ Z (8*x-9) ∧ Z (12*x-13) := by
  let f := entry x
  have six (t : Nat) (ht : t ≤ 21) : Rule f 6 t := rule (by decide) (by omega)
  have twelve (t : Nat) (ht : t ≤ 45) : Rule f 12 t := rule (by decide) (by omega)
  have top (t : Nat) (ht : t ≤ 93) : Rule f 24 t := rule (by decide) (by omega)
  have high : f 8 4 := eight_four a b c eight
    (twelve 4 (by decide)) (twelve 5 (by decide)) (twelve 8 (by decide))
    (top 4 (by decide)) (top 7 (by decide)) (top 9 (by decide)) (top 10 (by decide))
    (full (by decide) (by omega) (by omega))
  have start := weak (x := x) (d := 8) (t := 4) (by decide) (by omega) high
  have dark : ¬ f 4 2 := start.2.2 (by decide)
  have low (hd : 3 ∣ x) : f 2 4 := by
    have e := at_four (by omega : 6 ∣ 4*x) (by omega) four dark
      (by rw [show 4*x/2 = 2*x by omega]; exact two)
    rw [show 4*x/2 = 2*x by omega] at e
    exact (at_four (by omega : 6 ∣ 2*x) (by omega) two e.2
      (by rw [show 2*x/2 = 1*x by omega]; exact one)).1
  have branch : f 2 4 ∨ (f 4 3 ↔ Clear f 4 3) := by
    by_cases hd : 3 ∣ x
    · exact .inl (low hd)
    exact .inr (full (by decide) (by omega) (by omega))
  have weak4 := weak (x := x) (d := 4) (t := 4) (by decide) (by omega)
  have five : f 4 5 := four_five a b two dark branch
    (full (by decide) (by omega) (by omega)) (full (by decide) (by omega) (by omega))
    weak4 (full (by decide) (by omega) (by omega)) (weak (by decide) (by omega))
    (six 4 (by decide)) (six 5 (by decide)) (six 7 (by decide))
    (six 8 (by decide)) (six 9 (by decide))
    (twelve 4 (by decide)) (twelve 7 (by decide)) (twelve 9 (by decide))
    (twelve 10 (by decide))
  have mid : entry x 8 9 := by
    have p := full (x := x) (d := 8) (t := 7) (by decide) (by omega) (by omega)
    have q := weak (x := x) (d := 8) (t := 10) (by decide) (by omega)
    have z : entry x 4 5 := five
    simp [Clear] at p q start
    grind only
  have last := finish a b five (edge hx five low) weak4 (weak (by decide) (by omega))
    (six 4 (by decide)) (six 5 (by decide)) (six 7 (by decide))
    (six 8 (by decide)) (six 9 (by decide)) (six 10 (by decide)) (six 11 (by decide))
    (twelve 4 (by decide)) (twelve 7 (by decide)) (twelve 9 (by decide))
    (twelve 10 (by decide)) (twelve 11 (by decide)) (twelve 12 (by decide))
    (twelve 13 (by decide)) (twelve 14 (by decide)) (twelve 15 (by decide))
    (twelve 16 (by decide)) (twelve 17 (by decide)) (twelve 18 (by decide))
    (twelve 19 (by decide)) (twelve 20 (by decide)) (twelve 21 (by decide))
    (twelve 22 (by decide)) (twelve 23 (by decide)) (twelve 24 (by decide))
    (twelve 25 (by decide)) (twelve 26 (by decide)) (twelve 27 (by decide))
    (twelve 28 (by decide))
  exact ⟨last.1,mid,last.2⟩

end Early

/-- The three hits needed by the earlier gate follow from the
right-neighbour theorem at positive multiples of 6D. -/
theorem NoLeft.early_gate (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3)
    (hn : 0 < n) (res : (D*n)%3 ≠ 2) : gateBit (4*(D*n)-10) = true := by
  have miss (m : Nat) (hm : 0 < m) : ¬ Local.entry (D*n) m 1 := by
    unfold Local.entry
    rw [Nat.mul_left_comm]
    exact h _ (Nat.mul_pos hm hn)
  have big : 4 ≤ D*n := by
    have p := Nat.mul_pos hd hn
    have one : ¬ Z (D*n-1) := h n hn
    have two : ¬ Z (2*(D*n)-1) := miss 2 (by decide)
    by_cases small : D*n < 4
    · rcases (by omega : D*n = 1 ∨ D*n = 2 ∨ D*n = 3) with e|e|e
      · rw [e] at one
        exact (one (by decide +kernel)).elim
      · rw [e] at one
        exact (one (by decide +kernel)).elim
      rw [e] at two
      exact (two (by decide +kernel)).elim
    omega
  have force (m : Nat) (hm : 0 < m) : Local.entry (D*n) (6*m) 4 := by
    have good := h.right_six hd bounded (Nat.mul_pos hm hn)
    have pos := Nat.le_mul_of_pos_left (D*n) hm
    rw [Nat.mul_left_comm D m] at good
    have one := miss (6*m) (by omega)
    have half := miss (3*m) (by omega)
    unfold Local.entry at one half ⊢
    rw [Nat.mul_assoc] at one half ⊢
    have two : ¬ Z (6*(m*(D*n))-2) := by
      rw [show 6*(m*(D*n))-2 = 6*(m*(D*n))+1-3 by omega]
      exact Tracks.sub_v_ne (by decide) (by omega) good
    exact (at_four (by omega) (by omega) one two
      (by rwa [show 6*(m*(D*n))/2 = 3*(m*(D*n)) by omega])).1
  rw [gateBit_iff,show 3*(4*(D*n)-10)+16 = 12*(D*n)-14 by omega,
    show 2*(4*(D*n)-10)+11 = 8*(D*n)-9 by omega,
    show 3*(4*(D*n)-10)+17 = 12*(D*n)-13 by omega]
  exact Early.sparks big res (miss 1 (by decide)) (miss 2 (by decide))
    (miss 4 (by decide)) (miss 8 (by decide)) (force 1 (by decide))
    (force 2 (by decide)) (force 4 (by decide))

/-- Maximum gap between the guaranteed triple starts. -/
def earlySpan (D : Nat) : Nat := if 3 ∣ D then 24*D else 48*D

private theorem next_centre (hd : 0 < D) (a : Nat) :
    ∃ n, 0 < n ∧ (D*n)%3 ≠ 2 ∧ a < 24*(D*n) ∧ 24*(D*n) ≤ a + earlySpan D := by
  let n := a/(24*D)+1
  have hn : 0 < n := Nat.succ_pos _
  have range : a < 24*(D*n) ∧ 24*(D*n) ≤ a+24*D := by
    have e := Nat.div_add_mod a (24*D)
    have b := Nat.mod_lt a (by omega : 0 < 24*D)
    unfold n
    rw [← Nat.mul_assoc,Nat.mul_succ]
    omega
  unfold earlySpan
  by_cases res : (D*n)%3 = 2
  · have nd : ¬ 3 ∣ D := fun h => by
      have := Nat.dvd_mul_right_of_dvd h n
      omega
    simp only [nd,↓reduceIte]
    refine ⟨n+1,by omega,?_⟩
    rw [Nat.mul_succ]
    omega
  exact ⟨n,hn,res,range.1,by split <;> omega⟩

/-- Zero/nonzero synchronization from arbitrary starting seeds. -/
theorem NoLeft.early_sync (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    Rank.Sync 2 3 (earlySpan D+2) (Rank.block 2 3 0) := by
  intro a
  obtain ⟨n,hn,res,after,before⟩ := next_centre hd (a+30)
  have hit := h.early_gate hd bounded hn res
  let m := 4*(D*n)-10
  have three : Rank.Reset 2 3 (Rank.block 2 3 0) (6*m+29) 3 := by
    rw [Rank.Observation.triple]
    simpa only [gateBit,m,Bool.and_eq_true,Nat.add_assoc,Nat.reduceAdd,and_assoc] using hit
  exact ((Rank.reset_iff (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3)).mp three).extend
    (by unfold m; omega) (by unfold m; omega)

/-- The full Grundy bound is 48D+689 for 3 ∣ D and 96D+689 otherwise. -/
theorem NoLeft.early_linear (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    PaperBound 2 3 (2*earlySpan D+689) := by
  rw [show 2*earlySpan D+689 = 2*(earlySpan D+2)+685 by omega]
  exact Rank.bound_of_zero23 (h.early_sync hd bounded)

theorem NoLeft.early_dichotomy (h : NoLeft D) (hd : 0 < D) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ PaperBound 2 3 (2*earlySpan D+689) := by
  by_cases u : Unbounded 2 3
  · refine .inl ⟨?_,u⟩
    apply Classical.byContradiction
    intro good
    obtain ⟨r,hr,z⟩ := seed_of_unbounded good u
    exact h r (Nat.pos_of_mul_pos_left (by omega : 0 < D*r)) z
  exact .inr (h.early_linear hd u)

theorem NoLeft.early_coprime_bound (h : NoLeft D) (hd : ¬ 5 ∣ D) :
    PaperBound 2 3 (2*earlySpan D+689) :=
  (h.early_dichotomy (by omega)).resolve_left fun q => hd q.1

end IMark.Long.Neighbours23.Reverse
