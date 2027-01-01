import IMark.Research.Neighbours23Rigidity
import IMark.Research.Neighbours23Gates

/-!
# A periodic reset from a progression with no left hit

If all Dn-1 are nonzero and the weights are bounded, the right
neighbour is a zero at every multiple of 6D. Three division moves
then block the consecutive heaps 72Dn-28 through 72Dn-26. The
resulting bound for the full Grundy computation is linear in D.
-/

namespace IMark.Long.Neighbours23.Reverse

open OffsetGrid (Unbounded)

variable {x D n : Nat}

theorem half_right (hd : 12 ∣ x) (hx : 12 ≤ x) (off : ¬ Z (x/2-1))
    (right : Z (x+1)) : Z (x/2+1) := by
  have one : ¬ Z (x-1) := by
    rw [show x-1 = x+1-2 by omega]
    exact Tracks.sub_u_ne (by decide) (by omega) right
  have two : ¬ Z (x-2) := by
    rw [show x-2 = x+1-3 by omega]
    exact Tracks.sub_v_ne (by decide) (by omega) right
  apply Classical.byContradiction
  intro no
  exact (at_four (by omega) (by omega) one two off).2
    (GrowthLadder23.Quiet.left (by omega) (by omega) ⟨off,no⟩).2

private theorem NoLeft.at_mul (h : NoLeft D) (hn : 0 < n) (m : Nat) (hm : 0 < m) :
    ¬ Z (m*(D*n)-1) := by
  rw [Nat.mul_left_comm]
  exact h _ (Nat.mul_pos hm hn)

/-- Strip the extra factors from the downwards propagation lemma. -/
theorem NoLeft.right_six (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3)
    (hn : 0 < n) : Z (6*(D*n)+1) := by
  have pos := Nat.mul_pos hd hn
  have a : Z (144*(D*n)+1) :=
    Classical.byContradiction fun no => bounded ((h.bare hn).escape pos no)
  have b : Z (72*(D*n)+1) := by
    have p := half_right (by omega : 12 ∣ 144*(D*n)) (by omega)
    rw [show 144*(D*n)/2 = 72*(D*n) by omega] at p
    exact p (h.at_mul hn _ (by decide)) a
  have c : Z (24*(D*n)+1) := by
    have p := pull (y := 72*(D*n)) (by omega) (by omega)
    rw [show 72*(D*n)/2 = 36*(D*n) by omega,show 72*(D*n)/4 = 18*(D*n) by omega,
      show 72*(D*n)/8 = 9*(D*n) by omega,show 72*(D*n)/3 = 24*(D*n) by omega] at p
    exact (p (h.at_mul hn _ (by decide)) (h.at_mul hn _ (by decide))
      (h.at_mul hn _ (by decide)) (h.at_mul hn _ (by decide)) (h.at_mul hn _ (by decide)) b).2
  have d : Z (12*(D*n)+1) := by
    have p := half_right (by omega : 12 ∣ 24*(D*n)) (by omega)
    rw [show 24*(D*n)/2 = 12*(D*n) by omega] at p
    exact p (h.at_mul hn _ (by decide)) c
  have p := half_right (by omega : 12 ∣ 12*(D*n)) (by omega)
  rw [show 12*(D*n)/2 = 6*(D*n) by omega] at p
  exact p (h.at_mul hn _ (by decide)) d

namespace Local

def Rule (f : Nat → Nat → Prop) (d t : Nat) : Prop :=
  f d t ↔ ¬ f d (t+3) ∧ ¬ f d (t+2) ∧
    (2 ∣ t → ¬ f (d/2) (t/2)) ∧ (3 ∣ t → ¬ f (d/3) (t/3))

def entry (x d t : Nat) := Z (d*x-t)

theorem rule {d t : Nat} (hd : 6 ∣ d) (large : t+3 ≤ d*x) : Rule (entry x) d t := by
  have ha : d/2*2 = d := Nat.div_mul_cancel (by omega)
  have hb : d/3*3 = d := Nat.div_mul_cancel (by omega)
  have a := congrArg (· * x) ha
  have b := congrArg (· * x) hb
  rw [Nat.mul_right_comm] at a b
  unfold Rule entry
  rw [back (Nat.dvd_mul_right_of_dvd hd _) large,
    show d*x/2 = d/2*x by omega,show d*x/3 = d/3*x by omega]

variable {f : Nat → Nat → Prop}

theorem nine (five : f 12 5) (seven : ¬ f 24 7)
    (a : Rule f 24 7) (b : Rule f 24 10) : f 24 9 := by
  simp [Rule] at a b
  grind only

theorem thirteen (five : f 12 5) (four : f 18 4) (seven : ¬ f 36 7)
    (a : Rule f 18 4) (b : Rule f 18 5)
    (c : Rule f 36 7) (d : Rule f 36 9) (e : Rule f 36 10)
    (g : Rule f 36 11) (h : Rule f 36 13) (i : Rule f 36 14)
    (j : Rule f 36 15) (k : Rule f 36 16) : f 36 13 := by
  simp [Rule] at a b c d e g h i j k
  grind only

theorem fourteen (one : ¬ f 2 1) (four : f 6 4)
    (seven : ¬ f 12 7) (eight : ¬ f 12 8) (low : f 18 4) (hit : f 36 13)
    (a : Rule f 6 3) (b : Rule f 6 4) (c : Rule f 12 7) (d : Rule f 12 10)
    (e : Rule f 18 4) (g : Rule f 18 7) (h : Rule f 18 8)
    (i : Rule f 18 9) (j : Rule f 18 10) (k : Rule f 18 11)
    (p : Rule f 36 13) (q : Rule f 36 14)
    (r : Rule f 36 16) (s : Rule f 36 17) (t : Rule f 36 18)
    (u : Rule f 36 19) (v : Rule f 36 20) (w : Rule f 36 21)
    (x : Rule f 36 22) (y : Rule f 36 23) (z : Rule f 36 24)
    (l : Rule f 36 25) (m : Rule f 36 26) (n : Rule f 36 27) (o : Rule f 36 28) :
    f 36 14 := by
  simp [Rule] at a b c d e g h i j k p q r s t u v w x y z l m n o
  grind only

end Local

theorem sparks (hx : 2 ≤ x) (one : ¬ Z (2*x-1))
    (four : ∀ m : Nat, m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 → Z (6*m*x-4)) :
    Z (36*x-14) ∧ Z (24*x-9) ∧ Z (36*x-13) := by
  let f := Local.entry x
  have a (t : Nat) (ht : t ≤ 9) : Local.Rule f 6 t :=
    Local.rule (by decide) (by omega)
  have b (t : Nat) (ht : t ≤ 21) : Local.Rule f 12 t :=
    Local.rule (by decide) (by omega)
  have d (t : Nat) (ht : t ≤ 33) : Local.Rule f 18 t :=
    Local.rule (by decide) (by omega)
  have e (t : Nat) (ht : t ≤ 45) : Local.Rule f 24 t :=
    Local.rule (by decide) (by omega)
  have g (t : Nat) (ht : t ≤ 69) : Local.Rule f 36 t :=
    Local.rule (by decide) (by omega)
  have six : f 6 4 := four 1 (by decide)
  have twelve : f 12 4 := four 2 (by decide)
  have mid : f 18 4 := four 3 (by decide)
  have before : ¬ f 12 7 := ((b 4 (by decide)).mp twelve).1
  have dark : ¬ f 12 8 := fun h => ((b 8 (by decide)).mp h).2.2.1 (by decide) six
  have five : f 12 5 := (b 5 (by decide)).mpr ⟨dark,before,by simp,by simp⟩
  have first : ¬ f 24 7 := ((e 4 (by decide)).mp (four 4 (by decide))).1
  have last : ¬ f 36 7 := ((g 4 (by decide)).mp (four 6 (by decide))).1
  have hit := Local.thirteen five mid last (d 4 (by decide)) (d 5 (by decide))
    (g 7 (by decide)) (g 9 (by decide)) (g 10 (by decide)) (g 11 (by decide))
    (g 13 (by decide)) (g 14 (by decide)) (g 15 (by decide)) (g 16 (by decide))
  have left := Local.fourteen (f := f) one six before dark mid hit
    (a 3 (by decide)) (a 4 (by decide)) (b 7 (by decide)) (b 10 (by decide))
    (d 4 (by decide)) (d 7 (by decide)) (d 8 (by decide)) (d 9 (by decide))
    (d 10 (by decide)) (d 11 (by decide)) (g 13 (by decide)) (g 14 (by decide))
    (g 16 (by decide)) (g 17 (by decide)) (g 18 (by decide)) (g 19 (by decide))
    (g 20 (by decide)) (g 21 (by decide)) (g 22 (by decide)) (g 23 (by decide))
    (g 24 (by decide)) (g 25 (by decide)) (g 26 (by decide)) (g 27 (by decide))
    (g 28 (by decide))
  exact ⟨left,Local.nine five first (e 7 (by decide)) (e 10 (by decide)),hit⟩

theorem NoLeft.gate (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3)
    (hn : 0 < n) : gateBit (12*(D*n)-10) = true := by
  have big : 2 ≤ D*n := by
    have p := Nat.mul_pos hd hn
    by_cases e : D*n = 1
    · have z := h n hn
      rw [e] at z
      exact False.elim (z (by decide +kernel))
    omega
  have force (m : Nat) (hm : 0 < m) : Z (6*m*(D*n)-4) := by
    have good := h.right_six hd bounded (Nat.mul_pos hm hn)
    have pos := Nat.le_mul_of_pos_left (D*n) hm
    rw [Nat.mul_left_comm D m,← Nat.mul_assoc] at good
    rw [Nat.mul_assoc 6] at good ⊢
    have one := h.at_mul hn (6*m) (by omega)
    have half := h.at_mul hn (3*m) (by omega)
    rw [Nat.mul_assoc] at one half
    have two : ¬ Z (6*(m*(D*n))-2) := by
      rw [show 6*(m*(D*n))-2 = 6*(m*(D*n))+1-3 by omega]
      exact Tracks.sub_v_ne (by decide) (by omega) good
    exact (at_four (by omega) (by omega) one two
      (by rwa [show 6*(m*(D*n))/2 = 3*(m*(D*n)) by omega])).1
  rw [gateBit_iff,show 3*(12*(D*n)-10)+16 = 36*(D*n)-14 by omega,
    show 2*(12*(D*n)-10)+11 = 24*(D*n)-9 by omega,
    show 3*(12*(D*n)-10)+17 = 36*(D*n)-13 by omega]
  exact sparks big (h.at_mul hn 2 (by decide)) (fun m hm => force m (by omega))

/-- The next three consecutive blockers start at most 72D+2 after
the initial index, including room for the three arbitrary seeds. -/
theorem NoLeft.sync (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    Rank.Sync 2 3 (72*D+2) (Rank.block 2 3 0) := by
  intro a
  let n := (a+30)/(72*D)+1
  have hn : 0 < n := Nat.succ_pos _
  have range : a+30 < 72*(D*n) ∧ 72*(D*n) ≤ a+30+72*D := by
    have e := Nat.div_add_mod (a+30) (72*D)
    have b := Nat.mod_lt (a+30) (by omega : 0 < 72*D)
    unfold n
    rw [← Nat.mul_assoc,Nat.mul_succ]
    omega
  have hit := h.gate hd bounded hn
  let m := 12*(D*n)-10
  have three : Rank.Reset 2 3 (Rank.block 2 3 0) (6*m+29) 3 := by
    rw [Rank.Observation.triple]
    simpa only [gateBit,m,Bool.and_eq_true,Nat.add_assoc,Nat.reduceAdd,and_assoc] using hit
  exact ((Rank.reset_iff (.inr ⟨rfl,rfl⟩ : Rank.Star 2 3)).mp three).extend
    (by unfold m; omega) (by unfold m; omega)

/-- Transfer the binary bound to all Grundy values. -/
theorem NoLeft.linear (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    PaperBound 2 3 (144*D+689) := by
  rw [show 144*D+689 = 2*(72*D+2)+685 by omega]
  exact Rank.bound_of_zero23 (h.sync hd bounded)

/-- A missing left progression reduces the uniform problem to a single
explicit candidate bound. If it fails, the projection weights diverge. -/
theorem NoLeft.dichotomy (h : NoLeft D) (hd : 0 < D) :
    (5 ∣ D ∧ Unbounded 2 3) ∨ PaperBound 2 3 (144*D+689) := by
  by_cases u : Unbounded 2 3
  · refine .inl ⟨?_,u⟩
    apply Classical.byContradiction
    intro good
    obtain ⟨r,hr,z⟩ := seed_of_unbounded good u
    exact h r (Nat.pos_of_mul_pos_left (by omega : 0 < D*r)) z
  exact .inr (h.linear hd u)

theorem NoLeft.coprime_bound (h : NoLeft D) (hd : ¬ 5 ∣ D) :
    PaperBound 2 3 (144*D+689) :=
  (h.dichotomy (by omega)).resolve_left fun q => hd q.1

theorem NoLeft.uniform_iff (h : NoLeft D) (hd : 0 < D) :
    (∃ c, PaperBound 2 3 c) ↔ ¬ Unbounded 2 3 := by
  constructor
  · exact fun bound u => OffsetGrid.no_bound (by decide) (by decide) (by decide) u bound
  exact fun bounded => ⟨_,h.linear hd bounded⟩

/-- Failure of the proposed linear bound for a single step prime to
five forces positive density of left hits on that progression. -/
theorem density_of_failure (hd : ¬ 5 ∣ D) (fails : ¬ PaperBound 2 3 (144*D+689)) :
    ∃ r, 1 < D*r ∧ Z (D*r-1) ∧ ∀ N,
      (N-r) / (15552 * (CoprimeSteps.radius D)^2 * (D*r-1)^2) ≤
        ShiftCover.count (fun y => Z (y-1)) D N := by
  have hit : ∃ r, 1 < D*r ∧ Z (D*r-1) := by
    by_cases small : D = 1
    · subst D
      exact ⟨2,by decide,by decide +kernel⟩
    apply Classical.byContradiction
    intro no
    have empty : NoLeft D := by
      intro r hr z
      exact no ⟨r,Nat.lt_of_lt_of_le (by omega : 1 < D) (Nat.le_mul_of_pos_right _ hr),z⟩
    exact fails (empty.coprime_bound hd)
  obtain ⟨r,pos,z⟩ := hit
  exact ⟨r,pos,z,left_coprime_density hd pos z⟩

end IMark.Long.Neighbours23.Reverse
