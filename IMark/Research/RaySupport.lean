import IMark.Research.RaySupportBook
import IMark.Research.RankLift
import IMark.Research.Density

/-!
# A residue criterion for pointwise convergence in the second starred game

Group the heaps into blocks `[5*n-1,5*n+3]`. Call a block deficient if
it contains fewer than two losing heaps. The pointwise criterion is
equivalent to the existence of arbitrarily late deficient blocks outside
the six residues `-1,0,1,2,4,6` modulo 27.

The forward restriction on deficits uses only the description of the
conditional tail. For the converse, a checked local contradiction
excludes each sufficiently late start of a run of losing multiples of
five. A run cannot be infinite since a heap can be divided by two.
-/

namespace IMark.Long.RaySupport

open Density Waves23 Tracks

/-- The potential block offsets of the exceptional rays. -/
def Special (n : Nat) : Prop :=
  n%27 = 26 ∨ n%27 = 0 ∨ n%27 = 1 ∨ n%27 = 2 ∨ n%27 = 4 ∨ n%27 = 6

def Supported (B : Nat) : Prop :=
  ∀ n, B ≤ n → ¬ Special n → window 2 3 (5*n-1) = 2

variable {b n : Nat}

private theorem event_mod (h : Rays.Law b) (hn : 9*b ≤ n) (he : Rays.event n) :
    27 ∣ n := by
  obtain ⟨d₁,h₁⟩ := (h.even n (by omega)).mp he
  obtain ⟨d₂,h₂⟩ := (h.even _ (by omega)).mp h₁
  have d₃ := ((h.even _ (by omega)).mp h₂).1
  omega

private theorem left_mod (h : Rays.Law b) (hn : 18*b ≤ n) (hl : L (5*n)) :
    n%27 = 0 ∨ n%27 = 1 := by
  have he : Rays.event (n/2) := by
    by_cases hd : 2 ∣ n
    · unfold Rays.event
      rwa [show 10*(n/2) = 5*n by omega]
    apply ((h.odd (n/2) (by omega)).mp _).1
    rwa [show 10*(n/2)+5 = 5*n by omega]
  have := event_mod h (by omega) he
  omega

private theorem right_mod (h : Rays.Law b) (hn : 36*b ≤ n) (hr : R (5*n)) :
    n%27 = 0 ∨ n%27 = 2 := by
  obtain ⟨hd,hl⟩ := (h.right n (by omega)).mp hr
  have := left_mod h (by omega) hl
  omega

theorem supported_of_law (h : Rays.Law b) : Supported (108*b) := by
  intro n hn hs
  have hb := h.pos
  unfold Special at hs
  have hl : ¬ L (5*n) := fun he => by have := left_mod h (by omega) he; omega
  have hr : ¬ R (5*n) := fun he => by have := right_mod h (by omega) he; omega
  have h₂ := (h.two n (by omega)).mpr ⟨hl,
    fun hd he => by have := right_mod h (by omega) he; omega,
    fun hd he => by have := left_mod h (by omega) he; omega⟩
  have h₃ := (h.three n (by omega)).mpr ⟨hr,
    fun hd he => by have := left_mod h (by omega) he; omega,
    fun hd he => by have := right_mod h (by omega) he; omega⟩
  unfold L Grid.leftBit at hl
  unfold R at hr
  simp [window, count, total, show 5*n-1+1 = 5*n by omega, mark, h.center n (by omega),
    hl, hr, h₂, h₃, Nat.add_assoc]

namespace Local

open Rank.Transfer.Check

/-- A hypothetical start of a new run at `5*m` far enough into a
tail obeying the restriction on deficient blocks. -/
structure Witness where
  B : Nat
  m : Nat
  law : ∀ n, B ≤ n → n ≤ 6*m+7 → ¬ Special n → window 2 3 (5*n-1) = 2
  large : 36*(B+20) ≤ m
  now : value 2 3 (5*m) = 0
  before : value 2 3 (5*m-5) ≠ 0

namespace Witness

variable (x : Witness) {r i j d e t : Nat}

private def coeff (r : Nat) := 2^(r/4) * 3^(r%4)
def center (r : Nat) := x.m*coeff r / 36
def heap (r i : Nat) := 5*x.center r+i-60
private abbrev Zero (r i : Nat) := value 2 3 (x.heap r i) = 0
private abbrev Hit (r i d : Nat) := d ∣ x.heap r i ∧ value 2 3 (x.heap r i/d) = 0

private def cell (k r i : Nat) :=
  if k = 0 then decide (x.Zero r i)
  else if k = 1 then decide (x.Hit r i 2)
  else if k = 2 then decide (x.Hit r i 3)
  else if i < 2 then decide (x.center r % 2 = i)
  else if i < 5 then decide (x.center r % 3 = i-2)
  else decide (x.center r % 27 = i-5)

def env (a : Nat) : Bool := x.cell ((a-1)/2048) (((a-1)/128)%16) ((a-1)%128)

private theorem cell_p (hr : r < 16) (hi : i < 128) (k : Nat) :
    x.env (p (r+16*k) i) = x.cell k r i := by
  unfold env p
  congr 1 <;> omega

private theorem val_p (hr : r < 16) (hi : i < 128) :
    x.env (p r i) = decide (x.Zero r i) := x.cell_p hr hi 0

private theorem val_gate (hr : r < 16) (hi : i < 128) (hd : d = 2 ∨ d = 3) :
    x.env (gate r d i) = decide (x.Hit r i d) := by
  rw [gate, x.cell_p hr hi]
  rcases hd with rfl|rfl <;> rfl

private theorem val_clk (hr : r < 16) (hd : d = 2 ∨ d = 3 ∨ d = 27) (he : e < d) :
    x.env (clk r d e) = decide (x.center r % d = e) := by
  unfold clk
  rw [show 48+r = r+16*3 by omega, x.cell_p hr (by split <;> first | omega | split <;> omega)]
  rcases hd with rfl|rfl|rfl
  · simp [cell, he]
  · simp [cell, show ¬ 2+e < 2 by omega, show 2+e < 5 by omega]
  · simp [cell, show ¬ 5+e < 2 by omega, show ¬ 5+e < 5 by omega]

private theorem height (r : Nat) : x.B+20 ≤ x.center r := by
  have hl : 0 < coeff r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_right x.m hl
  have := x.large
  unfold center
  omega

private theorem ceiling (hr : r < 16) : x.center r ≤ 6*x.m := by
  have h : ∀ r : Fin 16, coeff r.val ≤ 216 := by decide +kernel
  have hc : coeff r ≤ 216 := h ⟨r,hr⟩
  have := Nat.mul_le_mul_left x.m hc
  unfold center
  omega

private theorem to_parent (hr : r < 16) (hd : d = 2 ∨ d = 3) (ha : available r d) :
    x.center (parent r d) = x.center r / d := by
  have hmul : coeff r = coeff (parent r d)*d := by
    have test : ∀ r : Fin 16, ∀ d : Fin 4, (d.val = 2 ∨ d.val = 3) →
        available r.val d.val → coeff r.val = coeff (parent r.val d.val)*d.val := by
      decide +kernel
    exact test ⟨r,hr⟩ ⟨d,by omega⟩ hd ha
  unfold center
  rw [hmul, ← Nat.mul_assoc, Nat.div_div_eq_div_mul, Nat.mul_comm 36,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by omega : 0 < d)]

private theorem divides (hd : d = 2 ∨ d = 3) (r i : Nat) :
    d ∣ x.heap r i ↔ x.center r % d = i % d := by
  have := x.height r
  unfold heap
  rcases hd with rfl|rfl <;> omega

private theorem at_parent (hr : r < 16) (hd : d = 2 ∨ d = 3) (ha : available r d)
    (hi : d ∣ x.heap r i) :
    x.heap r i / d = x.heap (parent r d) (column i d) := by
  have := x.height r
  unfold heap column at *
  rw [x.to_parent hr hd ha]
  rcases hd with rfl|rfl <;> omega

private theorem truth (r : Nat) (hi : 21 ≤ i) :
    x.Zero r i ↔ ¬ x.Zero r (i-3) ∧ ¬ x.Zero r (i-2) ∧
      ¬ x.Hit r i 2 ∧ ¬ x.Hit r i 3 := by
  have := x.height r
  have hm : 3 ≤ x.heap r i := by unfold heap; omega
  unfold Zero
  rw [real_zero_iff (by decide) (by decide) hm,
    show x.heap r i-3 = x.heap r (i-3) by unfold heap; omega,
    show x.heap r i-2 = x.heap r (i-2) by unfold heap; omega]
  have hg : 0 ∈ divValues 2 3 (x.heap r i) ↔ x.Hit r i 2 ∨ x.Hit r i 3 := by
    refine ⟨gate_cases, ?_⟩
    rintro (⟨hd,hz⟩|⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
  rw [hg,not_or]

private theorem division_ok (hr : r < 16) (hi : 21 ≤ i ∧ i ≤ 99)
    (hd : d = 2 ∨ d = 3) (j : Nat) : Holds x.env (division r i d j) := by
  have gp := x.val_gate hr (by omega : i < 128) hd
  have gc := x.val_clk hr (Or.imp_right Or.inl hd) (Nat.mod_lt i (by omega : 0 < d))
  unfold division
  split
  · rw [holds_union, holds_neg, holds_neg, x.val_p hr (by omega), gp, decide_eq_false_iff_not,
      decide_eq_false_iff_not]
    have hh := x.truth r hi.1
    rcases hd with rfl | rfl <;> grind
  split
  · rw [holds_union, holds_neg, holds_pos, gp, gc, decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases h : x.Hit r i d
    · exact Or.inr ((x.divides hd r i).mp h.1)
    exact Or.inl h
  split
  · rename_i ha
    have hp : parent r d < 16 := by unfold parent; split <;> omega
    have hc : column i d < 128 := by unfold column; rcases hd with rfl|rfl <;> omega
    have eq : x.Hit r i d ↔ x.center r % d = i % d ∧ x.Zero (parent r d) (column i d) := by
      constructor
      · rintro ⟨dv,hz⟩
        exact ⟨(x.divides hd _ _).mp dv, by unfold Zero; rwa [x.at_parent hr hd ha dv] at hz⟩
      · rintro ⟨he,hz⟩
        have dv := (x.divides hd _ _).mpr he
        exact ⟨dv, by rwa [x.at_parent hr hd ha dv]⟩
    split <;> simp only [holds_union, holds_neg, holds_pos, gp, gc,
      x.val_p hp hc, decide_eq_true_eq, decide_eq_false_iff_not, eq] <;> grind
  exact holds_top

private theorem row_ok (hr : r < 16) (i j : Nat) : Holds x.env (row r i j) := by
  unfold row
  split
  · rename_i hi
    have hy := x.truth r hi.1
    have hp := x.val_p hr (by omega : i < 128)
    have h₂ := x.val_p hr (by omega : i-2 < 128)
    have h₃ := x.val_p hr (by omega : i-3 < 128)
    have g₂ := x.val_gate hr (by omega : i < 128) (.inl rfl)
    have g₃ := x.val_gate hr (by omega : i < 128) (.inr rfl)
    split
    · simp only [holds_union, holds_pos, hp, h₂, h₃, g₂, g₃, decide_eq_true_eq]
      grind
    split
    · simp only [holds_union, holds_neg, hp, h₂, decide_eq_false_iff_not]
      grind
    split
    · simp only [holds_union, holds_neg, hp, h₃, decide_eq_false_iff_not]
      grind
    split
    · exact x.division_ok hr hi (.inl rfl) _
    · exact x.division_ok hr hi (.inr rfl) _
  exact holds_top

private theorem clock_ok (hr : r < 16) (hd : d = 2 ∨ d = 3 ∨ d = 27) (i j : Nat) :
    Holds x.env (clock r d i j) := by
  unfold clock
  split
  · split
    · simp only [holds_union, holds_pos, x.val_clk hr (.inl rfl) (by decide : 0 < 2),
        x.val_clk hr (.inl rfl) (by decide : 1 < 2), decide_eq_true_eq]
      omega
    split
    · have h₃ : 3 = 2 ∨ 3 = 3 ∨ 3 = 27 := by decide
      simp only [holds_union, holds_pos, x.val_clk hr h₃ (by decide : 0 < 3),
        x.val_clk hr h₃ (by decide : 1 < 3), x.val_clk hr h₃ (by decide : 2 < 3),
        decide_eq_true_eq]
      omega
    exact holds_top
  split
  · rw [holds_union, holds_neg, holds_neg, x.val_clk hr hd (by omega),
      x.val_clk hr hd (by omega), decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  exact holds_top

private theorem inherit_ok (hr : r < 16) (hd : d = 2 ∨ d = 3)
    (hi : i < 27) (e : Nat) : Holds x.env (inherit r d i e) := by
  unfold inherit
  split
  · rename_i ha
    have hp : parent r d < 16 := by unfold parent; split <;> omega
    have hc : 27 = 2 ∨ 27 = 3 ∨ 27 = 27 := by decide
    rw [holds_union, holds_union, holds_neg, holds_neg, holds_pos,
      x.val_clk hp hc hi, x.val_clk hr (Or.imp_right Or.inl hd) ha.2, x.val_clk hr hc (by omega),
      decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_false_iff_not, x.to_parent hr hd ha.1]
    rcases hd with rfl | rfl <;> omega
  exact holds_top

private theorem link_ok (hr : r < 16) (i j : Nat) : Holds x.env (link r i j) := by
  unfold link
  split
  · rename_i hi
    split
    · rw [holds_union, holds_neg, holds_pos, x.val_clk hr (.inr (.inr rfl)) hi,
        x.val_clk hr (.inr (.inl rfl)) (by omega), decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    split
    · exact x.inherit_ok hr (.inl rfl) hi _
    · exact x.inherit_ok hr (.inr rfl) hi _
  exact holds_top

private theorem except_ok (hr : r < 16) (hi : i ≤ 95) (ht : t < 5) (hne : t ≠ j)
    (he : x.Zero r (i+t)) {k : Nat} (hk : t < k) : Holds x.env (except r i j k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [except]
    split
    · exact ih (by omega)
    rw [holds_union]
    by_cases eq : t = k
    · subst t
      left
      rwa [holds_pos, x.val_p hr (by omega), decide_eq_true_eq]
    exact Or.inr (ih (by omega))

private theorem remaining {a : Nat} (hw : window 2 3 a = 2) (j : Nat) :
    ∃ t, t < 5 ∧ t ≠ j ∧ value 2 3 (a+t) = 0 := by
  apply Classical.byContradiction
  intro no
  have le (i : Nat) (hi : i < 5) : mark 2 3 (a+i) ≤ if i = j then 1 else 0 := by
    unfold mark
    split
    · rename_i he
      rw [ite_eq_left (show i = j from Classical.byContradiction fun e => no ⟨i,hi,e,he⟩)]
      exact Nat.le_refl 1
    exact Nat.zero_le _
  have h₀ := le 0 (by decide)
  have h₁ := le 1 (by decide)
  have h₂ := le 2 (by decide)
  have h₃ := le 3 (by decide)
  have h₄ := le 4 (by decide)
  simp only [window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at hw h₀
  split at h₀ <;> split at h₁ <;> split at h₂ <;> split at h₃ <;> split at h₄ <;> omega

private theorem allowed_ok (hr : r < 16) (hi : i ≤ 95) (ht : t < 27) :
    x.env (allowed r i t) = true ↔ (x.center r+(i+1)/5-12)%27 = t := by
  have := x.height r
  rw [allowed, x.val_clk hr (.inr (.inr rfl)) (by omega), decide_eq_true_eq]
  omega

private theorem support_ok (hr : r < 16) (i j : Nat) : Holds x.env (support r i j) := by
  unfold support
  split
  · rename_i hi
    have hh := x.height r
    simp only [holds_union, holds_pos, x.allowed_ok hr hi.2.1 (by decide : 26 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 0 < 27), x.allowed_ok hr hi.2.1 (by decide : 1 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 2 < 27), x.allowed_ok hr hi.2.1 (by decide : 4 < 27),
      x.allowed_ok hr hi.2.1 (by decide : 6 < 27)]
    let n := x.center r+(i+1)/5-12
    by_cases hs : Special n
    · left
      unfold Special n at hs
      omega
    right
    have hw := x.law n (by unfold n; omega) (by have := x.ceiling hr; unfold n; omega) hs
    obtain ⟨t,ht,hne,he⟩ := remaining hw j
    apply x.except_ok hr hi.2.1 ht hne _ ht
    unfold Zero heap
    rwa [show 5*x.center r+(i+t)-60 = 5*n-1+t by unfold n; omega]
  exact holds_top

private theorem main : x.center 10 = x.m := by
  change x.m * 36 / 36 = x.m
  exact Nat.mul_div_cancel _ (by decide)

theorem models (a : Nat) : Holds x.env (input a) := by
  unfold input clause
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok (by omega) (by split <;> first | omega | split <;> omega) _ _
  split
  · exact x.link_ok (by omega) _ _
  split
  · exact x.support_ok (by omega) _ _
  split
  · rw [holds_pos,x.val_p (by decide) (by decide), decide_eq_true_eq, Zero, heap, x.main,
      Nat.add_sub_cancel]
    exact x.now
  rw [holds_neg,x.val_p (by decide) (by decide), decide_eq_false_iff_not, Zero, heap, x.main,
    show 5*x.m+55-60 = 5*x.m-5 by omega]
  exact x.before

end Witness
end Local

variable {B m : Nat}

/-- No start of a run is possible when all nearby off-residue blocks
are full. The window extends to six times the observed block index. -/
theorem previous (hm : 36*(B+20) ≤ m)
    (h : ∀ n, B ≤ n → n ≤ 6*m+7 → ¬ Special n → window 2 3 (5*n-1) = 2)
    (hz : value 2 3 (5*m) = 0) : value 2 3 (5*m-5) = 0 := by
  apply Classical.byContradiction
  intro he
  let x : Local.Witness := ⟨B,m,h,hm,hz,he⟩
  exact Local.impossible x.models

theorem no_center (hm : 72*(B+20) ≤ m)
    (h : ∀ n, B ≤ n → n ≤ 6*m+7 → ¬ Special n → window 2 3 (5*n-1) = 2) :
    value 2 3 (5*m) ≠ 0 := by
  intro he
  let t := 36*(B+20)
  have all (k) (hk : t+k ≤ m) : value 2 3 (5*(m-k)) = 0 := by
    induction k with
    | zero => exact he
    | succ k ih =>
      have hp := previous (m := m-k) (B := B) (by unfold t at hk; omega)
        (fun n hl hu => h n hl (by omega)) (ih (by omega))
      rwa [show 5*(m-(k+1)) = 5*(m-k)-5 by omega]
  have ht : 0 < t ∧ 2*t ≤ m := by unfold t; omega
  have h₁ := all (m-t) (by omega)
  have h₂ := all (m-2*t) (by omega)
  rw [show 5*(m-(m-t)) = 5*t by omega] at h₁
  rw [show 5*(m-(m-2*t)) = 2*(5*t) by omega] at h₂
  exact quotient_ne (.inl rfl) (by omega) h₂ h₁

/-- A losing multiple `5*m` forces a deficient block at a comparable
scale, away from the six exceptional residue classes. -/
theorem trigger (hm : 1440 ≤ m) (hz : value 2 3 (5*m) = 0) :
    ∃ n, m/72-20 ≤ n ∧ n ≤ 6*m+7 ∧ ¬ Special n ∧ window 2 3 (5*n-1) < 2 := by
  apply Classical.byContradiction
  intro no
  apply no_center (B := m/72-20) (by omega) _ hz
  intro n hl hu hs
  have hw := (window_info (Or.inr ⟨rfl,rfl⟩ : Row 2 3) (5*n-1)).1
  have hn : ¬ window 2 3 (5*n-1) < 2 := fun e => no ⟨n,hl,hu,hs,e⟩
  omega

theorem Supported.missing (h : Supported B) : Rays.NoFive := by
  refine ⟨5*(72*(B+20)), ?_⟩
  rintro _ hn ⟨m,rfl⟩
  exact no_center (m := m) (B := B) (Nat.le_of_mul_le_mul_left hn (by decide))
    (fun n hl _ => h n hl)

/-- No guesses and no distinguished heap inside a block occur in this
criterion. Only the number of losing heaps in each block is observed. -/
theorem failure_iff : ¬ Rank.Pointwise 2 3 ↔ ∃ B, Supported B := by
  constructor
  · intro hn
    obtain ⟨b,hb⟩ := Rank.Phase23.failure_iff_rays.mp hn
    exact ⟨108*b,supported_of_law hb⟩
  · rintro ⟨B,hB⟩
    exact Rank.Phase23.not_pointwise_iff.mpr hB.missing

theorem pointwise_iff : Rank.Pointwise 2 3 ↔
    ∀ B, ∃ n, B ≤ n ∧ ¬ Special n ∧ window 2 3 (5*n-1) < 2 := by
  constructor
  · intro hp B
    obtain ⟨_,hm,⟨m,rfl⟩,hz⟩ := Rank.Phase23.pointwise_iff.mp hp (5*(72*(B+20)))
    have lo : 72*(B+20) ≤ m := Nat.le_of_mul_le_mul_left hm (by decide : 0 < 5)
    have hm' : 1440 ≤ m := Nat.le_trans (Nat.mul_le_mul_left 72 (Nat.le_add_left 20 B)) lo
    clear hm
    obtain ⟨n,h₁,_,hs,hw⟩ := trigger hm' hz
    exact ⟨n,by omega,hs,hw⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨B,hB⟩ := failure_iff.mp hn
    obtain ⟨n,hl,hs,hw⟩ := h B
    have := hB n hl hs
    omega

end IMark.Long.RaySupport
