import IMark.Research.RayGridBook
import IMark.Research.RayBalance

/-!
# A local phase forced by slow-growth avoidance

At a sufficiently divisible losing centre, a grid of tests on its
quotients selects one of the two phases centred at residues 2 or 3.
It also determines each of the first three positions of the five
related quotient sequences. No assumptions on later guesses are made.
-/

namespace IMark.Long.RayGrid

open Density Tracks RayBalance

/-- Only a bounded neighbourhood of each centre is tested. -/
def Near (m : Nat) := ∀ n, m ≤ n+4 → n ≤ m+3 → ¬ Slow n

def Box (m k : Nat) := ∀ i j, i+j ≤ k → Near (m / 2^i / 3^j)

/-- The three initial positions are 5m−2, 5m−1 and 5m. -/
def Frame (m s : Nat) : Prop :=
  ∀ i, i < 3 → (value 2 3 (5*m+i-2) = 0 ↔ fits s i)

def Chosen (m s : Nat) : Prop :=
  Frame m s ∧ Frame (m/2) (3*s) ∧ Frame (m/3) (2*s) ∧
  Frame (m/4) (9*s) ∧ Frame (m/6) (6*s) ∧ Frame (m/9) (4*s)

namespace Local

open Rank.Transfer.Check RayBalance.Local

structure Witness where
  m : Nat
  pos : 0 < m
  aligned : 6^7 ∣ m
  law : Box m 5
  now : value 2 3 (5*m) = 0
  fail : ∀ s, s = 2 ∨ s = 3 → ¬ Chosen m s

namespace Witness

variable (x : Witness) {r i j k t : Nat}

def den (r : Nat) := 2^(r/7) * 3^(r%7)
def center (r : Nat) := x.m / den r
def heap (r i : Nat) := 5*x.center r+i-66
private abbrev Zero (r i : Nat) := value 2 3 (x.heap r i) = 0

def env (a : Nat) : Bool :=
  let r := (a-1)/128
  let t := (a-1)%128
  if r < 80 then decide (x.Zero r t)
  else decide (window 2 3 (x.heap (r-80) t) ≠ 2)

private theorem val_p (hr : r < 49) (hi : i < 128) :
    x.env (p r i) = decide (x.Zero r i) := by
  simp only [env,p,show (1+128*r+i-1)/128 = r by omega,
    show (1+128*r+i-1)%128 = i by omega,ite_eq_left (by omega : r < 80)]

private theorem val_lost (hr : r < 49) (hi : i < 128) :
    x.env (lost r i) = decide (window 2 3 (x.heap r i) ≠ 2) := by
  simp only [env,lost,p,show (1+128*(80+r)+i-1)/128 = 80+r by omega,
    show (1+128*(80+r)+i-1)%128 = i by omega,ite_eq_right (by omega : ¬80+r < 80)]
  rw [show 80+r-80 = r by omega]

private theorem div36 (hr : r < 49) (hd : depth r ≤ 5) : 36 ∣ x.center r := by
  have facts : ∀ r : Fin 49, depth r.val ≤ 5 → den r.val*36 ∣ 6^7 := by decide +kernel
  have hv : den r * 36 ∣ 6^7 := facts ⟨r,hr⟩ hd
  exact Nat.dvd_div_of_mul_dvd (Nat.dvd_trans hv x.aligned)

private theorem height (hr : r < 49) (hd : depth r ≤ 5) : 36 ≤ x.center r := by
  have facts : ∀ r : Fin 49, depth r.val ≤ 5 → 0 < den r.val ∧ den r.val ≤ 6^7 := by
    decide +kernel
  have hv : 0 < den r ∧ den r ≤ 6^7 := facts ⟨r,hr⟩ hd
  have hp : 0 < x.center r :=
    Nat.div_pos (Nat.le_trans hv.2 (Nat.le_of_dvd x.pos x.aligned)) hv.1
  exact Nat.le_of_dvd hp (x.div36 hr hd)

private theorem half_eq (hr : r < 49) :
    x.center (r+7) = x.center r / 2 := by
  have facts : ∀ r : Fin 49, den (r.val+7) = den r.val*2 := by decide +kernel
  unfold center
  rw [facts ⟨r,hr⟩,Nat.div_div_eq_div_mul]

private theorem third_eq (hr : r < 49) (hd : depth r ≤ 5) :
    x.center (r+1) = x.center r / 3 := by
  have facts : ∀ r : Fin 49, depth r.val ≤ 5 → den (r.val+1) = den r.val*3 := by decide +kernel
  have he : den (r+1) = den r*3 := facts ⟨r,hr⟩ hd
  unfold center
  rw [he,Nat.div_div_eq_div_mul]

private theorem half_ok (hr : r < 49) (hd : depth r ≤ 5) (hi : i ≤ 126) :
    x.env (half r i) = decide (value 2 3 (x.heap r i/2) = 0) := by
  have := x.div36 hr hd
  have := x.height hr hd
  unfold depth at hd
  rw [half,x.val_p (by omega) (by omega)]
  unfold Zero
  rw [show x.heap (r+7) ((i+66)/2) = x.heap r i / 2 by unfold heap;rw [x.half_eq hr];omega]

private theorem third_ok (hr : r < 49) (hd : depth r ≤ 5) (hi : i ≤ 126) :
    x.env (third r i) = decide (value 2 3 (x.heap r i/3) = 0) := by
  have := x.div36 hr hd
  have := x.height hr hd
  rw [third,x.val_p (by unfold depth at hd;omega) (by omega)]
  unfold Zero
  rw [show x.heap (r+1) ((i+132)/3) = x.heap r i / 3 by unfold heap;rw [x.third_eq hr hd];omega]

private theorem play_ok (hr : r < 49) (hd : depth r ≤ 5) (i j : Nat) :
    Holds x.env (play r i j) := by
  unfold play
  split
  · rename_i hi
    have hm := x.height hr hd
    have hv := x.div36 hr hd
    have hlo : 3 ≤ x.heap r i := by unfold heap; omega
    have he₁ : x.heap r i-2 = x.heap r (i-2) := by unfold heap; omega
    have he₂ : x.heap r i-3 = x.heap r (i-3) := by unfold heap; omega
    have hp := x.val_p hr (by omega : i < 128)
    split
    · unfold exposure
      simp only [holds_union, holds_pos,hp,x.val_p hr (by omega : i-2 < 128),
        x.val_p hr (by omega : i-3 < 128), decide_eq_true_eq]
      by_cases a : x.Zero r i
      · exact Or.inl (Or.inl (Or.inl (Or.inl a)))
      by_cases b : x.Zero r (i-2)
      · exact Or.inl (Or.inl (Or.inl (Or.inr b)))
      by_cases c : x.Zero r (i-3)
      · exact Or.inl (Or.inl (Or.inr c))
      have hg := gate_of_ne (by decide : 0 < 2) (by decide : 2 < 3) hlo a
        (by rw [he₂];exact c) (by rw [he₁];exact b)
      rcases gate_cases hg with ⟨he,hz⟩|⟨he,hz⟩
      · left
        right
        rw [ite_eq_left (by unfold heap at he;omega : i%2=0),holds_pos,
          x.half_ok hr hd hi.2,decide_eq_true_eq]
        exact hz
      · right
        rw [ite_eq_left (by unfold heap at he;omega : i%3=0),holds_pos,
          x.third_ok hr hd hi.2,decide_eq_true_eq]
        exact hz
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.val_p hr (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases h : x.Zero r i
      · right
        unfold Zero
        rw [← he₁]
        exact sub_u_ne (by decide) (by omega) h
      exact Or.inl h
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.val_p hr (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases h : x.Zero r i
      · right
        unfold Zero
        rw [← he₂]
        exact sub_v_ne (by decide) (by omega) h
      exact Or.inl h
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.half_ok hr hd hi.2,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases h : x.Zero r i
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [show 2*(x.heap r i/2) = x.heap r i by unfold heap;omega]
      exact Or.inl h
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.third_ok hr hd hi.2,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases h : x.Zero r i
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [show 3*(x.heap r i/3) = x.heap r i by unfold heap;omega]
      exact Or.inl h
    exact holds_top
  exact holds_top

private theorem except_ok (hr : r < 49) (hi : i ≤ 122) (ht : t < 5) (hne : t ≠ j)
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

private theorem not_ne_iff {a b : Nat} : (¬ a ≠ b) ↔ a = b :=
  ⟨Classical.byContradiction, fun h no => no h⟩

private theorem shortage_ok (hr : r < 49) (hd : depth r ≤ 5) (i j : Nat) : Holds x.env (shortage r i j) := by
  unfold shortage
  split
  · rename_i hi
    have := x.height hr hd
    have hl := x.val_lost hr (by omega : i < 128)
    split
    · rw [holds_union, holds_pos, hl, decide_eq_true_eq]
      by_cases he : window 2 3 (x.heap r i) = 2
      · right
        obtain ⟨t,ht,hne,hz⟩ := remaining he j
        apply x.except_ok hr hi.2.1 ht hne _ ht
        unfold Zero
        rwa [show x.heap r (i+t) = x.heap r i+t by unfold heap; omega]
      exact Or.inl he
    split
    · rename_i hj
      rw [holds_union, holds_union, holds_neg, holds_neg, holds_neg, hl, x.val_p hr (by omega),
        x.val_p hr (by omega), decide_eq_false_iff_not, decide_eq_false_iff_not,
        decide_eq_false_iff_not, not_ne_iff]
      by_cases hx : x.Zero r (i+(j-10)/5)
      · by_cases hy : x.Zero r (i+(j-10)%5)
        · left
          left
          unfold Zero at hx hy
          rw [show x.heap r (i+(j-10)/5) = x.heap r i + (j-10)/5 by unfold heap; omega] at hx
          rw [show x.heap r (i+(j-10)%5) = x.heap r i + (j-10)%5 by unfold heap; omega] at hy
          exact full_of_two (by omega) hj.2.2 hx hy
        exact Or.inr hy
      exact Or.inl (Or.inr hx)
    exact holds_top
  exact holds_top

private theorem step_ok (hr : r < 49) (hd : depth r ≤ 5) (i j : Nat) :
    Holds x.env (step r i j) := by
  simp only [step]
  split
  · rename_i hi
    have hs : r-1 < 49 := by omega
    have hsd : depth (r-1) ≤ 5 := by unfold depth at *;omega
    have hq := x.third_eq hs hsd
    rw [show r-1+1 = r by omega] at hq
    have hsv := x.div36 hs hsd
    have hv := x.div36 hr hd
    have hm := x.height hr hd
    let n := x.center r+i/5-13
    have ha : x.heap r i = 5*n-1 := by unfold heap n;omega
    have hb : x.heap (r-1) (3*i-130+5*j) = 5*(3*n+j)-1 := by unfold heap n;omega
    have hn : Near (x.center r) := by
      unfold center den
      rw [← Nat.div_div_eq_div_mul]
      exact x.law _ _ hd
    have htest : ¬ Slow n := hn n (by unfold n;omega) (by unfold n;omega)
    have hres : 3 ≤ n%9 := by unfold n;omega
    have hpos : 0 < n := by unfold n;omega
    rw [holds_union,holds_pos,holds_neg,x.val_lost hr (by omega),
      x.val_lost hs (by omega),decide_eq_true_eq,decide_eq_false_iff_not,not_ne_iff,ha,hb]
    by_cases hp : hits n = 2
    · right
      have hg : Rule n := rule_of_growth hpos (fun h h' => Nat.le_of_not_gt fun e =>
        htest ⟨h,h',e⟩)
      exact hg hres hp j (by omega)
    exact Or.inl hp
  exact holds_top

private theorem cell_ok (hr : r < 49) (s : Nat) (hi : i < 3)
    (h : ¬ Holds x.env (wrong r s i)) :
    value 2 3 (5*x.center r+i-2) = 0 ↔ fits s i := by
  have ep : x.env (p r (64+i)) = decide (value 2 3 (5*x.center r+i-2) = 0) := by
    rw [x.val_p hr (by omega)]
    unfold Zero
    rw [show x.heap r (64+i) = 5*x.center r+i-2 by unfold heap;omega]
  unfold wrong at h
  split at h
  · rw [holds_neg,ep,decide_eq_false_iff_not] at h
    exact iff_of_true (Classical.byContradiction h) (by assumption)
  rw [holds_pos,ep,decide_eq_true_eq] at h
  exact iff_of_false h (by assumption)

private theorem bad_ok (hr : r < 49) {s : Nat} (h : ¬ Holds x.env (bad r s)) :
    Frame (x.center r) s := by
  simp only [bad,holds_union,not_or] at h
  intro i hi
  apply x.cell_ok hr s hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact h.1.1
  · exact h.1.2
  exact h.2

private theorem main : x.center 0 = x.m := Nat.div_one _

private theorem different_ok (s : Nat) (hs : s = 2 ∨ s = 3) :
    Holds x.env (different s) := by
  apply Classical.byContradiction
  intro h
  simp only [different,holds_union,not_or] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₂⟩,h₃⟩,h₄⟩,h₆⟩,h₉⟩ := h
  apply x.fail s hs
  have hm := x.bad_ok (r := 0) (by decide) h₀
  rw [x.main] at hm
  exact ⟨hm, x.bad_ok (r := 7) (by decide) h₂, x.bad_ok (r := 1) (by decide) h₃,
    x.bad_ok (r := 14) (by decide) h₄, x.bad_ok (r := 8) (by decide) h₆,
    x.bad_ok (r := 2) (by decide) h₉⟩

theorem models (z : Nat) : Holds x.env (input z) := by
  unfold input part
  split
  · split
    · exact x.play_ok (by omega) (by assumption) _ _
    exact holds_top
  split
  · split
    · exact x.shortage_ok (by omega) (by assumption) _ _
    exact holds_top
  split
  · split
    · exact x.step_ok (by omega) (by assumption) _ _
    exact holds_top
  split
  · rw [holds_pos,x.val_p (by decide) (by decide),decide_eq_true_eq]
    unfold Zero heap
    rw [x.main,Nat.add_sub_cancel]
    exact x.now
  split
  · exact x.different_ok _ (.inl rfl)
  exact x.different_ok _ (.inr rfl)

end Witness
end Local

/-- The two levels of the phase assignment, selected by the true values
and the local count tests. -/
theorem choose {m : Nat} (hm : 0 < m) (ha : 6^7 ∣ m)
    (h : Box m 5) (hz : value 2 3 (5*m) = 0) :
    ∃ s, (s = 2 ∨ s = 3) ∧ Chosen m s := by
  apply Classical.byContradiction
  intro no
  let x : Local.Witness := ⟨m,hm,ha,h,hz,fun s hs he => no ⟨s,hs,he⟩⟩
  exact Local.impossible x.models

end IMark.Long.RayGrid
