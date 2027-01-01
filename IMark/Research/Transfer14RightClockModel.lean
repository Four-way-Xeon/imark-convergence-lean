import IMark.Research.Transfer14RightClockClause
import IMark.Research.Sparse
import IMark.Research.Tracks

/-!
# Interpreting a repeated sample window

There are no assumptions about convergence. The opening is recomputed
by kernel reduction. At each interior vertex both division tests use
the exact residues of its current origin.
-/

namespace IMark.Long.PeriodClock

open Rank.Transfer.Check Tracks

def Agree (X : Nat) := ∀ t, 1221 ≤ t → t ≤ 4441 → t%20 = 1 →
  (value 2 3 (X+t) = 0 ↔ value 2 3 t = 0)

structure Attempt (m : Nat) where
  b : Nat
  big : 30 ≤ b
  small : m < 2
  copy : Agree (modulus*b+residue m)

def heap (m b r t : Nat) := coeff r*b+phase m r+t-30

variable {m b r t i s : Nat}

private theorem disjoint (hr : r < 63) (hs : s < 63) (lt : r < s) :
    offset r+span r ≤ offset s := by
  have tab : ∀ a b : Fin 63, a.val < b.val → offset a.val+span a.val ≤ offset b.val :=
    by decide +kernel
  exact tab ⟨r,hr⟩ ⟨s,hs⟩ lt

private theorem separate (hr : r < 63) (ht : t < span r) (hs : s < 63)
    (hi : i < span s) (e : atom r t = atom s i) : r = s ∧ t = i := by
  unfold atom at e
  by_cases l : r < s
  · have := disjoint hr hs l
    omega
  by_cases u : s < r
  · have := disjoint hs hr u
    omega
  have a : r = s := by omega
  subst s
  omega

private theorem origin_large (hb : 30 ≤ b) (hr : r < 63) : 30 ≤ coeff r*b := by
  have all : ∀ j : Fin 63, 0 < coeff j.val := by decide +kernel
  exact Nat.le_trans hb (Nat.le_mul_of_pos_left _ (all ⟨r,hr⟩))

private theorem half (hm : m < 2) (hb : 30 ≤ b) (a : active r) (ht : t < span r) :
    (2 ∣ heap m b r t ↔ 2 ∣ phase m r+t) ∧
    heap m b r t/2 = heap m b (r+7) (halfCol m r t) ∧ halfCol m r t < span (r+7) := by
  have table : ∀ j : Fin 2, ∀ i : Fin 56, active i.val →
      coeff i.val = 2*coeff (i.val+7) ∧ phase j.val i.val/2 = phase j.val (i.val+7) ∧
      span i.val+32 ≤ 2*span (i.val+7) := by decide +kernel
  obtain ⟨e,q,le⟩ := table ⟨m,hm⟩ ⟨r,a.1⟩ a
  change coeff r = 2*coeff (r+7) at e
  change phase m r/2 = phase m (r+7) at q
  change span r+32 ≤ 2*span (r+7) at le
  have large := origin_large hb (by unfold active at a; omega : r+7 < 63)
  unfold heap halfCol
  rw [e,Nat.mul_assoc]
  omega

private theorem third (hm : m < 2) (hb : 30 ≤ b) (a : active r) (ht : t < span r) :
    (3 ∣ heap m b r t ↔ 3 ∣ phase m r+t) ∧
    heap m b r t/3 = heap m b (r+1) (thirdCol m r t) ∧ thirdCol m r t < span (r+1) := by
  have table : ∀ j : Fin 2, ∀ i : Fin 56, active i.val →
      coeff i.val = 3*coeff (i.val+1) ∧ phase j.val i.val/3 = phase j.val (i.val+1) ∧
      span i.val+63 ≤ 3*span (i.val+1) := by decide +kernel
  obtain ⟨e,q,le⟩ := table ⟨m,hm⟩ ⟨r,a.1⟩ a
  change coeff r = 3*coeff (r+1) at e
  change phase m r/3 = phase m (r+1) at q
  change span r+63 ≤ 3*span (r+1) at le
  have large := origin_large hb (by unfold active at a; omega : r+1 < 63)
  unfold heap thirdCol
  rw [e,Nat.mul_assoc]
  omega

set_option maxHeartbeats 5000000 in
private theorem initial {t : Nat} (ht : t < 4442) :
    opening.testBit t = true ↔ value 2 3 t = 0 := by
  have z := Sparse.base_sound (u := 2) (v := 3) (n := 4442) (x := opening)
    (by decide) (by decide) (by decide +kernel)
  simpa only [Nat.zero_add] using z t ht

namespace Attempt

variable (w : Attempt m)

open Classical in
noncomputable def env (a : Nat) : Bool :=
  decide (∃ r t, r < 63 ∧ t < span r ∧ atom r t = a ∧ value 2 3 (heap m w.b r t) = 0)

open Classical in
private theorem at_atom (hr : r < 63) (ht : t < span r) :
    w.env (atom r t) = decide (value 2 3 (heap m w.b r t) = 0) := by
  unfold env
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨s,i,hs,hi,e,z⟩
    obtain ⟨rfl,rfl⟩ := separate hs hi hr ht e
    exact z
  exact fun z => ⟨r,t,hr,ht,rfl,z⟩

private theorem play (r t k : Nat) : Holds w.env (rule m r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨act,ht,hw⟩ := h
    have hr : r < 63 := Nat.lt_trans act.1 (by decide)
    have hb := origin_large w.big hr
    have ha : 3 ≤ heap m w.b r t := by unfold heap; omega
    obtain ⟨hal,u,hs⟩ := half w.small w.big act hw
    obtain ⟨thr,v,ts⟩ := third w.small w.big act hw
    have e₂ : heap m w.b r (t-2) = heap m w.b r t-2 := by unfold heap;omega
    have e₃ : heap m w.b r (t-3) = heap m w.b r t-3 := by unfold heap;omega
    have eq := w.at_atom hr hw
    dsimp only
    split
    · simp only [holds_union,holds_pos,eq,w.at_atom hr (by omega : t-2 < span r),
        w.at_atom hr (by omega : t-3 < span r),decide_eq_true_eq,e₂,e₃]
      by_cases hp : value 2 3 (heap m w.b r t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : value 2 3 (heap m w.b r t-2) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value 2 3 (heap m w.b r t-3) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne (by decide) (by decide) ha hp hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · left;right
        rwa [ite_eq_left (hal.mp he),holds_pos,w.at_atom (by unfold active at act; omega) hs,decide_eq_true_eq,← u]
      right
      rwa [ite_eq_left (thr.mp he),holds_pos,w.at_atom (by unfold active at act; omega) ts,decide_eq_true_eq,← v]
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom hr (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap m w.b r t) = 0
      · exact .inr (sub_u_ne (by decide) (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom hr (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap m w.b r t) = 0
      · exact .inr (sub_v_ne (by decide) ha hz)
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by unfold active at act; omega) hs,← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap m w.b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (hal.mpr h.2)]
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by unfold active at act; omega) ts,← v,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap m w.b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (thr.mpr h.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem sample_ok (t : Nat) : Holds w.env (sample t) := by
  unfold sample
  split
  · rename_i h
    obtain ⟨lo,hi,rem⟩ := h
    have span0 : span 0 = 4660 := by decide
    have bit := w.at_atom (r := 0) (by decide) (t := t+30) (by omega)
    have pos : heap m w.b 0 (t+30) = modulus*w.b+residue m+t := by
      unfold heap
      rw [show coeff 0 = modulus by decide,show phase m 0 = residue m by
        unfold phase factor; simp]
      omega
    have read := w.copy t lo hi rem
    have truth := initial (by omega : t < 4442)
    rw [pos] at bit
    split
    · rename_i yes
      rw [holds_pos,bit,decide_eq_true_eq]
      exact read.mpr (truth.mp yes)
    rename_i no
    rw [holds_neg,bit,decide_eq_false_iff_not]
    exact fun z => no (truth.mpr (read.mp z))
  exact holds_top

theorem models (n : Nat) : Holds w.env (input m n) := by
  unfold input
  dsimp only
  split
  · exact w.sample_ok _
  exact w.play _ _ _

end Attempt

end IMark.Long.PeriodClock
