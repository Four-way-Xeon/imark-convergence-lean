import IMark.Research.Transfer14RightTwentyClause
import IMark.Research.RankCuts
import IMark.Research.Tracks

/-!
# Reading the step-twenty certificate in the actual game

All twenty rows use the same nonnegative origin parameter. In the
boundary rows only the moves with represented destinations are used
to exclude zeros. The converse rule is used only in interior rows.
-/

namespace IMark.Long.RightTwenty

open Rank.Transfer.Check Tracks

def Near (x : Nat) : Prop := ∃ j,
  x ≤ 20*j+1+71 ∧ 20*j+1 ≤ 12*x+1023 ∧ value 2 3 (20*j+1) = 0

def heap (b r t : Nat) := coeff r*b+t

structure Attempt where
  b : Nat
  t : Nat
  x : Nat
  live : enabled t
  align : b%5 = phase t
  eq : x = 36*b+(t/2-t%2)
  zero : value 2 3 x = 0
  failed : ¬ Near x

variable {r t : Nat}

private theorem half (b : Nat) (hr : r < 16) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+4) (t/2) := by
  have h : ∀ i : Fin 16, coeff i.val = 2*coeff (i.val+4) := by decide +kernel
  have hs : coeff r = 2*coeff (r+4) := h ⟨r,hr⟩
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

private theorem third (b : Nat) (hr : r < 20) (hj : r%4 < 3) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (t/3) := by
  have h : ∀ i : Fin 20, i.val%4 < 3 → coeff i.val = 3*coeff (i.val+1) := by decide +kernel
  have hs : coeff r = 3*coeff (r+1) := h ⟨r,hr⟩ hj
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

namespace Attempt

variable (w : Attempt)

def env (a : Nat) :=
  if 20700 ≤ a then decide (w.b%5 = a-20700)
  else if 20500 ≤ a then decide (w.t = a-20500)
  else decide (value 2 3 (heap w.b ((a-1)/1024) ((a-1)%1024)) = 0)

private theorem at_atom (hr : r < 20) (ht : t < 1024) :
    w.env (atom r t) = decide (value 2 3 (heap w.b r t) = 0) := by
  rw [env,ite_eq_right (by unfold atom; omega),ite_eq_right (by unfold atom; omega),
    show (atom r t-1)/1024 = r by unfold atom; omega,
    show (atom r t-1)%1024 = t by unfold atom; omega]

private theorem at_tag (ht : t < 144) : w.env (tag t) = decide (w.t = t) := by
  rw [env,ite_eq_right (by unfold tag; omega),ite_eq_left (by unfold tag; omega),
    show tag t-20500 = t by unfold tag; omega]

private theorem at_mode (q : Nat) : w.env (mode q) = decide (w.b%5 = q) := by
  simp [env,mode]

private theorem play (r t k : Nat) : Holds w.env (rule 2 3 r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨hr,ht,hw⟩ := h
    have hu0 : 0 < 2 := by decide
    have hv0 : 2 < 3 := by decide
    have ha : 3 ≤ heap w.b r t := Nat.le_trans ht (Nat.le_add_left _ _)
    have e₂ : heap w.b r (t-2) = heap w.b r t-2 := by unfold heap;omega
    have e₃ : heap w.b r (t-3) = heap w.b r t-3 := by unfold heap;omega
    have eq := w.at_atom hr hw
    dsimp only
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := half (t := t) w.b h.2.1
      obtain ⟨c,eqt⟩ := third (t := t) w.b hr h.2.2
      simp only [holds_union,holds_pos,eq,w.at_atom hr (by omega : t-2 < 1024),
        w.at_atom hr (by omega : t-3 < 1024),decide_eq_true_eq,e₂,e₃]
      by_cases hp : value 2 3 (heap w.b r t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : value 2 3 (heap w.b r t-2) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value 2 3 (heap w.b r t-3) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne hu0 hv0 ha hp hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · left;right
        rwa [ite_eq_left (a.mp he),holds_pos,w.at_atom (by omega) (by omega),decide_eq_true_eq,← eqh]
      right
      rwa [ite_eq_left (c.mp he),holds_pos,w.at_atom (by omega) (by omega),decide_eq_true_eq,← eqt]
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · exact .inr (sub_u_ne hu0 (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · exact .inr (sub_v_ne (by omega) ha hz)
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := half (t := t) w.b h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),← eqh,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := third (t := t) w.b hr h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),← eqh,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem selected_tag (i : Nat) (hi : i ≤ 144) (lt : w.t < i) :
    Holds w.env (choose i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [choose]
    by_cases e : w.t = i
    · subst i
      rw [ite_eq_left w.live,holds_union,holds_pos,w.at_tag (by omega),decide_eq_true_eq]
      exact .inl rfl
    have prev := ih (by omega) (by omega)
    split
    · exact holds_union.mpr (.inr prev)
    exact prev

private theorem pick_ok (t j : Nat) : Holds w.env (pick t j) := by
  unfold pick
  split
  · rename_i h
    have hi : t < 144 := by unfold enabled at h; omega
    split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag hi,w.at_mode,
        decide_eq_true_eq,decide_eq_false_iff_not]
      by_cases e : w.t = t
      · exact .inr (e ▸ w.align)
      exact .inl e
    rw [holds_union,holds_neg,holds_pos,w.at_tag hi,w.at_atom (by decide) (by omega),
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.t = t
    · right
      subst t
      rw [heap,show coeff 9 = 36 by decide,← w.eq]
      exact w.zero
    exact .inl e
  exact holds_top

private theorem residue {c b i : Nat} (dv : 4 ∣ c) (rem : (c*(b%5)+i)%20 = 1) :
    (c*b+i)%20 = 1 := by
  obtain ⟨m,hm⟩ := dv
  have e : c*b = 20*(m*(b/5))+c*(b%5) := by
    have h := congrArg (c * ·) (Nat.div_add_mod b 5)
    rw [Nat.mul_add,← Nat.mul_assoc,show c*5 = 20*m by omega,Nat.mul_assoc] at h
    exact h.symm
  rw [e]
  omega

private theorem test_ok (r i q : Nat) : Holds w.env (test r i q) := by
  unfold test
  split
  · rename_i h
    obtain ⟨hr,low,high,dv,hi,_,res⟩ := h
    rw [holds_union,holds_neg,holds_neg,w.at_mode,w.at_atom hr hi,
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases eq : w.b%5 = q
    · subst q
      right
      intro z
      have a := residue dv res
      have b := Nat.mul_le_mul_right w.b low
      have c := Nat.mul_le_mul_right w.b high
      have live := w.live
      have row := w.eq
      unfold enabled at live
      unfold heap at z
      apply w.failed
      refine ⟨(coeff r*w.b+i)/20,by omega,by omega,?_⟩
      rwa [show 20*((coeff r*w.b+i)/20)+1 = coeff r*w.b+i by omega]
    exact .inl eq
  exact holds_top

theorem models (k : Nat) : Holds w.env (input k) := by
  unfold input part
  split
  · exact w.play _ _ _
  split
  · have h := w.live
    unfold enabled at h
    exact w.selected_tag _ (by decide) (by omega)
  split
  · exact w.pick_ok _ _
  exact w.test_ok _ _ _

end Attempt

end IMark.Long.RightTwenty
