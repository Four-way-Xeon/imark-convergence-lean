import IMark.Research.Transfer14Single60LightBook14
import IMark.Research.Transfer14Single60LightBook23
import IMark.Research.Transfer14Single60Distance

/-!
# Interpretation of the three-level centre test

One of three possible rows carries a zero at 5n. The activated
sample columns depend on the common residue b modulo five.
-/

namespace IMark.Long.Train.Single60.Light

open Rank.Transfer.Check Tracks

structure Attempt (u v : Nat) where
  game : Rank.Star u v
  b : Nat
  t : Nat
  n : Nat
  C : Nat
  size : C = 36 ∨ C = 108 ∨ C = 216
  live : enabled u t
  row : coeff (target u t) = C
  align : b%5 = phase u t
  eq : 5*n = C*b+t
  zero : value u v (5*n) = 0
  failed : ¬ Located u v n

variable {u v n r t : Nat}

private theorem half (b : Nat) (hr : r < 12) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+4) (t/2) := by
  have h : ∀ i : Fin 12, coeff i.val = 2*coeff (i.val+4) := by decide +kernel
  have hs : coeff r = 2*coeff (r+4) := h ⟨r,hr⟩
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

private theorem third (b : Nat) (hr : r < 16) (hj : r%4 < 3) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (t/3) := by
  have h : ∀ i : Fin 16, i.val%4 < 3 → coeff i.val = 3*coeff (i.val+1) := by decide +kernel
  have hs : coeff r = 3*coeff (r+1) := h ⟨r,hr⟩ hj
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

namespace Attempt

variable (w : Attempt u v)

def env (a : Nat) :=
  if 8700 ≤ a then decide (w.b%5 = a-8700)
  else if 8200 ≤ a then decide (w.t = a-8200)
  else decide (value u v (heap w.b ((a-1)/512) ((a-1)%512)) = 0)

private theorem at_atom (hr : r < 16) (ht : t < 512) :
    w.env (atom r t) = decide (value u v (heap w.b r t) = 0) := by
  rw [env,ite_eq_right (by unfold atom; omega),ite_eq_right (by unfold atom; omega),
    show (atom r t-1)/512 = r by unfold atom; omega,
    show (atom r t-1)%512 = t by unfold atom; omega]

private theorem at_tag (ht : t < 360) : w.env (tag t) = decide (w.t = t) := by
  rw [env,ite_eq_right (by unfold tag; omega),ite_eq_left (by unfold tag; omega),
    show tag t-8200 = t by unfold tag; omega]

private theorem at_mode (q : Nat) : w.env (key q) = decide (w.b%5 = q) := by
  simp [env,key]

private theorem play (r t k : Nat) : Holds w.env (rule u v r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨hr,ht,hw⟩ := h
    have hu0 := w.game.pos.1
    have hv0 := w.game.pos.2
    have ha : v ≤ heap w.b r t := Nat.le_trans ht (Nat.le_add_left _ _)
    have e₂ : heap w.b r (t-u) = heap w.b r t-u := by unfold heap;omega
    have e₃ : heap w.b r (t-v) = heap w.b r t-v := by unfold heap;omega
    have eq := w.at_atom hr hw
    dsimp only
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := half (t := t) w.b h.2.1
      obtain ⟨c,eqt⟩ := third (t := t) w.b hr h.2.2
      simp only [holds_union,holds_pos,eq,w.at_atom hr (by omega : t-u < 512),
        w.at_atom hr (by omega : t-v < 512),decide_eq_true_eq,e₂,e₃]
      by_cases hp : value u v (heap w.b r t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : value u v (heap w.b r t-u) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value u v (heap w.b r t-v) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne hu0 hv0 ha hp hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · left;right
        rwa [ite_eq_left (a.mp he),holds_pos,w.at_atom (by omega) (by omega),decide_eq_true_eq,← eqh]
      right
      rwa [ite_eq_left (c.mp he),holds_pos,w.at_atom (by omega) (by omega),decide_eq_true_eq,← eqt]
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value u v (heap w.b r t) = 0
      · exact .inr (sub_u_ne hu0 (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value u v (heap w.b r t) = 0
      · exact .inr (sub_v_ne (by omega) ha hz)
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := half (t := t) w.b h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),← eqh,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value u v (heap w.b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,eqh⟩ := third (t := t) w.b hr h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (by omega),← eqh,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value u v (heap w.b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem selected_tag (i : Nat) (hi : i ≤ 360) (lt : w.t < i) :
    Holds w.env (choose u i) := by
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

private theorem pick_ok (t j : Nat) : Holds w.env (pick u t j) := by
  unfold pick
  split
  · rename_i h
    have hi : t < 360 := by unfold enabled at h; omega
    split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag hi,w.at_mode,
        decide_eq_true_eq,decide_eq_false_iff_not]
      by_cases e : w.t = t
      · exact .inr (e ▸ w.align)
      exact .inl e
    have small : target u t < 16 := by
      unfold target
      split
      · decide
      split <;> decide
    rw [holds_union,holds_neg,holds_pos,w.at_tag hi,w.at_atom small (by omega),
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.t = t
    · right
      subst t
      rw [heap,w.row,← w.eq]
      exact w.zero
    exact .inl e
  exact holds_top

private theorem test_ok (r i q : Nat) : Holds w.env (test u r i q) := by
  unfold test
  split
  · rename_i h
    obtain ⟨sel,hi,lim,_,res⟩ := h
    have hr : r < 16 := by simp at sel; omega
    rw [holds_union,holds_neg,holds_pos,w.at_mode,w.at_atom hr hi,
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases eq : w.b%5 = q
    · subst q
      right
      apply Classical.byContradiction
      intro z
      have tab : ∀ i : Fin 16, i.val ∈ [0,1,2,4,5,6] →
          12 ∣ coeff i.val ∧ factor i.val * coeff i.val = 216 ∧
          1 ≤ factor i.val ∧ factor i.val ≤ 18 := by decide +kernel
      obtain ⟨dv,prod,l,t⟩ := tab ⟨r,hr⟩ sel
      have hk : ∃ k, 2 ≤ k ∧ k ≤ 12 ∧ k*216 = 12*w.C := by
        rcases w.size with a|a|a
        · exact ⟨2,by decide,by decide,by omega⟩
        · exact ⟨6,by decide,by decide,by omega⟩
        exact ⟨12,by decide,by decide,by omega⟩
      obtain ⟨k,lo,up,scale⟩ := hk
      have small := w.live
      unfold enabled at small
      change 1 ≤ factor r at l
      change factor r ≤ 18 at t
      have enough := Nat.mul_le_mul lo l
      have cap := Nat.mul_le_mul up t
      have e : k*factor r*coeff r = 12*w.C := by rw [Nat.mul_assoc,prod,scale]
      exact w.failed (locate_sample w.game w.eq (by omega) dv e (by omega) (by omega)
        (column_bound (Nat.le_refl _) lim (by omega)) res z)
    exact .inl eq
  exact holds_top

theorem models (k : Nat) : Holds w.env (formula u v k) := by
  unfold formula part
  split
  · exact w.play _ _ _
  split
  · have h := w.live
    unfold enabled at h
    exact w.selected_tag _ (by decide) (by omega)
  split
  · exact w.pick_ok _ _
  exact w.test_ok _ _ _

include w in
theorem contradiction : False := by
  have g := w.game
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible w.models
  exact Game23.impossible w.models

end Attempt

end IMark.Long.Train.Single60.Light
