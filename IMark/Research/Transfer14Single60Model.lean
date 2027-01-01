import IMark.Research.RankCuts
import IMark.Research.Transfer14Single60Clause
import IMark.Research.Transfer14FrontTripleModel

/-!
# Interpreting a candidate triple in the step-sixty test

The selected quotient rows have coefficients 216, 108, 72, 36, 12.
The last row is needed only in the first game. The corresponding
dilations of the progression index are 2, 4, 6, 12 and 36.
-/

namespace IMark.Long.Train.Single60

open Rank.Transfer.Check Tracks

def Hit (u v j : Nat) := value u v (60*j+24*u) ≠ 0

def Near (u v n : Nat) : Prop :=
  ∃ d m, d ∈ [2,4,6,12,36] ∧ n ≤ d*m+26 ∧ d*m ≤ n+12 ∧ Hit u v m

structure Witness (u v : Nat) where
  game : Rank.Star u v
  b : Nat
  t : Nat
  n : Nat
  lo : 24 ≤ t
  hi : t < 60
  eq : 5*n = 36*b+t
  zeros : Triple u v n
  failed : ¬ Near u v n

def heap (b r t : Nat) := coeff r*b+t

variable {u v r t : Nat}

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

namespace Witness

variable (w : Witness u v)

def env (a : Nat) :=
  if 8400 ≤ a then decide (w.b%5 = a-8400)
  else if 8200 ≤ a then decide (w.t = a-8200)
  else decide (value u v (heap w.b ((a-1)/512) ((a-1)%512)) = 0)

private theorem at_atom (hr : r < 16) (ht : t < 512) :
    w.env (atom r t) = decide (value u v (heap w.b r t) = 0) := by
  rw [env,ite_eq_right (by unfold atom; omega),ite_eq_right (by unfold atom; omega),
    show (atom r t-1)/512 = r by unfold atom; omega,
    show (atom r t-1)%512 = t by unfold atom; omega]

private theorem at_tag (ht : t < 60) : w.env (tag t) = decide (w.t = t) := by
  rw [env,ite_eq_right (by unfold tag; omega),ite_eq_left (by unfold tag; omega),
    show tag t-8200 = t by unfold tag; omega]

private theorem at_mode (q : Nat) : w.env (mode q) = decide (w.b%5 = q) := by
  simp [env,mode]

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

private theorem tags (k : Nat) (hk : k ≤ 36) (lt : w.t < 24+k) :
    Holds w.env (someTag k) := by
  have := w.lo
  induction k with
  | zero => omega
  | succ k ih =>
    rw [someTag,holds_union,holds_pos,w.at_tag (by omega),decide_eq_true_eq]
    by_cases e : w.t = 24+k
    · exact .inl e
    exact .inr (ih (by omega) (by omega))

private theorem start_ok (t j : Nat) : Holds w.env (start t j) := by
  have eq := w.eq
  unfold start
  split
  · split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag (by omega),w.at_mode,
        decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag (by omega),
        w.at_atom (r := 5) (by decide) (by omega),decide_eq_true_eq,decide_eq_false_iff_not]
      by_cases ht : w.t = t
      · right
        change value u v (36*w.b+(t+5*(j-1))) = 0
        have cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases cases with rfl|rfl|rfl
        · rw [show 36*w.b+(t+5*(1-1)) = 5*w.n by omega]
          exact w.zeros.1.1
        · rw [show 36*w.b+(t+5*(2-1)) = 5*(w.n+1) by omega]
          exact w.zeros.1.2
        rw [show 36*w.b+(t+5*(3-1)) = 5*(w.n+2) by omega]
        exact w.zeros.2
      exact .inl ht
    exact holds_top
  exact holds_top

private theorem location {i : Nat} (hr : selected u r)
    (size : dilate r*i ≤ 1008+23*dilate r)
    (res : (coeff r*(w.b%5)+i)%60 = 24*u) :
    ∃ d m, d ∈ [2,4,6,12,36] ∧ w.n ≤ d*m+26 ∧ d*m ≤ w.n+12 ∧
      heap w.b r i = 60*m+24*u := by
  have g := w.game
  have eq := w.eq
  have lo := w.lo
  have hi := w.hi
  unfold Rank.Star at g
  refine ⟨dilate r,heap w.b r i/60,?_⟩
  unfold heap
  rcases hr with rfl|rfl|rfl|rfl|⟨rfl,one⟩
  all_goals simp [dilate,coeff] at size res ⊢ <;> omega

private theorem sample_ok (r i q : Nat) : Holds w.env (sample u r i q) := by
  unfold sample
  dsimp only
  split
  · rename_i h
    obtain ⟨sel,hi,_,size,res⟩ := h
    have hr : r < 16 := by unfold selected at sel; omega
    rw [holds_union,holds_neg,holds_pos,w.at_mode,w.at_atom hr hi,
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases eq : w.b%5 = q
    · subst q
      obtain ⟨d,m,mem,l,u,e⟩ := w.location sel size res
      right
      rw [e]
      exact Classical.byContradiction fun z => w.failed ⟨d,m,mem,l,u,z⟩
    exact .inl eq
  exact holds_top

theorem models (k : Nat) : Holds w.env (input u v k) := by
  unfold input clause
  split
  · exact w.play _ _ _
  split
  · exact w.tags _ (by decide) w.hi
  split
  · exact w.start_ok _ _
  exact w.sample_ok _ _ _

end Witness
end IMark.Long.Train.Single60
