import IMark.Research.Transfer14Single60DeepBook
import IMark.Research.Transfer14Single60Distance

/-!
# Interpreting the exceptional-residue test

The 30 rows use 24,071 consecutive atom numbers. The proof checks
disjointness of the address intervals and the half- and third-column
bounds separately, before interpreting the game clauses.
-/

namespace IMark.Long.Train.Single60.Deep

open Rank.Transfer.Check Tracks

structure Attempt where
  b : Nat
  t : Nat
  n : Nat
  lo : 1296 ≤ t
  hi : t < 3240
  rare : t%108 = 65 ∨ t%108 = 70 ∨ t%108 = 97
  eq : 5*n = 1944*b+t
  zero : value 2 3 (5*n) = 0
  failed : ¬ Located 2 3 n

def heap (b r t : Nat) := coeff r*b+t

variable {r t i s : Nat}

private theorem disjoint (hr : r < 30) (hs : s < 30) (lt : r < s) :
    offset r+span r ≤ offset s := by
  have tab : ∀ a b : Fin 30, a.val < b.val → offset a.val+span a.val ≤ offset b.val :=
    by decide +kernel
  exact tab ⟨r,hr⟩ ⟨s,hs⟩ lt

private theorem separate (hr : r < 30) (ht : t < span r) (hs : s < 30)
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

private theorem size (hr : r < 30) (ht : t < span r) : atom r t < 27000 := by
  have tab : ∀ i : Fin 30, offset i.val+span i.val ≤ 24072 := by decide +kernel
  have h : offset r+span r ≤ 24072 := tab ⟨r,hr⟩
  unfold atom
  omega

private theorem half_size (hr : r < 24) (ht : t < span r) : t/2 < span (r+6) := by
  have tab : ∀ i : Fin 24, span i.val ≤ 2*span (i.val+6) := by decide +kernel
  have : span r ≤ 2*span (r+6) := tab ⟨r,hr⟩
  omega

private theorem third_size (hr : r < 30) (hj : r%6 < 5) (ht : t < span r) :
    t/3 < span (r+1) := by
  have tab : ∀ i : Fin 30, i.val%6 < 5 → span i.val ≤ 3*span (i.val+1) := by decide +kernel
  have : span r ≤ 3*span (r+1) := tab ⟨r,hr⟩ hj
  omega

private theorem half (b : Nat) (hr : r < 24) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+6) (t/2) := by
  have h : ∀ i : Fin 24, coeff i.val = 2*coeff (i.val+6) := by decide +kernel
  have hs : coeff r = 2*coeff (r+6) := h ⟨r,hr⟩
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

private theorem third (b : Nat) (hr : r < 30) (hj : r%6 < 5) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (t/3) := by
  have h : ∀ i : Fin 30, i.val%6 < 5 → coeff i.val = 3*coeff (i.val+1) := by decide +kernel
  have hs : coeff r = 3*coeff (r+1) := h ⟨r,hr⟩ hj
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

namespace Attempt

variable (w : Attempt)

open Classical in
noncomputable def env (a : Nat) : Bool :=
  if 29100 ≤ a then decide (w.b%5 = a-29100)
  else if 27000 ≤ a then decide (w.t = a-27000+1296)
  else decide (∃ r t, r < 30 ∧ t < span r ∧ atom r t = a ∧ value 2 3 (heap w.b r t) = 0)

open Classical in
private theorem at_atom (hr : r < 30) (ht : t < span r) :
    w.env (atom r t) = decide (value 2 3 (heap w.b r t) = 0) := by
  have safe := size hr ht
  rw [env,ite_eq_right (by omega),ite_eq_right (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨s,i,hs,hi,e,z⟩
    obtain ⟨rfl,rfl⟩ := separate hs hi hr ht e
    exact z
  exact fun z => ⟨r,t,hr,ht,rfl,z⟩

private theorem at_tag (hl : 1296 ≤ t) (hu : t < 3240) :
    w.env (tag t) = decide (w.t = t) := by
  rw [env,ite_eq_right (by unfold tag; omega),ite_eq_left (by unfold tag; omega),
    show tag t-27000+1296 = t by unfold tag; omega]

private theorem at_mode (q : Nat) : w.env (mode q) = decide (w.b%5 = q) := by
  simp [env,mode]

private theorem play (r t k : Nat) : Holds w.env (rule r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨hr,ht,hw⟩ := h
    have ha : 3 ≤ heap w.b r t := Nat.le_trans ht (Nat.le_add_left _ _)
    have e₂ : heap w.b r (t-2) = heap w.b r t-2 := by unfold heap;omega
    have e₃ : heap w.b r (t-3) = heap w.b r t-3 := by unfold heap;omega
    have eq := w.at_atom hr hw
    dsimp only
    split
    · rename_i h
      obtain ⟨a,u⟩ := half (t := t) w.b h.2.1
      obtain ⟨c,v⟩ := third (t := t) w.b hr h.2.2
      simp only [holds_union,holds_pos,eq,w.at_atom hr (by omega : t-2 < span r),
        w.at_atom hr (by omega : t-3 < span r),decide_eq_true_eq,e₂,e₃]
      by_cases hp : value 2 3 (heap w.b r t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : value 2 3 (heap w.b r t-2) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value 2 3 (heap w.b r t-3) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne (by decide) (by decide) ha hp hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · left;right
        rwa [ite_eq_left (a.mp he),holds_pos,w.at_atom (by omega) (half_size h.2.1 hw),decide_eq_true_eq,← u]
      right
      rwa [ite_eq_left (c.mp he),holds_pos,w.at_atom (by omega) (third_size hr h.2.2 hw),decide_eq_true_eq,← v]
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom hr (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · exact .inr (sub_u_ne (by decide) (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,eq,w.at_atom hr (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · exact .inr (sub_v_ne (by decide) ha hz)
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,u⟩ := half (t := t) w.b h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (half_size h.2.1 hw),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,u⟩ := third (t := t) w.b hr h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,w.at_atom (by omega) (third_size hr h.2.1 hw),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap w.b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem tags (k : Nat) (hk : k ≤ 18) (lt : w.t < 1296+108*k) :
    Holds w.env (someTag k) := by
  have h := w.lo
  have rem := w.rare
  induction k with
  | zero => omega
  | succ k ih =>
    rw [someTag]
    dsimp only
    rw [holds_union,holds_union,holds_union,holds_pos,holds_pos,holds_pos,
      w.at_tag (by omega) (by omega),w.at_tag (by omega) (by omega),
      w.at_tag (by omega) (by omega),decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
    by_cases e : w.t < 1296+108*k
    · exact .inr (ih (by omega) e)
    left
    omega

private theorem start_ok (t j : Nat) : Holds w.env (start t j) := by
  have eq := w.eq
  unfold start
  split
  · rename_i h
    split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag h.1 h.2,w.at_mode,
        decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    have wide : span 6 = 4049 := by decide +kernel
    rw [holds_union,holds_neg,holds_pos,w.at_tag h.1 h.2,
      w.at_atom (r := 6) (by decide) (by omega),decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.t = t
    · right
      subst t
      change value 2 3 (1944*w.b+w.t) = 0
      rw [← eq]
      exact w.zero
    exact .inl e
  exact holds_top

private theorem sample_ok (r i q : Nat) : Holds w.env (sample r i q) := by
  unfold sample
  split
  · rename_i h
    obtain ⟨a,j,hi,_,res⟩ := h
    have hr : r < 30 := by omega
    rw [holds_union,holds_neg,holds_pos,w.at_mode,w.at_atom hr hi,
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.b%5 = q
    · subst q
      right
      apply Classical.byContradiction
      intro z
      have tab : ∀ k : Fin 30, k.val/6 < 3 → k.val%6 < 5 →
          12 ∣ coeff k.val ∧ 6*factor k.val*coeff k.val = 12*1944 ∧
          2 ≤ 6*factor k.val ∧ 6*factor k.val ≤ 1944 := by decide +kernel
      obtain ⟨dv,f,l,u⟩ := tab ⟨r,hr⟩ a j
      exact w.failed (locate_sample (.inr ⟨rfl,rfl⟩) w.eq w.hi dv f l u
        (column_bound (Nat.le_refl _) hi (by decide)) res z)
    exact .inl e
  exact holds_top

theorem models (k : Nat) : Holds w.env (input k) := by
  unfold input clause
  split
  · exact w.play _ _ _
  split
  · exact w.tags _ (by decide) w.hi
  split
  · exact w.start_ok _ _
  split
  · exact w.sample_ok _ _ _
  exact holds_top

end Attempt

theorem exceptional {n : Nat} (hn : 260 ≤ n) (z : value 2 3 (5*n) = 0)
    (h : (5*n)%108 = 65 ∨ (5*n)%108 = 70 ∨ (5*n)%108 = 97) : Located 2 3 n := by
  apply Classical.byContradiction
  intro no
  let w : Attempt := ⟨(5*n-1296)/1944,1296+(5*n-1296)%1944,n,by omega,
    by omega,by omega,by omega,z,no⟩
  exact impossible w.models

end IMark.Long.Train.Single60.Deep
