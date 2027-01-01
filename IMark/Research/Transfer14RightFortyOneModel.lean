import IMark.Research.Transfer14RightFortyOneClause
import IMark.Research.Tracks

/-!
# Interpreting every column of the 60m+41 certificate

The row coefficient times the row factor is 3456. The sampled
coefficients are multiples of twelve, so their factors divide 288.
The absolute position error is controlled after clearing the factor
of sixty, independently of the size of the input centre.
-/

namespace IMark.Long.RightFortyOne

open Rank.Transfer.Check Tracks

def Hit (m : Nat) := value 2 3 (60*m+41) = 0

instance : DecidablePred Hit := fun _ => by unfold Hit; infer_instance

def Located (n : Nat) := ∃ d m, d ∣ 288 ∧ 0 < d ∧ d ≤ 288 ∧
  2*n ≤ d*m+311 ∧ d*m ≤ 2*n+316 ∧ Hit m

structure Attempt where
  b : Nat
  t : Nat
  n : Nat
  lo : 144 ≤ t
  hi : t < 288
  eq : 5*n = 144*b+t
  zero : value 2 3 (5*n) = 0
  failed : ¬ Located n

private theorem locate_column {b n t c d i : Nat}
    (lo : 144 ≤ t) (hi : t < 288) (eq : 5*n = 144*b+t)
    (div : 12 ∣ c) (prod : d*c = 3456) (small : d ∣ 288)
    (pos : 0 < d) (cap : d ≤ 288) (width : i < 2*c+96)
    (res : (c*(b%5)+i)%60 = 41) (z : value 2 3 (c*b+i) = 0) : Located n := by
  obtain ⟨k,hk⟩ := div
  have rem : (c*b+i)%60 = 41 := by
    have e : c*b = 60*(k*(b/5))+c*(b%5) := by
      have h := congrArg (c * ·) (Nat.div_add_mod b 5)
      rw [Nat.mul_add,← Nat.mul_assoc,show c*5 = 60*k by omega,Nat.mul_assoc] at h
      exact h.symm
    rw [e]
    omega
  let m := (c*b+i)/60
  have e : c*b+i = 60*m+41 := by unfold m; omega
  rw [e] at z
  have line := congrArg (d * ·) e
  rw [Nat.mul_add,← Nat.mul_assoc,prod,Nat.mul_add,Nat.mul_left_comm d 60,
    Nat.mul_comm d 41] at line
  have room := Nat.mul_le_mul_left d (by omega : i ≤ 2*c+95)
  rw [Nat.mul_add,Nat.mul_left_comm d 2,prod,Nat.mul_comm d 95] at room
  exact ⟨d,m,small,pos,cap,by omega,by omega,z⟩

def heap (b r t : Nat) := coeff r*b+t

variable {r t i s : Nat}

private theorem disjoint (hr : r < 32) (hs : s < 32) (lt : r < s) :
    offset r+span r ≤ offset s := by
  have tab : ∀ a b : Fin 32, a.val < b.val → offset a.val+span a.val ≤ offset b.val :=
    by decide +kernel
  exact tab ⟨r,hr⟩ ⟨s,hs⟩ lt

private theorem separate (hr : r < 32) (ht : t < span r) (hs : s < 32)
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

private theorem size (hr : r < 32) (ht : t < span r) : atom r t < 27000 := by
  have tab : ∀ i : Fin 32, offset i.val+span i.val ≤ 23473 := by decide +kernel
  have h : offset r+span r ≤ 23473 := tab ⟨r,hr⟩
  unfold atom
  omega

private theorem half_size (hr : r < 28) (ht : t < span r) : t/2 < span (r+4) := by
  have tab : ∀ i : Fin 28, span i.val ≤ 2*span (i.val+4) := by decide +kernel
  have : span r ≤ 2*span (r+4) := tab ⟨r,hr⟩
  omega

private theorem third_size (hr : r < 32) (hj : r%4 < 3) (ht : t < span r) :
    t/3 < span (r+1) := by
  have tab : ∀ i : Fin 32, i.val%4 < 3 → span i.val ≤ 3*span (i.val+1) := by decide +kernel
  have : span r ≤ 3*span (r+1) := tab ⟨r,hr⟩ hj
  omega

private theorem half (b : Nat) (hr : r < 28) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+4) (t/2) := by
  have h : ∀ i : Fin 28, coeff i.val = 2*coeff (i.val+4) := by decide +kernel
  have hs : coeff r = 2*coeff (r+4) := h ⟨r,hr⟩
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

private theorem third (b : Nat) (hr : r < 32) (hj : r%4 < 3) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (t/3) := by
  have h : ∀ i : Fin 32, i.val%4 < 3 → coeff i.val = 3*coeff (i.val+1) := by decide +kernel
  have hs : coeff r = 3*coeff (r+1) := h ⟨r,hr⟩ hj
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

namespace Attempt

variable (w : Attempt)

open Classical in
noncomputable def env (a : Nat) : Bool :=
  if 29100 ≤ a then decide (w.b%5 = a-29100)
  else if 27000 ≤ a then decide (w.t = a-27000)
  else decide (∃ r t, r < 32 ∧ t < span r ∧ atom r t = a ∧ value 2 3 (heap w.b r t) = 0)

open Classical in
private theorem at_atom (hr : r < 32) (ht : t < span r) :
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

private theorem at_tag (hl : 144 ≤ t) (hu : t < 288) :
    w.env (tag t) = decide (w.t = t) := by
  rw [env,ite_eq_right (by unfold tag; omega),ite_eq_left (by unfold tag; omega),
    show tag t-27000 = t by unfold tag; omega]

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

private theorem tags (k : Nat) (hk : k ≤ 144) (lt : w.t < 144+k) :
    Holds w.env (someTag k) := by
  have h := w.lo
  induction k with
  | zero => omega
  | succ k ih =>
    rw [someTag,holds_union,holds_pos,w.at_tag (by omega) (by omega),decide_eq_true_eq]
    by_cases e : w.t < 144+k
    · exact .inr (ih (by omega) e)
    exact .inl (by omega)

private theorem start_ok (t j : Nat) : Holds w.env (start t j) := by
  have eq := w.eq
  unfold start
  split
  · rename_i h
    split
    · rw [holds_union,holds_neg,holds_pos,w.at_tag h.1 h.2,w.at_mode,
        decide_eq_true_eq,decide_eq_false_iff_not]
      omega
    have wide : span 13 = 384 := by decide +kernel
    rw [holds_union,holds_neg,holds_pos,w.at_tag h.1 h.2,
      w.at_atom (r := 13) (by decide) (by omega),decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases e : w.t = t
    · right
      subst t
      change value 2 3 (144*w.b+w.t) = 0
      rw [← eq]
      exact w.zero
    exact .inl e
  exact holds_top

private theorem sample_ok (r i q : Nat) : Holds w.env (sample r i q) := by
  unfold sample
  split
  · rename_i h
    obtain ⟨hr,dv,hi,_,res⟩ := h
    rw [holds_union,holds_neg,holds_neg,w.at_mode,w.at_atom hr hi,
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases e : w.b%5 = q
    · subst q
      right
      intro z
      have tab : ∀ k : Fin 32, 12 ∣ coeff k.val →
          factor k.val*coeff k.val = 3456 ∧ factor k.val ∣ 288 ∧
          0 < factor k.val ∧ factor k.val ≤ 288 := by decide +kernel
      obtain ⟨f,small,l,u⟩ := tab ⟨r,hr⟩ dv
      exact w.failed (locate_column w.lo w.hi w.eq dv f small l u hi res z)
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
  exact w.sample_ok _ _ _

end Attempt

end IMark.Long.RightFortyOne
