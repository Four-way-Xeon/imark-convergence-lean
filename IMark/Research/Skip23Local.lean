import IMark.Research.Skip23Book
import IMark.Research.ThreeBridge23

/-!
# Recovery of a missing observation

Write B(n) for two losing heaps at offsets −2 and +2. Write E(n)
for a losing heap at one of +12 and +22. If 288 divides positive x,
B(27x), E(27x), E(3x), and E(x) imply a zero at 9x+12. Three other
observations at 3x can each replace E(x).
-/

namespace IMark.Long.Skip23

open GrowthLadder23 ThreeBridge23 Tracks

def Strong (x : Nat) := Both x ∧ Extra x

def Spare (x : Nat) :=
  value 2 3 (x-18) = 0 ∨ value 2 3 (x+2) = 0 ∨ value 2 3 (x+18) = 0

namespace Local

open Rank.Transfer.Check

def heap (b r t : Nat) := scale r*b+t-60
def env (b a : Nat) := decide (value 2 3 (heap b ((a-1)/128) ((a-1)%128)) = 0)

variable {r t : Nat} (b : Nat)

private theorem at_atom (r : Nat) (ht : t < 128) :
    env b (atom r t) = decide (value 2 3 (heap b r t) = 0) := by
  unfold env atom
  rw [show (1+128*r+t-1)/128=r by omega,show (1+128*r+t-1)%128=t by omega]

private theorem half (hr : r < 30) (ha : 3 ≤ heap b r t) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+6) (30+t/2) := by
  have h : ∀ i : Fin 30, scale i.val = 2*scale (i.val+6) := by decide +kernel
  have hs : scale r = 2*scale (r+6) := h ⟨r,hr⟩
  unfold heap at ha ⊢
  rw [hs,Nat.mul_assoc] at ha ⊢
  omega

private theorem third (hr : r < 36) (hj : r%6 < 5) (ha : 3 ≤ heap b r t) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (40+t/3) := by
  have h : ∀ i : Fin 36, i.val%6 < 5 → scale i.val = 3*scale (i.val+1) := by decide +kernel
  have hs : scale r = 3*scale (r+1) := h ⟨r,hr⟩ hj
  unfold heap at ha ⊢
  rw [hs,Nat.mul_assoc] at ha ⊢
  omega

private theorem play (hb : 0 < b) (r t k : Nat) : Holds (env b) (rule r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨hr,ht,hw,hmin⟩ := h
    have ha : 3 ≤ heap b r t := by
      have := Nat.le_mul_of_pos_right (scale r) hb
      unfold heap
      omega
    have e₂ : heap b r (t-2) = heap b r t-2 := by unfold heap;omega
    have e₃ : heap b r (t-3) = heap b r t-3 := by unfold heap;omega
    have eq := at_atom b r hw
    dsimp only
    split
    · rename_i h
      obtain ⟨a,u⟩ := half (t := t) b h.2.1 ha
      obtain ⟨c,v⟩ := third (t := t) b hr h.2.2 ha
      simp only [holds_union,holds_pos,eq,at_atom b r (by omega : t-2 < 128),
        at_atom b r (by omega : t-3 < 128),decide_eq_true_eq,e₂,e₃]
      by_cases hp : value 2 3 (heap b r t) = 0
      · exact .inl (.inl (.inl (.inl hp)))
      by_cases hu : value 2 3 (heap b r t-2) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value 2 3 (heap b r t-3) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne (by decide) (by decide) ha hp hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · left;right
        rwa [ite_eq_left (a.mp he),holds_pos,at_atom b _ (by omega),decide_eq_true_eq,← u]
      right
      rwa [ite_eq_left (c.mp he),holds_pos,at_atom b _ (by omega),decide_eq_true_eq,← v]
    split
    · rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · exact .inr (sub_u_ne (by decide) (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · exact .inr (sub_v_ne (by decide) ha hz)
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,u⟩ := half (t := t) b h.2.1 ha
      rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,u⟩ := third (t := t) b hr h.2.1 ha
      rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem outside {x : Nat} (hx : 0 < x) (eq : x = 288*b)
    (hb : Strong (27*x)) (he : Extra (3*x)) (h : Extra x ∨ Spare (3*x))
    (miss : value 2 3 (9*x+12) ≠ 0) (k : Nat) : Holds (env b) (boundary k) := by
  have e₀ : ∀ t, heap b 0 t = 7776*b+t-60 := fun _ => rfl
  have e₁ : ∀ t, heap b 1 t = 2592*b+t-60 := fun _ => rfl
  have e₂ : ∀ t, heap b 2 t = 864*b+t-60 := fun _ => rfl
  have e₃ : ∀ t, heap b 3 t = 288*b+t-60 := fun _ => rfl
  unfold boundary
  split
  · rw [holds_pos,at_atom b _ (by decide),decide_eq_true_eq,e₀,
      show 7776*b+58-60=27*x-2 by omega]
    exact hb.1.1
  split
  · rw [holds_pos,at_atom b _ (by decide),decide_eq_true_eq,e₀,
      show 7776*b+62-60=27*x+2 by omega]
    exact hb.1.2
  split
  · rw [holds_union,holds_pos,holds_pos,at_atom b _ (by decide),at_atom b _ (by decide),
      decide_eq_true_eq,decide_eq_true_eq,e₀,e₀,
      show 7776*b+72-60=27*x+12 by omega,show 7776*b+82-60=27*x+22 by omega]
    exact hb.2
  split
  · rw [holds_union,holds_pos,holds_pos,at_atom b _ (by decide),at_atom b _ (by decide),
      decide_eq_true_eq,decide_eq_true_eq,e₂,e₂,
      show 864*b+72-60=3*x+12 by omega,show 864*b+82-60=3*x+22 by omega]
    exact he
  split
  · unfold Extra Spare at h
    simp only [holds_union,holds_pos,at_atom b 3 (by decide : 72 < 128),
      at_atom b 3 (by decide : 82 < 128),at_atom b 2 (by decide : 42 < 128),
      at_atom b 2 (by decide : 62 < 128),at_atom b 2 (by decide : 78 < 128),
      decide_eq_true_eq,e₂,e₃,show 288*b+72-60=x+12 by omega,
      show 288*b+82-60=x+22 by omega,show 864*b+42-60=3*x-18 by omega,
      show 864*b+62-60=3*x+2 by omega,show 864*b+78-60=3*x+18 by omega,or_assoc] at h ⊢
    exact h
  split
  · rw [holds_neg,at_atom b _ (by decide),decide_eq_false_iff_not,e₁,
      show 2592*b+72-60=9*x+12 by omega]
    exact miss
  exact holds_top

theorem repair {x : Nat} (hx : 0 < x) (eq : x = 288*b)
    (hb : Strong (27*x)) (he : Extra (3*x)) (h : Extra x ∨ Spare (3*x)) :
    value 2 3 (9*x+12) = 0 := by
  apply Classical.byContradiction
  intro miss
  apply impossible (f := env b)
  intro n
  unfold input
  dsimp only
  split
  · exact outside b hx eq hb he h miss _
  exact play b (by omega) _ _ _

end Local

theorem repair {x : Nat} (hx : 0 < x) (hd : 288 ∣ x)
    (hb : Strong (27*x)) (he : Extra (3*x)) (h : Extra x ∨ Spare (3*x)) :
    value 2 3 (9*x+12) = 0 := by
  obtain ⟨b,eq⟩ := hd
  exact Local.repair b hx eq hb he h

end IMark.Long.Skip23
