import IMark.Research.ThreeBridge23Book
import IMark.Research.GrowthPath23

/-!
# Two extra observations recover two ternary levels in the {2,3} game

Losing heaps at distance two on either side of 9x and one further
losing heap near each of 3x and 9x force the same two-sided pattern
at 3x and x. The 3x conclusion even supplies a new boundary observation.
-/

namespace IMark.Long.ThreeBridge23

open GrowthLadder23 Tracks

/-- One losing heap to the right, with either of two offsets. -/
def Extra (n : Nat) : Prop :=
  value 2 3 (n+12) = 0 ∨ value 2 3 (n+22) = 0

/-- Boundary hypothesis needed only at the largest centre. -/
def End (n : Nat) : Prop := Both n ∧ (value 2 3 (n-18) = 0 ∨ Extra n)

/-- The strengthened conclusion at the intermediate centre. -/
def Interior (n : Nat) : Prop :=
  Both n ∧ value 2 3 (n-18) = 0 ∧ value 2 3 (n+12) = 0

theorem Interior.boundary {n : Nat} (h : Interior n) : End n :=
  ⟨h.1,.inl h.2.1⟩

namespace Local

open Rank.Transfer.Check

def scale (r : Nat) := 2^(3-r/4) * 3^(3-r%4)
def heap (b r t : Nat) := scale r*b+t
def env (b a : Nat) := decide (value 2 3 (heap b ((a-1)/512) ((a-1)%512)) = 0)

variable {r t : Nat} (b : Nat)

private theorem at_atom (r : Nat) (ht : t < 512) :
    env b (atom r t) = decide (value 2 3 (heap b r t) = 0) := by
  unfold env atom
  rw [show (1+512*r+t-1)/512=r by omega,show (1+512*r+t-1)%512=t by omega]

private theorem half (hr : r < 12) :
    (2 ∣ heap b r t ↔ 2 ∣ t) ∧ heap b r t/2 = heap b (r+4) (t/2) := by
  have h : ∀ i : Fin 12, scale i.val = 2*scale (i.val+4) := by decide +kernel
  have hs : scale r = 2*scale (r+4) := h ⟨r,hr⟩
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

private theorem third (hr : r < 16) (hj : r%4 < 3) :
    (3 ∣ heap b r t ↔ 3 ∣ t) ∧ heap b r t/3 = heap b (r+1) (t/3) := by
  have h : ∀ i : Fin 16, i.val%4 < 3 → scale i.val = 3*scale (i.val+1) := by decide +kernel
  have hs : scale r = 3*scale (r+1) := h ⟨r,hr⟩ hj
  unfold heap
  rw [hs,Nat.mul_assoc]
  omega

theorem play (r t k : Nat) : Holds (env b) (rule r t k) := by
  unfold rule
  split
  · rename_i h
    obtain ⟨hr,ht,hw⟩ := h
    have ha : 3 ≤ heap b r t := Nat.le_trans ht (Nat.le_add_left _ _)
    have e₂ : heap b r (t-2) = heap b r t-2 := by unfold heap;omega
    have e₃ : heap b r (t-3) = heap b r t-3 := by unfold heap;omega
    have eq := at_atom b r hw
    dsimp only
    split
    · rename_i h
      obtain ⟨a,u⟩ := half (t := t) b h.2.1
      obtain ⟨c,v⟩ := third (t := t) b hr h.2.2
      simp only [holds_union,holds_pos,eq,at_atom b r (by omega : t-2 < 512),
        at_atom b r (by omega : t-3 < 512),decide_eq_true_eq,e₂,e₃]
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
      obtain ⟨a,u⟩ := half (t := t) b h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · right
        apply quotient_ne (.inl rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    split
    · rename_i h
      obtain ⟨a,u⟩ := third (t := t) b hr h.2.1
      rw [holds_union,holds_neg,holds_neg,eq,at_atom b _ (by omega),← u,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value 2 3 (heap b r t) = 0
      · right
        apply quotient_ne (.inr rfl) (by omega)
        rwa [Nat.mul_div_cancel' (a.mpr h.2.2)]
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem outside {x : Nat} (hx : x = 24*b+24)
    (hb : End (9*x)) (he : Extra (3*x)) (hf : ¬ (Both x ∧ Interior (3*x)))
    (k : Nat) : Holds (env b) (boundary k) := by
  have h₀ : ∀ t, heap b 0 t = 216*b+t := fun _ => rfl
  have h₁ : ∀ t, heap b 1 t = 72*b+t := fun _ => rfl
  have h₂ : ∀ t, heap b 2 t = 24*b+t := fun _ => rfl
  unfold boundary
  split
  · rw [holds_pos,at_atom b _ (by decide),decide_eq_true_eq,h₀,
      show 216*b+214=9*x-2 by omega]
    exact hb.1.1
  split
  · rw [holds_pos,at_atom b _ (by decide),decide_eq_true_eq,h₀,
      show 216*b+218=9*x+2 by omega]
    exact hb.1.2
  split
  · rw [holds_union,holds_pos,holds_pos,at_atom b _ (by decide),at_atom b _ (by decide),
      decide_eq_true_eq,decide_eq_true_eq,h₁,h₁,
      show 72*b+84=3*x+12 by omega,show 72*b+94=3*x+22 by omega]
    exact he
  split
  · simp only [holds_union,holds_pos,at_atom b 0 (by decide : 198 < 512),
      at_atom b 0 (by decide : 228 < 512),at_atom b 0 (by decide : 238 < 512),
      decide_eq_true_eq,h₀,show 216*b+198=9*x-18 by omega,
      show 216*b+228=9*x+12 by omega,show 216*b+238=9*x+22 by omega,or_assoc]
    exact hb.2
  split
  · simp only [holds_union,holds_neg,at_atom b 2 (by decide : 22 < 512),
      at_atom b 2 (by decide : 26 < 512),at_atom b 1 (by decide : 70 < 512),
      at_atom b 1 (by decide : 74 < 512),at_atom b 1 (by decide : 54 < 512),
      at_atom b 1 (by decide : 84 < 512),decide_eq_false_iff_not,h₁,h₂,
      show 24*b+22=x-2 by omega,show 24*b+26=x+2 by omega,
      show 72*b+70=3*x-2 by omega,show 72*b+74=3*x+2 by omega,
      show 72*b+54=3*x-18 by omega,show 72*b+84=3*x+12 by omega]
    unfold Both Interior at hf
    unfold Both at hf
    grind only
  exact holds_top

theorem descent {x : Nat} (hx : x = 24*b+24)
    (hb : End (9*x)) (he : Extra (3*x)) : Both x ∧ Interior (3*x) := by
  apply Classical.byContradiction
  intro hf
  apply impossible (f := env b)
  intro i
  unfold input
  dsimp only
  split
  · exact outside b hx hb he hf _
  exact play b _ _ _

end Local

variable {x N : Nat}

/-- A four-observation test at 3x and 9x. No bound on x is imposed. -/
theorem descend (hx : 0 < x) (hd : 24 ∣ x)
    (hb : End (9*x)) (he : Extra (3*x)) : Both x ∧ Interior (3*x) := by
  obtain ⟨q,hq⟩ := hd
  exact Local.descent (q-1) (by omega) hb he

def level (x j : Nat) := 3^j*x

theorem step (x j : Nat) : level x (j+1) = 3*level x j := by
  unfold level
  rw [Nat.pow_succ',Nat.mul_assoc]

/-- One endpoint and one extra observation at each intermediate level suffice.
The intermediate levels recover all four losing heaps, including both boundary
observations at offsets -18 and +12. -/
theorem descend_levels (hx : 0 < x) (hd : 24 ∣ x)
    (hb : End (level x (N+2))) (he : ∀ j, j ≤ N → Extra (level x (j+1))) :
    Both x ∧ ∀ j, j ≤ N → Interior (level x (j+1)) := by
  induction N with
  | zero =>
    have h := he 0 (by decide)
    rw [step,step,← Nat.mul_assoc] at hb
    rw [step] at h
    simp only [level,Nat.pow_zero,Nat.one_mul] at hb h
    obtain ⟨a,c⟩ := descend hx hd hb h
    refine ⟨a,fun j hj => ?_⟩
    rw [show j=0 by omega,step]
    simpa [level] using c
  | succ n ih =>
    have h := he (n+1) (by omega)
    rw [step,step,← Nat.mul_assoc] at hb
    rw [step] at h
    have hl : 0 < level x (n+1) := Nat.mul_pos (Nat.pow_pos (by decide)) hx
    have dl : 24 ∣ level x (n+1) := Nat.dvd_mul_left_of_dvd hd _
    have c := (descend hl dl hb h).2
    rw [← step] at c
    obtain ⟨a,d⟩ := ih c.boundary (fun j hj => he j (by omega))
    refine ⟨a,fun j hj => ?_⟩
    by_cases eq : j=n+1
    · rw [eq]
      exact c
    exact d j (by omega)

/-- Failure at the bottom forces a missed observation somewhere in the chain. -/
theorem obstruction (hx : 0 < x) (hd : 24 ∣ x)
    (hb : End (level x (N+2))) (hf : ¬ Both x) :
    ∃ j, j ≤ N ∧ ¬ Extra (level x (j+1)) := by
  apply Classical.byContradiction
  intro h
  apply hf
  apply (descend_levels hx hd hb ?_).1
  intro j hj
  exact Classical.byContradiction fun hn => h ⟨j,hj,hn⟩

end IMark.Long.ThreeBridge23
