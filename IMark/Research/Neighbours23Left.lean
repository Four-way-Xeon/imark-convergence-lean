import IMark.Research.Neighbours23LeftModel
import IMark.Research.Neighbours23Reduce

/-!
# Arbitrarily deep left-neighbour triangles forbid a uniform bound

Take a quotient by 2^6 · 3^5 = 15552 so that the local test can
look both above and below its centre. The previous point, at offset
minus five, is nonzero. At each further layer the number of preceding
unblocked positions doubles. A legal guessed zero can persist throughout
that interval.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place)
open Tracks

variable {x k c i j L : Nat}

private theorem projection (base : x = 93312*c) (hi : i ≤ 7) (hj : j ≤ 6) :
    x / 2^(7-i) / 3^(6-j) = place c i j := by
  have e : x = (2^(7-i)*3^(6-j))*place c i j := by
    unfold place
    rw [show (2^(7-i)*3^(6-j))*(2^i*3^j*c) =
      2^(7-i)*2^i*(3^(6-j)*3^j)*c by ac_rfl,
      ← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj]
    exact base
  rw [Nat.div_div_eq_div_mul,e,Nat.mul_div_cancel_left _
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3)))]

theorem Patch.preceding (h : Patch false x (k+17)) :
    6 ∣ x/15552 ∧ 1458 ≤ x/15552 ∧ ¬ Z (x/15552-5) := by
  obtain ⟨y,e⟩ := (h.trim (m := 7) (by omega)).dvd
  let z := 3*y
  have base : x = 93312*z := by
    unfold z
    rw [show 6^7 = 279936 by decide] at e
    omega
  have rect (i j : Nat) (hi : i ≤ 7) (hj : j ≤ 6) : Patch false (place z i j) 4 := by
    rw [← projection base hi hj]
    exact h.below (by omega)
  have corner : Patch false z 4 := by simpa [place] using rect 0 0 (by decide) (by decide)
  have big : 243 ≤ z :=
    Nat.le_trans (by decide : 243 ≤ 6^4) (Nat.le_of_dvd corner.pos corner.dvd)
  have ne := preceding_five big
    (fun i j a b => ⟨(rect i j a b).blocked.2,(rect i j a b).blocked.1⟩)
    (fun i j a b => (rect i j a b).left)
  rw [show x/15552 = 6*z by omega]
  exact ⟨Nat.dvd_mul_right _ _,by omega,ne⟩

private theorem Patch.room (h : Patch false x (k+17)) :
    1458*2^k ≤ x/15552 := by
  induction k generalizing x with
  | zero => exact h.preceding.2.1
  | succ k ih =>
    have := ih h.half
    rw [Nat.pow_succ]
    omega

/-- Distances are counted in steps of five, strictly to the left of x. -/
structure Corridor (x L : Nat) : Prop where
  free : ∀ t, 1 ≤ t → t ≤ L → 0 ∉ divValues 2 3 (x-5*t)
  dry : ∀ t, 1 ≤ t → t ≤ L → ¬ Z (x-5*t)

private theorem corridor_of_free (large : 5*L ≤ x) (first : ¬ Z (x-5))
    (free : ∀ t, 1 ≤ t → t ≤ L → 0 ∉ divValues 2 3 (x-5*t)) : Corridor x L := by
  refine ⟨free,?_⟩
  intro t lo hi
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases e : t = 0
    · simpa [e] using first
    intro hz
    have step := (real_step (by decide : 0 < 2) (by decide : 2 < 3) hz).2.2
    rw [show x-5*(t+1)+(2+3) = x-5*t by omega] at step
    exact ih (by omega) (by omega) (step.mpr (free t (by omega) (by omega)))

/-- Each quotient layer doubles the guaranteed dry length. -/
theorem Patch.corridor (h : Patch false x (k+17)) : Corridor (x/15552) (2^k) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨hd,big,ne⟩ := h.preceding
    apply corridor_of_free (by simpa using (by omega : 5 ≤ x/15552)) ne
    intro t lo hi g
    rw [Nat.pow_zero] at hi
    have := gate_dvd g
    omega
  | succ k ih =>
    obtain ⟨hd,_,ne⟩ := h.preceding
    have := h.room
    apply corridor_of_free (by omega) ne
    intro t lo hi g
    rw [Nat.pow_succ] at hi
    rcases gate_cases g with ⟨ht,z⟩|⟨ht,z⟩
    · apply (ih h.half).dry (t/2) (by omega) (by omega)
      rwa [show x/2/15552-5*(t/2) = (x/15552-5*t)/2 by omega]
    · apply (ih h.third).dry (t/3) (by omega) (by omega)
      rwa [show x/3/15552-5*(t/3) = (x/15552-5*t)/3 by omega]

theorem Patch.bound (h : Patch false x (k+17)) (hc : PaperBound 2 3 c) :
    5*2^k+3 ≤ c := by
  have big := h.room
  have := Nat.pow_pos (n := k) (by decide : 0 < 2)
  let n := x/15552-5*(2^k+1)
  have upper := track_bound (by decide : 0 < 2) (by decide : 2 < 3) hc
    (n := n) (k := 2^k) (by unfold n; omega)
  apply Nat.le_trans (by omega : 5*2^k+3 ≤ 2^k*(2+3)+3)
  apply upper
  · intro j hj h'
    rw [show n+j*(2+3) = x/15552-5*(2^k+1-j) by unfold n; omega]
    exact h.corridor.free _ (by omega) (by omega)
  · rw [show n+2^k*(2+3) = x/15552-5 by unfold n; omega]
    exact h.preceding.2.2

theorem Deep.no_bound_left (h : Deep false) : ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨x,p⟩ := h (c+17)
  have := p.bound hc
  have := Nat.lt_pow_self (n := c) (by decide : 1 < 2)
  omega

/-- Under a common settling bound, only the second alternative in
the reduction of blocked rectangles can occur. -/
theorem isolated_of_bound (all : DeepBlocked) (hc : PaperBound 2 3 c) : DeepIsolated :=
  (blocked_iff.mp all).resolve_left (fun h => h.no_bound_left ⟨c,hc⟩)

end IMark.Long.Neighbours23
