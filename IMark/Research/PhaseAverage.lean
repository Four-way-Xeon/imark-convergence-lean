import IMark.Research.CascadePhase
import IMark.Research.RankSmooth
import IMark.Research.GrowthCost

/-!
# Averaging phase errors over complete fibres of the quotient map

If all twelve five-heap windows starting at n are full, they determine
a phase modulo five. Exact projection multiplies that phase by 2 or 3
provided the parent is also full. For a product a of these factors
compare the phase at m with a times the phase at floor(m/a).

A one-step error is paid for by the local shortfall at either end.
A budget whose growth under dilation is strictly slower than the
dilation itself controls all products, with no cost for their length.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity Cascade.Change SlidingGrid GrowthCloud OffsetGrid
open scoped Classical

variable {u v d a x n A N s : Nat} {B : Nat → Nat → Nat}

def bill (u v n : Nat) := total (deficit u v) n 12

noncomputable def wrong (u v n : Nat) := if colour u v n % 5 = 0 then 0 else 1

noncomputable def error (u v a m : Nat) :=
  if colour u v m % 5 = (a*colour u v (m/a))%5 then 0 else 1

noncomputable def faults (u v a A N : Nat) := total (error u v a) (a*A) (a*N)

private theorem full (g : Star u v) (h : bill u v n = 0) : Full u v n := by
  intro i hi
  have m := item (deficit u v) (Nat.le_add_right n i) (show n+i < n+12 by omega)
  have cap := (window_info g (n+i)).1
  unfold bill at h
  rw [h,deficit] at m
  omega

theorem mistake (g : Star u v) (n : Nat) :
    mismatch u v n ≤ bill u v n + wrong u v n := by
  by_cases b : bill u v n = 0
  · unfold wrong
    split
    · rename_i zero
      have h := seed g (full g b)
      have p : Pure u v n 15 (colour u v n) := by
        rw [colour,dite_eq_left h]
        exact Classical.choose_spec h
      have at_n := p n (Nat.le_refl _) (by omega)
      have same : value u v n = 0 ↔ Matching.Ideal u v n := by
        rw [at_n]
        unfold Tracks.flank Matching.Ideal
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      rw [mismatch,ite_eq_left same]
      omega
    unfold mismatch
    split <;> omega
  unfold mismatch
  split <;> omega

private theorem triangle (g : Star u v) (hd : d=2 ∨ d=3) (a x : Nat) :
    error u v (d*a) x ≤ bill u v x + bill u v (x/d) + error u v a (x/d) := by
  have edge : error u v (d*a) x ≤ 1 := by unfold error;split <;> omega
  by_cases h : bill u v x + bill u v (x/d) + error u v a (x/d) = 0
  · have p := project g hd (full g (show bill u v x = 0 by omega))
      (full g (show bill u v (x/d) = 0 by omega))
    have q : error u v a (x/d) = 0 := by omega
    have eq : colour u v (x/d)%5 = (a*colour u v (x/d/a))%5 := by
      unfold error at q
      split at q <;> first | assumption | contradiction
    have ok : colour u v x%5 = (d*a*colour u v (x/(d*a)))%5 := by
      rw [p,Nat.mul_mod d,eq,Nat.div_div_eq_div_mul,
        ← Nat.mul_mod,Nat.mul_assoc]
    rw [error,ite_eq_left ok]
    omega
  omega

/-- Only dilation at the same origin and length is used. The budget
can be independent of the origin for uniform bounds on all intervals. -/
structure Budget (u v s : Nat) (B : Nat → Nat → Nat) : Prop where
  covers : ∀ A N, total (bill u v) A N ≤ B A N
  contracts : ∀ d, d=2 ∨ d=3 → ∀ A N, (s+1)*B (d*A) (d*N) ≤ s*(d*B A N)

private theorem one_step (g : Star u v) (b : Budget u v s B) (hd : d=2 ∨ d=3)
    (a A N : Nat) :
    faults u v (d*a) A N ≤ B (d*(a*A)) (d*(a*N)) + d*B (a*A) (a*N) +
      d*faults u v a A N := by
  unfold faults
  rw [Nat.mul_assoc d a,Nat.mul_assoc d a]
  have t := mono (A := d*(a*A)) (N := d*(a*N)) (fun x _ _ => triangle g hd a x)
  simp only [add,GrowthCost.divide_group _ hd] at t
  exact Nat.le_trans t (Nat.add_le_add_right
    (Nat.add_le_add (b.covers _ _) (Nat.mul_le_mul_left _ (b.covers _ _))) _)

private theorem expand {x y z w : Nat}
    (step : w ≤ y+d*x+d*z) (cut : (s+1)*y ≤ s*(d*x)) :
    w+(2*s+1)*y ≤ d*(z+(2*s+1)*x) := by
  have eq : d*(z+(2*s+1)*x) = d*z + 2*(s*(d*x))+d*x := by
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_add d,
      show d*(2*s*x) = 2*(s*(d*x)) by ac_rfl]
    omega
  rw [eq,Nat.add_mul,Nat.one_mul]
  rw [Nat.succ_mul] at cut
  rw [Nat.mul_assoc 2 s y]
  omega

private theorem grow (g : Star u v) (b : Budget u v s B) (hd : d=2 ∨ d=3)
    (prev : faults u v a A N + (2*s+1)*B (a*A) (a*N) ≤ a*((2*s+1)*B A N)) :
    faults u v (d*a) A N + (2*s+1)*B (d*a*A) (d*a*N) ≤ d*a*((2*s+1)*B A N) := by
  rw [Nat.mul_assoc d a A,Nat.mul_assoc d a N,Nat.mul_assoc d a]
  exact Nat.le_trans (expand (one_step g b hd a A N)
    (b.contracts d hd (a*A) (a*N))) (Nat.mul_le_mul_left d prev)

/-- Averaging removes the dependence on the number of projection steps. -/
theorem scaled (g : Star u v) (b : Budget u v s B) (ha : Factor a) (A N : Nat) :
    faults u v a A N + (2*s+1)*B (a*A) (a*N) ≤ a*((2*s+1)*B A N) := by
  induction ha with
  | one =>
    have h : error u v 1 = fun _ => 0 := by funext n; simp [error]
    simp [faults,h,const]
  | two _ ih => exact grow g b (.inl rfl) ih
  | three _ ih => exact grow g b (.inr rfl) ih

end IMark.Long.PhaseAverage
