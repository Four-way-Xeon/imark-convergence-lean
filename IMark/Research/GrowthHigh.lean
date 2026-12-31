import IMark.Research.GrowthSides

/-!
# Descent by six for exceptional centre values

At a locally ordinary centre 5m both subtraction options are zero.
A value other than 1 or 2 therefore requires both exact divisions
and values 1 and 2 in opposite orders at the two quotients. Their
common legal follower 5m/6 cannot have either value. This confines
all exceptional centre values to the closure of the local errors
under just one multiplier, six.
-/

namespace IMark.Long.GrowthHigh

open GrowthCost GrowthCloud Density
open Rank (Star Pointwise)

variable {u v m i d A N C k : Nat}

def high (u v m : Nat) := if value u v (5*m) = 1 ∨ value u v (5*m) = 2 then 0 else 1

theorem high_le (u v m : Nat) : high u v m ≤ 1 := by unfold high; split <;> decide

theorem high_zero : high u v m = 0 ↔ value u v (5*m) = 1 ∨ value u v (5*m) = 2 := by
  simp [high]
  omega

/-- A position and an exact quotient have distinct numerical values. -/
theorem separate (g : Star u v) (hd : d = 2 ∨ d = 3) (pos : 0 < m) :
    value u v (5*(d*m)) ≠ value u v (5*m) := by
  have hm : 0 < d*m := Nat.mul_pos (by omega) pos
  have e : 5*(d*m) = d*(5*m) := by ac_rfl
  have hit : value u v (5*m) ∈ divValues u v (5*(d*m)) := by
    rw [e]
    exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨d,by simp [hd],by omega,
      Nat.mul_pos (by omega) (by omega),Nat.dvd_mul_right _ _,
      Nat.mul_div_cancel_left _ (by omega)⟩,rfl⟩
  intro eq
  rw [← eq,real_follows g.pos.1 g.pos.2 0 _ (by unfold Star at g; omega)] at hit
  exact mex_not_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))

private theorem central (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0) :
    value u v (5*m) = mex (0::0::divValues u v (5*m)) := by
  have size : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
  have a : value u v (5*m-u) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; unfold Star at g; omega)
  have b : value u v (5*m-v) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; unfold Star at g; omega)
  rw [real_follows g.pos.1 g.pos.2 0 (5*m) (by omega),a,b]

private theorem required (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0)
    (hi : 0 < i) (lt : i < value u v (5*m)) :
    (2 ∣ m ∧ value u v (5*(m/2)) = i) ∨ (3 ∣ m ∧ value u v (5*(m/3)) = i) := by
  rw [central g pos zero] at lt
  have hit := mem_of_lt_mex lt
  simp only [List.mem_cons,show i ≠ 0 by omega,false_or] at hit
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp h
  simp at hd
  rcases hd with rfl|rfl
  · exact .inl ⟨by omega,congrArg _ (by omega)⟩
  · exact .inr ⟨by omega,congrArg _ (by omega)⟩

/-- The only possible nonordinary centre value in a cost-free
block is 3, and its common two-step follower is exceptional too. -/
theorem descend (g : Star u v) (pos : 0 < m) (zero : cost u v m = 0)
    (bad : high u v m = 1) :
    6 ∣ m ∧ value u v (5*m) = 3 ∧ high u v (m/6) = 1 := by
  have nz : value u v (5*m) ≠ 0 := by
    have hz := (ordinary (t := 5*m) zero (by omega) (by omega)).1
    intro h
    have := hz.mp h
    unfold Matching.Ideal at this
    unfold Star at g
    omega
  have gt : 2 < value u v (5*m) := by
    unfold high at bad
    split at bad <;> omega
  have need₁ := required g pos zero (by decide : 0 < 1) (by omega)
  have need₂ := required g pos zero (by decide : 0 < 2) gt
  have hd : 6 ∣ m := by omega
  have upper : value u v (5*m) ≤ 3 := by
    by_cases h : 3 < value u v (5*m)
    · have := required g pos zero (by decide : 0 < 3) h
      omega
    omega
  have a := separate g (d := 2) (.inl rfl) (show 0 < m/6 by omega)
  have b := separate g (d := 3) (.inr rfl) (show 0 < m/6 by omega)
  rw [show 2*(m/6) = m/3 by omega] at a
  rw [show 3*(m/6) = m/2 by omega] at b
  refine ⟨hd,by omega,?_⟩
  unfold high
  split <;> omega

theorem local_bound (g : Star u v) (pos : 0 < m) :
    high u v m ≤ cost u v m + lift 6 (high u v) m := by
  have cap := high_le u v m
  by_cases both : high u v m = 1 ∧ cost u v m = 0
  · obtain ⟨hd,_,prior⟩ := descend g pos both.2 both.1
    rw [lift,ite_eq_left hd,prior]
    omega
  omega

/-- The logarithmic local cost acquires only one further logarithm
when propagated along the diagonal powers of six. -/
theorem count_high (g : Star u v)
    (h : ∀ k N, N ≤ 2^k → ∀ A, total (cost u v) (A+1) N ≤ C*(k+1))
    (size : N ≤ 2^k) (A : Nat) :
    total (high u v) (A+1) N ≤ C*(k+1)^2+1 := by
  induction k generalizing A N with
  | zero =>
    rw [Nat.pow_zero] at size
    have := upper (f := high u v) (C := 1) (A := A+1) (N := N) fun i _ _ => high_le _ _ i
    omega
  | succ k ih =>
    apply Nat.le_trans (mono (A := A+1) (N := N) fun n lo _ => local_bound g (m := n) (by omega))
    rw [add,lift_interval]
    have small : (A+N)/6-A/6 ≤ 2^k := by rw [Nat.pow_succ] at size; omega
    have step := Nat.add_le_add (h _ _ size A) (ih small (A/6))
    apply Nat.le_trans step
    rw [← Nat.add_assoc,← Nat.mul_add]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    rw [Nat.pow_two,Nat.pow_two,Nat.succ_mul (k+1) (k+1+1),Nat.mul_succ (k+1) (k+1)]
    omega

theorem exceptional_centres (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C, ∀ k A N, N ≤ 2^k → total (high u v) (A+1) N ≤ C*(k+1)^2+1 := by
  obtain ⟨C,h⟩ := local_cost g fail
  exact ⟨C,fun _ A _ size => count_high g h size A⟩

end IMark.Long.GrowthHigh
