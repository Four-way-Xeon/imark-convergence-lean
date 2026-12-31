import IMark.Research.GrowthRoughReverse

/-!
# The start of a high-value chain has a nearby five-window shortfall

A value at least three with both subtraction options zero needs both
division edges. The two quotients must have values one and two in some
order, so their common follower cannot have either value. If that
follower is zero, three full strips would transport the zero along the
diagonal back to the original heap, a contradiction.
-/

namespace IMark.Long.GrowthRough

open Density PhaseDensity SlidingGrid Tracks GrowthCloud
open Rank (Star)

variable {u v d n m k N : Nat}

def high (u v n : Nat) := if 3 ≤ value u v n then 1 else 0

/-- The first heap on a chain of high values linked by exact division by six. -/
def first (u v n : Nat) :=
  if 3 ≤ value u v n ∧ ¬(6 ∣ n ∧ 3 ≤ value u v (n/6)) then 1 else 0

private theorem separated (g : Star u v) (hn : 4 ≤ n) (hd : d = 2 ∨ d = 3) (div : d ∣ n) :
    value u v n ≠ value u v (n/d) := by
  have hit : value u v (n/d) ∈ divValues u v n :=
    List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨d,by simp [hd],by omega,by omega,div,rfl⟩,rfl⟩
  intro eq
  rw [← eq,real_follows g.pos.1 g.pos.2 0 _ (by unfold Star at g; omega)] at hit
  exact mex_not_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))

theorem diagonal (g : Star u v) (hn : 12 ≤ n) (hi : 3 ≤ value u v n)
    (clean : rough u v n = 0) :
    6 ∣ n ∧ value u v (n/6) ≠ 1 ∧ value u v (n/6) ≠ 2 := by
  have left : value u v (n-u) = 0 := by unfold rough at clean; split at clean <;> omega
  have right : value u v (n-v) = 0 := by unfold rough at clean; split at clean <;> omega
  have seen (r : Nat) (hr : r = 1 ∨ r = 2) :
      (2 ∣ n ∧ value u v (n/2) = r) ∨ (3 ∣ n ∧ value u v (n/3) = r) := by
    have lt : r < value u v n := by omega
    rw [real_follows g.pos.1 g.pos.2 0 _ (by unfold Star at g; omega),left,right] at lt
    have hit := mem_of_lt_mex lt
    simp only [List.mem_cons,show r ≠ 0 by omega,false_or] at hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp ha
    simp at hd
    rcases hd with rfl|rfl
    · exact .inl ⟨div,rfl⟩
    · exact .inr ⟨div,rfl⟩
  have one := seen 1 (.inl rfl)
  have two := seen 2 (.inr rfl)
  have div : 6 ∣ n := by omega
  have a := separated g (n := n/2) (d := 3) (by omega) (.inr rfl) (by omega)
  have b := separated g (n := n/3) (d := 2) (by omega) (.inl rfl) (by omega)
  rw [show n/2/3 = n/6 by omega] at a
  rw [show n/3/2 = n/6 by omega] at b
  omega

/-- Two phase transports multiply to 6, the identity modulo 5. -/
theorem diagonal_zero (g : Star u v) (div : 6 ∣ n)
    (top : Full u v n) (mid : Full u v (n/2)) (bot : Full u v (n/6)) :
    value u v n = 0 ↔ value u v (n/6) = 0 := by
  obtain ⟨r,h⟩ := seed g top
  obtain ⟨s,p⟩ := seed g mid
  obtain ⟨t,l⟩ := seed g bot
  have a := GrowthBox.phase g (.inl rfl) h p (by decide) (by decide)
  have b := GrowthBox.phase (d := 3) g (.inr rfl) p
    (show Pure u v ((n/2)/3) 15 t by rwa [show n/2/3 = n/6 by omega]) (by decide) (by decide)
  have eq : r%5 = t%5 := by
    rw [← a,Nat.mul_mod,← b,← Nat.mul_mod]
    omega
  rw [h n (by omega) (by omega),l (n/6) (by omega) (by omega)]
  have z : n%5 = n/6%5 := by omega
  unfold flank
  rw [Nat.add_mod n u,Nat.add_mod (n/6) u,Nat.add_mod r u,Nat.add_mod t u,z,eq]

def nextTo (d n m : Nat) := n/(d+1) ≤ m+4 ∧ m ≤ n/(d+1)+11

theorem first_witness (g : Star u v) (hn : 12 ≤ n) (h : 0 < first u v n) :
    ∃ d m, d < 6 ∧ nextTo d n m ∧ 0 < deficit u v m := by
  by_cases paid : 0 < rough u v n
  · obtain ⟨d,m,hd,seen,cost⟩ := high_witness g (by omega) paid
    refine ⟨d,m,by omega,?_,cost⟩
    unfold nextTo
    unfold related at seen
    split at seen
    · subst d; omega
    omega
  have h₁ : 3 ≤ value u v n := by unfold first at h; split at h <;> omega
  obtain ⟨div,l,r⟩ := diagonal g hn h₁ (by omega)
  have hz : value u v (n/6) = 0 := by unfold first at h; split at h <;> omega
  apply Classical.byContradiction
  intro none
  have all (d : Nat) (hd : d < 6) : Full u v (n/(d+1)) := by
    intro i hi
    apply Nat.le_antisymm (window_info g _).1
    apply Nat.le_of_not_lt
    intro bad
    exact none ⟨d,n/(d+1)+i,hd,by unfold nextTo; omega,by unfold deficit; omega⟩
  have top : Full u v n := by simpa using all 0 (by decide)
  have eq := diagonal_zero g div top (all 1 (by decide)) (all 5 (by decide))
  have := eq.mpr hz
  omega

theorem first_comparison (g : Star u v) : Comparison (first u v) (deficit u v) 1152 := by
  intro A N lo
  apply witnesses (D := 6) (P := 96) nextTo (fun n => by unfold first; split <;> decide)
  · intro n hn hi loss
    obtain ⟨d,m,hd,seen,paid⟩ := first_witness g (by omega) loss
    refine ⟨d,m,hd,?_,?_,paid,seen⟩ <;>
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl <;> unfold nextTo at seen <;> omega
  intro d n n' m hd _ gap h h'
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> unfold nextTo at h h' <;> omega

theorem high_step (u v n : Nat) :
    high u v n ≤ first u v n + lift 6 (high u v) n := by
  unfold lift high first
  split <;> split <;> split <;> try split
  all_goals omega

/-- Only multiples of 6^k can have more than k consecutive high
predecessors. No assumption about the density of the starts is made. -/
theorem high_chain_count (u v k N : Nat) :
    total (high u v) 1 N ≤ k*total (first u v) 1 N + N/6^k := by
  induction k generalizing N with
  | zero =>
    have cap : total (high u v) 1 N ≤ N*1 := upper fun _ _ _ => by unfold high; split <;> decide
    simpa using cap
  | succ k ih =>
    apply Nat.le_trans (mono (A := 1) (N := N) (fun n _ _ => high_step u v n))
    rw [add,lift_prefix,Nat.succ_mul,Nat.pow_succ',← Nat.div_div_eq_div_mul]
    have bound := within (first u v) (A := 1) (N := N) (a := 1) (n := N/6) (by omega) (by omega)
    have := Nat.mul_le_mul_left k bound
    have := ih (N/6)
    omega

theorem frequent_first_of_high (g : Star u v) (h : Frequent (high u v)) :
    Frequent (first u v) := by
  obtain ⟨K,S,hk,hit⟩ := h
  let k := 2*K
  have power : 2*K ≤ 6^k := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have positive : 0 < k := by unfold k; omega
  refine ⟨2*K*k,S+1,Nat.mul_pos (by omega) positive,?_⟩
  intro N hn
  have zero : high u v 0 = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have A := hit N (by omega)
  have eq : total (high u v) 0 N = total (high u v) 1 (N-1) := by
    have e := total_add (high u v) 0 1 (N-1)
    rw [show 1+(N-1) = N by omega, show total (high u v) 0 1 = 0 by simp [total,zero],
      Nat.zero_add] at e
    exact e
  rw [eq] at A
  have small : 2*(K*((N-1)/6^k)) ≤ N := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ power)
      (Nat.le_trans (Nat.mul_div_le (N-1) (6^k)) (by omega))
  have step := Nat.mul_le_mul_left K (high_chain_count u v k (N-1))
  rw [Nat.mul_add] at step
  have sub := within (first u v) (A := 0) (N := N) (a := 1) (n := N-1) (by omega) (by omega)
  have le := Nat.mul_le_mul_left K (Nat.mul_le_mul_left k sub)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end IMark.Long.GrowthRough
