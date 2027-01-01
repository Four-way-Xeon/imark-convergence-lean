import IMark.Research.CascadeAmplify
import IMark.Research.CascadePack
import IMark.Research.OutcomeTransport

/-!
# Squaring a logarithmic packing estimate

Use k disjoint shells with k separated exceptions in each. Either
each exception has a nearby deficient window, or one long strip is
full. In the latter case a change of phase on one progression supplies
a different deficient window at every scale 2^i 3^j, i,j < k.
The final exponent constant increases by just 28.
-/

namespace IMark.Long.Cascade

open Rank Density PhaseDensity Change

variable {u v C k N : Nat}

namespace Change

/-- A little room for the twelve-window test at the right edge. -/
def spacing (k : Nat) := stride k+12

private theorem height (hk : 1 ≤ k) : spacing k ≤ 3^(7*k) := by
  have one : k ≤ 3^k := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have two : k*k ≤ 3^(2*k) := by
    rw [Nat.mul_comm,show 2*k = k+k by omega,Nat.pow_add]
    exact Nat.mul_le_mul one one
  have four : k*k*(k*k) ≤ 3^(4*k) := by
    rw [show 4*k = 2*k+2*k by omega,Nat.pow_add]
    exact Nat.mul_le_mul two two
  have large : 27 ≤ 3^(3*k) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 3*k by omega)
  have bound := Nat.mul_le_mul large four
  have pos := Nat.mul_pos (Nat.mul_pos hk hk) (Nat.mul_pos hk hk)
  rw [← Nat.pow_add,show 3*k+4*k = 7*k by omega] at bound
  unfold spacing stride
  rw [← Nat.mul_assoc]
  omega

private theorem scale_le (k : Nat) : 6^k ≤ 3^(2*k) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

def shell (C k i : Nat) := 3^((C+9)*k+8*i)

theorem shell_large (C : Nat) (hk : 1 ≤ k) :
    6^k*spacing k*3^(C*k) ≤ shell C k 0 := by
  have b := Nat.mul_le_mul_right (3^(C*k)) (Nat.mul_le_mul (scale_le k) (height hk))
  rw [← Nat.pow_add,← Nat.pow_add] at b
  unfold shell
  rw [show (C+9)*k+8*0 = 2*k+7*k+C*k by rw [Nat.add_mul]; omega]
  exact b

theorem shell_order (C k : Nat) {i j : Nat} (le : i ≤ j) :
    shell C k i ≤ shell C k j :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem separated (C k : Nat) {i j : Nat} (lt : i < j) :
    3458*shell C k i ≤ shell C k j := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 3458 ≤ 3^8))
  unfold shell
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem size (C : Nat) (hk : 1 ≤ k) : 6^k*(3*shell C k k)+12 ≤ 3^((C+28)*k) := by
  have pos : 0 < shell C k k := Nat.pow_pos (by decide)
  have big := Nat.le_mul_of_pos_left (shell C k k) (Nat.pow_pos (n := k) (by decide : 0 < 6))
  have step := Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right (shell C k k) (scale_le k))
  have first : 6^k*(3*shell C k k)+12 ≤ 27*(6^k*shell C k k) := by
    rw [Nat.mul_left_comm (6^k) 3]
    omega
  apply Nat.le_trans (Nat.le_trans first step)
  unfold shell
  rw [show 27 = 3^3 by decide,← Nat.pow_add,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem shell_walk {P : Nat → Prop}
    (pack : ∀ k H N : Nat, 1 ≤ k → 1 ≤ H → H*3^(C*k) ≤ N → Packed P N k H)
    (hk : 1 ≤ k) :
    ∃ f : Nat → Nat, (∀ i, i < k*k → shell C k 0 ≤ f i ∧ f i < shell C k k ∧ P (f i)) ∧
      (∀ i j, i < j → j < k*k → f i+spacing k ≤ f j ∨ f j+spacing k ≤ f i) := by
  have base := shell_large C hk
  have start : spacing k*3^(C*k) ≤ shell C k 0 := by
    rw [Nat.mul_assoc] at base
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) base
  have gap : spacing k ≤ shell C k 0 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) start
  have each (j) : Packed P (shell C k j) k (spacing k) :=
    pack _ _ _ hk (by unfold spacing; omega)
      (Nat.le_trans start (shell_order C k (Nat.zero_le j)))
  unfold Packed at each
  obtain ⟨group,choose⟩ := Classical.skolem.mp each
  let f := fun i => group (i/k) (i%k)
  have at_index (i) (hi : i < k*k) :
      shell C k (i/k) ≤ f i ∧ f i < 3457*shell C k (i/k) ∧ P (f i) :=
    (choose _).1 _ (coordinates hk hi).2
  refine ⟨f,?_,?_⟩
  · intro i hi
    have small := (coordinates hk hi).1
    obtain ⟨lo,up,h⟩ := at_index i hi
    have := separated C k small
    exact ⟨Nat.le_trans (shell_order C k (Nat.zero_le _)) lo,by omega,h⟩
  intro i j ij hj
  by_cases eq : i/k = j/k
  · have e := Nat.div_add_mod i k
    rw [eq] at e
    have := Nat.div_add_mod j k
    have r : i%k < j%k := by omega
    unfold f
    rw [eq]
    exact (choose _).2 _ _ r (coordinates hk hj).2
  left
  have h : i/k ≤ j/k := Nat.div_le_div_right (Nat.le_of_lt ij)
  have sep := separated C k (by omega : i/k < j/k)
  have lo := (at_index j hj).1
  have hi := (at_index i (by omega)).2.1
  have b := shell_order C k (Nat.zero_le (i/k))
  omega

theorem square (g : Star u v)
    (pack : ∀ k H N : Nat, 1 ≤ k → 1 ≤ H → H*3^(C*k) ≤ N →
      Packed (OutcomeLoss.extra u v) N k H)
    (hk : 1 ≤ k) (hn : 3^((C+28)*k) ≤ N) :
    k*k ≤ total (deficit u v) 0 N := by
  obtain ⟨L,cost,cov⟩ := survey g N
  apply Nat.le_trans _ cost
  by_cases enough : k*k ≤ L.length
  · exact enough
  obtain ⟨f,at_index,apart⟩ := shell_walk pack hk
  have far := shell_large C hk
  have hz : 6^k*spacing k ≤ shell C k 0 :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) far
  have high := Nat.le_trans (size C hk) hn
  have pos : 0 < 6^k := Nat.pow_pos (by decide)
  have spare := Nat.le_mul_of_pos_left (spacing k) pos
  apply charge (P := fun i x => f i ≤ x ∧ x < f i+spacing k)
  · intro i hi
    obtain ⟨lo,up,bad,z⟩ := at_index i hi
    apply Classical.byContradiction
    intro no
    apply enough
    refine amplify g cov hk (Nat.le_refl (stride k)) ?_ ?_ bad z ?_
    · unfold spacing at hz
      rw [Nat.mul_add] at hz
      omega
    · have le := Nat.mul_le_mul_left (6^k)
        (show 2*f i+stride k ≤ 3*shell C k k by unfold spacing at *; omega)
      omega
    exact fun y l h mem => no ⟨y,mem,l,h⟩
  intro i j ij hj x a b
  have := apart i j ij hj
  omega

end Change

/-- The exponent constant increases from C to C+28. -/
theorem loss_with (g : Star u v) (C : Nat)
    (pack : ∀ k H N : Nat, 1 ≤ k → 1 ≤ H → H*3^(C*k) ≤ N →
      Packed (OutcomeLoss.extra u v) N k H) (k N : Nat)
    (hk : 1 ≤ k) (hn : 3^((C+28)*k) ≤ N) :
    k*k + 5*count u v 0 N ≤ 2*N+7 := by
  have lower := Change.square g pack hk hn
  have := deficit_upper g 0 N
  omega

theorem square_of_logPacked (g : Star u v) (h : LogPacked (OutcomeLoss.extra u v)) :
    ∃ C : Nat, 0 < C ∧ ∀ k N : Nat, 1 ≤ k → 3^(C*k) ≤ N →
      k*k ≤ total (deficit u v) 0 N := by
  obtain ⟨C,_,pack⟩ := h
  exact ⟨C+28,by omega,fun _ _ hk hn => Change.square g pack hk hn⟩

theorem loss_of_logPacked (g : Star u v) (h : LogPacked (OutcomeLoss.extra u v)) :
    ∃ C : Nat, 0 < C ∧ ∀ k N : Nat, 1 ≤ k → 3^(C*k) ≤ N →
      k*k + 5*count u v 0 N ≤ 2*N+7 := by
  obtain ⟨C,_,pack⟩ := h
  exact ⟨C+28,by omega,loss_with g C pack⟩

end IMark.Long.Cascade
