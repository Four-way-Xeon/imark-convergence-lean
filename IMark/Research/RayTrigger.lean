import IMark.Research.CascadeWindow

/-!
# One sufficiently late centre pays for arbitrarily many windows

The supply of k exceptional zeros in all late shells only needs
a single losing multiple of five above a k-dependent threshold.
There is no assumption about convergence, or about infinitely
many losing multiples of five.
-/

namespace IMark.Long.Cascade

open Rank Density OutcomeLoss PhaseDensity Mantissa

variable {u v k C H M w j : Nat}

def Trigger (u v k : Nat) :=
  ∃ x, 3^(shellCost u*k) ≤ x ∧ 5 ∣ x ∧ value u v x = 0

private theorem source_limit (C : Nat) (hk : 1 ≤ k) :
    6400*source (rate C^(9*k)) ≤ 3^(exponent C*k) := by
  let e := (C+1)*(9*k)
  have eq : 6400*source (rate C^(9*k)) =
      25600000000000000000000 * 3^(e+e) := by
    unfold source rate e
    rw [← Nat.pow_mul,Nat.pow_add,
      show 25600000000000000000000 = 6400*(1000000000000000000*(2*2)) by decide]
    ac_rfl
  rw [eq]
  have t := Nat.mul_le_mul_right (3^(e+e))
    (by decide : 25600000000000000000000 ≤ 3^47)
  rw [← Nat.pow_add] at t
  apply Nat.le_trans t
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent e
  rw [Nat.add_mul ((C+1)*18) 47 k,← Nat.mul_assoc _ 9 k,
    Nat.mul_right_comm (C+1) 9 k,Nat.mul_right_comm (C+1) 18 k]
  omega

private theorem locate_once (g : Star u v) (h : Trigger u v k)
    {T : Nat} (pos : 1 ≤ T) (large : 6400*T ≤ 3^(shellCost u*k)) :
    ∃ n, T ≤ n ∧ n ≤ 400*T ∧ center u v n := by
  have input : ∃ x, 5*T ≤ x ∧ 5 ∣ x ∧ value u v x = 0 := by
    obtain ⟨x,b,r,z⟩ := h
    exact ⟨x,by omega,r,z⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,lo,hi,⟨m,rfl⟩,good⟩ := (Predecessor.window14 _).mp input
    exact ⟨m,by omega,by omega,good⟩
  obtain ⟨_,lo,hi,⟨m,rfl⟩,good⟩ := (Predecessor.window23 _).mp input
  exact ⟨m,by omega,by omega,good⟩

theorem packed_of_trigger (g : Star u v) (h : Trigger u v k) (hk : 1 ≤ k)
    (hh : 1 ≤ H) (hm : H*3^(shellCost u*k) ≤ M) : Packed (extra u v) M k H := by
  have supply : ∃ C, shellCost u = exponent C ∧ Supply (center u v) C := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨45,rfl,supply14⟩
    exact ⟨92,rfl,supply23⟩
  obtain ⟨C,ec,b⟩ := supply
  let D := rate C^(9*k)
  have pos : 1 ≤ D := Nat.pow_pos (rate_pos C)
  have enough : D ≤ source D :=
    Nat.le_trans (Nat.le_mul_of_pos_left D (by decide)) (source_big pos)
  have cap : 6400*source D ≤ 3^(shellCost u*k) := by rw [ec]; exact source_limit C hk
  obtain ⟨n,lo,hi,hit⟩ := locate_once g h (Nat.le_trans pos enough) cap
  have term := collect b (show 1 ≤ 9*k by omega) (Nat.le_trans enough lo) hit
  have tall : 16*n ≤ 3^(shellCost u*k) := by omega
  exact term.pack g lo hh (Nat.le_trans (Nat.mul_le_mul_left H tall) hm)

private theorem width_limit (hk : 1 ≤ k) : Band.width k+12 ≤ 3^(4*k) := by
  have three : 3*k ≤ 3^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k = 0
      · subst k; decide
      have := ih (by omega)
      rw [Nat.pow_succ]
      omega
  have t := Nat.mul_le_mul (Nat.mul_le_mul three three) (show 3 ≤ 3^k by omega)
  rw [← Nat.pow_add,← Nat.pow_add,show 3*k*(3*k)*3 = 27*(k*k) by
    rw [show 27 = 3*3*3 by decide]; ac_rfl] at t
  have positive := Nat.mul_pos hk hk
  have size : Band.step k+12 ≤ 3^(k+k+k) := by
    unfold Band.step
    rw [← Nat.mul_assoc]
    omega
  have m := Nat.mul_le_mul_left (3^k) size
  rw [Nat.mul_add,← Nat.pow_add,show k+(k+k+k) = 4*k by omega] at m
  have p := Nat.le_mul_of_pos_left 12 (Nat.pow_pos (n := k) (by decide : 0 < 3))
  unfold Band.width
  omega

theorem deficit_of_trigger (g : Star u v) (h : Trigger u v k) (hk : 1 ≤ k)
    (hm : 3^(windowCost u*k) ≤ M) (hw : 41484*M ≤ w) :
    k ≤ total (deficit u v) M w := by
  have broad : (Band.width k+12)*3^(shellCost u*k) ≤ M := by
    have e := Nat.mul_le_mul_right (3^(shellCost u*k)) (width_limit hk)
    rw [← Nat.pow_add] at e
    unfold windowCost at hm
    rw [Nat.add_mul,Nat.add_comm] at hm
    exact Nat.le_trans e hm
  have enough : 6*3^k ≤ 3^(shellCost u*k) := by
    have le : 3*k ≤ shellCost u*k := Nat.mul_le_mul_right k
      (by unfold shellCost; split <;> omega)
    have t := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2+k ≤ shellCost u*k by omega)
    rw [Nat.pow_add] at t
    omega
  have far := Nat.mul_le_mul_left (Band.width k+12) enough
  rw [Nat.mul_comm (Band.width k+12) (6*3^k), Nat.mul_right_comm 6,
    Nat.mul_comm _ (3^k)] at far
  apply Band.loss g hk _ hw (packed_of_trigger g h hk (by omega) broad)
  apply Nat.le_trans _ (Nat.le_trans far broad)
  exact Nat.mul_le_mul_left _ (by omega)

/-- Each group of ten ternary exponents supplies a fresh block of
k defects. The starting heap need not be a power of three. -/
theorem many_of_trigger (g : Star u v) (h : Trigger u v k) (hk : 1 ≤ k)
    (hm : 3^(windowCost u*k) ≤ M) (hw : 3^(10*j)*M ≤ M+w) :
    k*j ≤ total (deficit u v) M w := by
  induction j generalizing M w with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have split_pow : 3^(10*(j+1))*M = 3^(10*j)*(59049*M) := by
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_assoc,show 3^10=59049 by decide]
    rw [split_pow] at hw
    have big := Nat.le_mul_of_pos_left (59049*M) (Nat.pow_pos (n := 10*j) (by decide : 0 < 3))
    have first := deficit_of_trigger g h hk hm (show 41484*M ≤ 59048*M by omega)
    have tail := ih (M := 59049*M) (w := w-59048*M) (by omega) (by omega)
    rw [show w = 59048*M+(w-59048*M) by omega,total_add,
      show M+59048*M=59049*M by omega,Nat.mul_succ]
    omega

end IMark.Long.Cascade
