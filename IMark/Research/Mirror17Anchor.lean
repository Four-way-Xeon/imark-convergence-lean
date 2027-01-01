import IMark.Research.Mirror17AnchorModel
import IMark.Research.ScaleChange

/-!
# From arbitrary losing centres to the two sampled progressions

In the first game, inspect the first multiple of 432 at or after m.
If that centre is losing, the anchor test applies. Otherwise the run
ends strictly before the anchor. Either case provides a projection
with a bounded additive error and a bounded rational multiplier.
-/

namespace IMark.Long.ScaleChange

open Rank

variable {u v m n : Nat}

def Projection (u m : Nat) :=
  ∃ a b y, 1 ≤ a ∧ a ≤ 864 ∧ (b = 36 ∨ b = 432) ∧ 0 < y ∧ Rare u y ∧
    a*m ≤ b*y+373248 ∧ b*y ≤ a*m+373248

private theorem before (hit : Mirror17.Z (5*m))
    (le : m ≤ n) (last : ¬ Mirror17.Z (5*n)) :
    ∃ r, m ≤ r ∧ r < n ∧ Mirror17.Ending r := by
  induction n with
  | zero =>
    rw [show m = 0 by omega] at hit
    exact (last hit).elim
  | succ n ih =>
    by_cases h : Mirror17.Z (5*n)
    · refine ⟨n,?_,Nat.lt_succ_self _,h,?_⟩
      · by_cases z : m = n+1
        · exact (last (z ▸ hit)).elim
        omega
      rwa [show 5*n+5 = 5*(n+1) by omega]
    by_cases z : m = n+1
    · exact (last (z ▸ hit)).elim
    obtain ⟨r,a,b,c⟩ := ih (by omega) h
    exact ⟨r,a,by omega,c⟩

/-- The index m is in units of five heaps. The output y counts the
sampled progression from one. -/
theorem projection14 (hm : 720 ≤ m) (z : value 1 4 (5*m) = 0) : Projection 1 m := by
  let k := (m+431)/432
  have align : m ≤ 432*k ∧ 432*k ≤ m+431 := by unfold k; omega
  by_cases top : Mirror17.Z (5*(432*k))
  · rw [show 5*(432*k) = 2160*k by omega] at top
    obtain ⟨a,j,mem,h⟩ := Mirror17Anchor.at_anchor (by omega) top
    have info : 9 ≤ a ∧ a ≤ 864 ∧ j ≤ 2 := by
      simp [Mirror17Anchor.tests] at mem
      omega
    have low := Nat.mul_le_mul_left a align.1
    have high := Nat.mul_le_mul_left a align.2
    rw [Nat.mul_left_comm] at low
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_comm _ 431] at high
    have := Nat.le_mul_of_pos_left k (show 0 < a by omega)
    refine ⟨a,432,a*k+j,by omega,by omega,.inr rfl,by omega,h,by omega,by omega⟩
  obtain ⟨r,lo,hi,last⟩ := before z align.1 top
  obtain ⟨a,mem,j,hj,h⟩ := Mirror17.at_end (by omega) last
  have info : 3 ≤ a ∧ a ≤ 144 := by simp [Mirror17.multipliers] at mem; omega
  have low := Nat.mul_le_mul_left a (show m ≤ 36*(r/36)+35 by omega)
  have high := Nat.mul_le_mul_left a (show 36*(r/36) ≤ m+430 by omega)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm _ 35] at low
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_comm _ 430] at high
  let p := a*(r/36)+j-3
  exact ⟨a,36,p+1,by omega,by omega,.inl rfl,by omega,(first p).mpr h,
    by unfold p; omega,by unfold p; omega⟩

theorem projection23 (hm : 288 ≤ m) (z : value 2 3 (5*m) = 0) : Projection 2 m := by
  obtain ⟨a,mem,j,hj,h⟩ := Sample30.at_center (Or.inr rfl : 23 = 17 ∨ 23 = 23) hm z
  have info : 2 ≤ a ∧ a ≤ 54 := by simp [Sample30.scales] at mem; omega
  have low := Nat.mul_le_mul_left a (show m ≤ 36*(m/36)+35 by omega)
  have high := Nat.mul_le_mul_left a (show 36*(m/36) ≤ m by omega)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm _ 35] at low
  rw [Nat.mul_left_comm] at high
  let p := a*(m/36)+j-1
  exact ⟨a,36,p+1,by omega,by omega,.inl rfl,by omega,(second p).mpr h,
    by unfold p; omega,by unfold p; omega⟩

theorem project (g : Star u v) (hm : 720 ≤ m) (z : value u v (5*m) = 0) :
    Projection u m := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact projection14 hm z
  · exact projection23 (by omega) z

end IMark.Long.ScaleChange
