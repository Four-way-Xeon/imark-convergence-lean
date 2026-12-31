import IMark.Research.GrowthCloud
import IMark.Research.GrowthComplexity
import IMark.Research.OutcomeDichotomy

/-!
# Controlling failures of the parity formula

A block indexed by m starts at 5m. Its local cost counts mismatches
with the ideal outcome in that block and its predecessor, including
the two quotient rows. When the game is not pointwise convergent,
the local cost has uniformly logarithmic sums. Every error in the
central parity formula comes from a smooth multiple of such an error.
-/

namespace IMark.Long.GrowthCost

open Density PhaseDensity GrowthCloud GrowthBits
open Rank (Star Pointwise)

variable {u v n a d A B C N k m t : Nat} {f : Nat → Nat}

private theorem price_of_rare (h : Rare f B C) (cap : ∀ n, f n ≤ 1)
    (size : N ≤ 3^k) (A : Nat) : total f A N ≤ (2*B+C+1)*(k+1) := by
  apply Nat.le_trans (within f (Nat.le_refl A) (Nat.add_le_add_left size A))
  clear size
  induction k with
  | zero =>
    have low := upper (A := A) (N := 1) (f := f) (C := 1) fun n _ _ => cap n
    simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add] at *
    omega
  | succ k ih =>
    rw [Nat.pow_succ,show 3^k*3 = 3^k+2*3^k by omega,total_add,
      Nat.mul_succ (2*B+C+1) (k+1)]
    apply Nat.add_le_add ih
    by_cases hb : B ≤ A+3^k
    · have now := within f (Nat.le_refl (A+3^k))
        (show A+3^k+2*3^k ≤ A+3^k+2*(A+3^k) by omega)
      have := h _ hb
      omega
    have low := upper (A := A+3^k) (N := 2*3^k) (f := f) (C := 1) fun n _ _ => cap n
    omega

theorem divide_group (f : Nat → Nat) (hd : d = 2 ∨ d = 3) (a L : Nat) :
    total (fun n => f (n/d)) (d*a) (d*L) = d*total f a L := by
  induction L generalizing a with
  | zero => simp [total]
  | succ L ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*L),total_add,← Nat.mul_succ d a,ih,total,Nat.mul_add]
    have block : total (fun n => f (n/d)) (d*a) d = d*f a := by
      rcases hd with rfl|rfl
      · simp only [total,show (2*a+1)/2 = a by omega,show 2*a/2 = a by omega]
        omega
      · simp only [total,show (3*a+1+1)/3 = a by omega,show (3*a+1)/3 = a by omega,
          show 3*a/3 = a by omega]
        omega
    rw [block]

private theorem divide_sum (f : Nat → Nat) (hd : d = 2 ∨ d = 3)
    (limit : ∀ a, total f a N ≤ C) (A : Nat) : total (fun n => f (n/d)) A N ≤ d*C := by
  by_cases zero : N = 0
  · simp [zero,total]
  have lo := Nat.mul_div_le A d
  have hi : A+N ≤ d*(A/d)+d*N := by rcases hd with rfl|rfl <;> omega
  exact Nat.le_trans (within _ lo hi) (by rw [divide_group _ hd]; exact Nat.mul_le_mul_left _ (limit _))

noncomputable def price (u v n : Nat) :=
  mismatch u v n + mismatch u v (n/2) + mismatch u v (n/3)

noncomputable def cost (u v m : Nat) := total (price u v) (5*(m-1)) 10

theorem grouped (u v A N : Nat) :
    total (cost u v) (A+1) N =
      total (price u v) (5*A) (5*N)+total (price u v) (5*A+5) (5*N) := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total,ih,cost,Nat.add_sub_cancel,show 10 = 5+5 by decide,total_add,
      Nat.mul_succ 5 N,Nat.add_comm (5*N),total_add _ (5*A) 5 (5*N),
      total_add _ (5*A+5) 5 (5*N),Nat.mul_succ 5 A]
    omega

/-- All intervals have logarithmic cost, regardless of their location. -/
theorem local_cost (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C : Nat, ∀ k N, N ≤ 2^k → ∀ A, total (cost u v) (A+1) N ≤ C*(k+1) := by
  obtain ⟨B,C,r⟩ := (Stars.failure_iff_rare g).mp fail
  let D := 2*B+C+1
  refine ⟨36*D,?_⟩
  intro k N size A
  have maxm (n : Nat) : mismatch u v n ≤ 1 := by unfold mismatch; split <;> decide
  have s : 5*N ≤ 3^(k+2) := by
    rw [Nat.pow_add]
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
    omega
  have bound : ∀ b, total (mismatch u v) b (5*N) ≤ D*(k+3) := price_of_rare r maxm s
  have all (b : Nat) : total (price u v) b (5*N) ≤ 6*(D*(k+3)) := by
    unfold price
    rw [add,add]
    have := divide_sum (d := 2) _ (.inl rfl) bound b
    have := divide_sum (d := 3) _ (.inr rfl) bound b
    have := bound b
    omega
  rw [grouped,Nat.mul_assoc]
  have a := all (5*A)
  have b := all (5*A+5)
  rw [Nat.mul_add D] at a b ⊢
  omega

/-- All observed heaps and quotient options have the expected
outcomes in a cost-free block. -/
theorem ordinary (zero : cost u v m = 0) (lo : 5*m ≤ t+5) (hi : t < 5*m+5) :
    (value u v t = 0 ↔ Matching.Ideal u v t) ∧
    (value u v (t/2) = 0 ↔ Matching.Ideal u v (t/2)) ∧
    (value u v (t/3) = 0 ↔ Matching.Ideal u v (t/3)) := by
  have eq (i : Nat) (h : mismatch u v i = 0) : value u v i = 0 ↔ Matching.Ideal u v i := by
    unfold mismatch at h
    split at h
    · assumption
    omega
  have h := item (price u v) (A := 5*(m-1)) (a := t) (N := 10) (by omega) (by omega)
  unfold cost at zero
  unfold price at h zero
  exact ⟨eq _ (by omega),eq _ (by omega),eq _ (by omega)⟩

def error (u v m : Nat) :=
  if value u v (5*m) = symbol (GrowthParity.odd m) then 0 else 1

theorem error_le (u v m : Nat) : error u v m ≤ 1 := by unfold error; split <;> decide

theorem exact_of_no_error (no : error u v m ≠ 1) :
    value u v (5*m) = symbol (GrowthParity.odd m) := by
  unfold error at no
  split at no
  · assumption
  contradiction

theorem origin (g : Star u v) (n : Nat) (hn : 0 < n) (bad : error u v n = 1) :
    ∃ i j m, n = 2^i*3^j*m ∧ 0 < cost u v m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : 0 < cost u v n
    · exact ⟨0,0,n,by simp,h⟩
    by_cases h₂ : 2 ∣ n ∧ error u v (n/2) = 1
    · obtain ⟨i,j,m,e,pos⟩ := ih (n/2) (by omega) (by omega) h₂.2
      exact ⟨i+1,j,m,by
        rw [Nat.pow_succ,show 2^i*2*3^j*m = 2*(2^i*3^j*m) by ac_rfl,← e,Nat.mul_div_cancel' h₂.1],
        pos⟩
    by_cases h₃ : 3 ∣ n ∧ error u v (n/3) = 1
    · obtain ⟨i,j,m,e,pos⟩ := ih (n/3) (by omega) (by omega) h₃.2
      exact ⟨i,j+1,m,by
        rw [Nat.pow_succ,show 2^i*(3^j*3)*m = 3*(2^i*3^j*m) by ac_rfl,← e,Nat.mul_div_cancel' h₃.1],
        pos⟩
    have zero : cost u v n = 0 := by omega
    have size : u ≤ 2 ∧ v ≤ 4 := by unfold Star at g; omega
    have left : value u v (5*n-v) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
      (by unfold Matching.Ideal; unfold Star at g; omega)
    have right : value u v (5*n-u) = 0 := (ordinary zero (by omega) (by omega)).1.mpr
      (by unfold Matching.Ideal; unfold Star at g; omega)
    have good : value u v (5*n) = symbol (GrowthParity.odd n) := by
      apply center_rule g.pos.1 g.pos.2 (by omega) left right
      · exact GrowthParity.core hn
      · intro d
        rw [GrowthParity.flip (.inl rfl) hn d,Bool.not_not]
        exact exact_of_no_error fun e => h₂ ⟨d,e⟩
      · intro d
        rw [GrowthParity.flip (.inr rfl) hn d,Bool.not_not]
        exact exact_of_no_error fun e => h₃ ⟨d,e⟩
    simp [error,good] at bad

theorem error_cost (g : Star u v) (bound : ∀ a, total (cost u v) (a+1) N ≤ C)
    (size : N ≤ 2^k) (A : Nat) :
    total (error u v) (A+1) N ≤ 2+k*(k*C) :=
  cloud (error_le _ _) (origin g) bound size A

end IMark.Long.GrowthCost
