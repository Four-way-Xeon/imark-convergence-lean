import IMark.Research.GrowthEnds

/-!
# Pairing the counts at m and 2m

Only the odd starts, the terminal half, and failures of a local
comparison on a doubling edge contribute to the discrepancy.
This avoids counting every smooth descendant as an unsigned error.
-/

namespace IMark.Long.GrowthPairs

open Density GrowthCloud GrowthCost GrowthHigh GrowthEnds
open Rank (Star Pointwise)

variable {u v j n A B N C k : Nat} {f h : Nat → Nat}

def Close (a b r : Nat) := a ≤ b+r ∧ b ≤ a+r

theorem Close.sum {w : Nat → Nat} (bound : ∀ i, A ≤ i → Close (f i) (h i) (C*w i)) (N : Nat) :
    Close (total f A N) (total h A N) (C*total w A N) := by
  induction N generalizing A with
  | zero => simp [Close,total]
  | succ N ih =>
    have h₀ := bound A (Nat.le_refl _)
    have h₁ := ih (A := A+1) (fun _ hi => bound _ (by omega))
    rw [total,total,total,Nat.mul_add]
    unfold Close at *
    omega

def pairs (f : Nat → Nat) (n : Nat) := f n+f (2*n)

def starts (f : Nat → Nat) (n : Nat) := if 2 ∣ n then 0 else f n

private theorem odds_and_evens (f : Nat → Nat) (N : Nat) :
    total f 1 N = total (starts f) 1 N + total (fun n => f (2*n)) 1 (N/2) := by
  rw [← lift_prefix,← add]
  congr 1
  funext n
  unfold starts lift
  by_cases e : 2 ∣ n
  · simp only [ite_eq_left e,Nat.zero_add,Nat.mul_div_cancel' e]
  · rw [ite_eq_right e,ite_eq_right e,Nat.add_zero]

theorem pairing (f : Nat → Nat) (N : Nat) :
    2*total f 1 N = total (pairs f) 1 (N/2) + total (starts f) 1 N +
      total f (N/2+1) (N-N/2) := by
  have halves := total_add f 1 (N/2) (N-N/2)
  rw [Nat.add_sub_of_le (by omega : N/2 ≤ N),Nat.add_comm 1 (N/2)] at halves
  have := odds_and_evens f N
  unfold pairs
  rw [add]
  omega

theorem pairs_le (f : Nat → Nat) (N : Nat) :
    total (pairs f) 1 (N/2) ≤ 2*total f 1 N := by
  have := pairing f N
  omega

def actual (u v j m : Nat) := total (occurs u v j) (5*m) 5

theorem actual_total (u v j A N : Nat) :
    total (actual u v j) A N = total (occurs u v j) (5*A) (5*N) := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total,ih,Nat.mul_succ 5 N,Nat.add_comm (5*N),total_add,Nat.mul_succ 5 A]
    rfl

def histogram (j c : Nat) :=
  (if c = j then 1 else 0) + (if j = 0 then 2 else if j = 1 ∨ j = 2 then 1 else 0)

theorem actual_good (g : Star u v) (hn : 0 < n) (z : cost u v n = 0) (j : Nat) :
    actual u v j n = histogram j (value u v (5*n)) := by
  have size : u < 5 ∧ v < 5 := by unfold Star at g; omega
  have a : value u v (5*n+u) = 0 := (ordinary z (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; omega)
  have b : value u v (5*n+v) = 0 := (ordinary z (by omega) (by omega)).1.mpr
    (by unfold Matching.Ideal; omega)
  rw [actual,reorder g]
  unfold occurs histogram
  rw [a,b]
  rcases sides g hn z with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> grind

theorem expected_good (j n : Nat) :
    expected j n = histogram j (GrowthBits.symbol (GrowthParity.odd n)) := by
  unfold expected histogram GrowthParity.even GrowthBits.symbol
  cases GrowthParity.odd n <;> grind

private theorem balanced (g : Star u v) (hn : 0 < n) (j : Nat)
    (c : cost u v n = 0) (d : cost u v (2*n) = 0)
    (h : high u v n = 0) (k : high u v (2*n) = 0) :
    pairs (actual u v j) n = pairs (expected j) n := by
  have distinct := separate g (d := 2) (.inl rfl) hn
  have first := high_zero.mp h
  have second := high_zero.mp k
  have flip := GrowthParity.flip (d := 2) (.inl rfl) (n := 2*n) (by omega) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at flip
  unfold pairs
  rw [actual_good g hn c,actual_good g (by omega) d,expected_good,expected_good _ (2*n),flip]
  have both : (value u v (5*n) = 1 ∧ value u v (5*(2*n)) = 2) ∨
      (value u v (5*n) = 2 ∧ value u v (5*(2*n)) = 1) := by omega
  rcases both with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> cases GrowthParity.odd n <;>
    simp only [GrowthBits.symbol,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] <;>
    omega

noncomputable def edge (u v n : Nat) := cost u v n+high u v n

theorem edge_charge (g : Star u v) (hn : 0 < n) (j : Nat) :
    Close (pairs (actual u v j) n) (pairs (expected j) n) (10*pairs (edge u v) n) := by
  by_cases z : pairs (edge u v) n = 0
  · simp only [pairs,edge] at z
    have eq := balanced g hn j (by omega) (by omega) (by omega) (by omega)
    unfold Close
    rw [eq]
    omega
  have small (x : Nat) : actual u v j x ≤ 5*1 := upper fun _ _ _ => occurs_le _ _ _ _
  have := small n
  have := small (2*n)
  have := expected_le j n
  have := expected_le j (2*n)
  unfold Close pairs at *
  omega

noncomputable def root (u v n : Nat) := cost u v n + oddError u v n

theorem root_charge (g : Star u v) (hn : 0 < n) (j : Nat) :
    Close (starts (actual u v j) n) (starts (expected j) n) (5*root u v n) := by
  unfold starts root oddError
  by_cases e : 2 ∣ n
  · simp [e,Close]
  · rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
    exact charge g hn j

/-- The same constant can control logarithmic cost in arbitrary
blocks and bounded cost on blocks no longer than their first index. -/
structure Budget (u v C : Nat) : Prop where
  all : ∀ k N, N ≤ 2^k → ∀ A, total (cost u v) (A+1) N ≤ C*(k+1)
  late : ∀ A N, N ≤ A+1 → total (cost u v) (A+1) N ≤ C

theorem budget (g : Star u v) (fail : ¬ Pointwise u v) : ∃ C, Budget u v C := by
  obtain ⟨C,h⟩ := local_cost g fail
  obtain ⟨D,l⟩ := short_cost g fail
  exact ⟨C+D,fun k N size A => Nat.le_trans (h k N size A) (Nat.mul_le_mul_right _ (by omega)),
    fun A N size => Nat.le_trans (l A N size) (by omega)⟩

private theorem poly (C k : Nat) :
    C*(k+1) ≤ C*(k+1)^2 ∧ k*(C*(k+1)) ≤ C*(k+1)^2 ∧
    k*(k*C) ≤ C*(k+1)^2 ∧ 1 ≤ (k+1)^2 := by
  have h : k+1 ≤ (k+1)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨Nat.mul_le_mul_left _ h,?_,?_,by omega⟩
  · rw [Nat.mul_left_comm,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  · rw [← Nat.mul_assoc,Nat.mul_comm (k*k),Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem Budget.edge_le (h : Budget u v C) (g : Star u v)
    (size : N ≤ 2^k) (A : Nat) :
    total (edge u v) (A+1) N ≤ 2*(C*(k+1)^2)+1 := by
  have := count_high g h.all size A
  have := h.all _ _ size A
  have := (poly C k).1
  unfold edge
  rw [add]
  omega

theorem Budget.root_le (h : Budget u v C) (g : Star u v)
    (size : N ≤ 2^k) (A : Nat) :
    total (root u v) (A+1) N ≤ 2*(C*(k+1)^2)+1 := by
  have := odd_bound g (h.all _ _ size) size A
  have := h.all _ _ size A
  obtain ⟨a,b,_⟩ := poly C k
  unfold root
  rw [add]
  omega

theorem Budget.terminal (h : Budget u v C) (g : Star u v)
    (size : N ≤ 2^k) (late : N ≤ A+1) (j : Nat) :
    Close (total (actual u v j) (A+1) N) (total (expected j) (A+1) N)
      (10*(C*(k+1)^2)+10) := by
  have bound := terminal_bound g h.late size late
  have := h.all _ _ size A
  obtain ⟨a,_,b,_⟩ := poly C k
  have price := charged g A N j
  dsimp only at price
  rw [actual_total]
  unfold Close
  omega

theorem Budget.prefix (h : Budget u v C) (g : Star u v) (size : N ≤ 2^k) (j : Nat) :
    Close (total (actual u v j) 1 N) (total (expected j) 1 N)
      ((60*C+35)*(k+1)^2) := by
  have pair := Close.sum (A := 1) (fun n hn => edge_charge g (n := n) hn j) (N/2)
  have odd := Close.sum (A := 1) (fun n hn => root_charge g (n := n) hn j) N
  have last := h.terminal g (N := N-N/2) (k := k) (A := N/2) (by omega) (by omega) j
  have ep := pairs_le (edge u v) N
  have top : total (edge u v) 1 N ≤ 2*(C*(k+1)^2)+1 := h.edge_le g size 0
  have low : total (root u v) 1 N ≤ 2*(C*(k+1)^2)+1 := h.root_le g size 0
  have p := pairing (actual u v j) N
  have t := pairing (expected j) N
  have := (poly C k).2.2.2
  unfold Close at *
  rw [Nat.add_mul,Nat.mul_assoc 60]
  omega

/-- The comparison error for the histogram of true blocks has
quadratic logarithmic order on arbitrary intervals. -/
theorem Budget.interval (h : Budget u v C) (g : Star u v) (size : N ≤ 2^k) (A j : Nat) :
    Close (total (actual u v j) (A+1) N) (total (expected j) (A+1) N)
      (8*(60*C+35)*(k+1)^2) := by
  by_cases late : N ≤ A+1
  · have bound := h.terminal g size late j
    have := (poly C k).2.2.2
    unfold Close at *
    rw [Nat.mul_assoc 8,Nat.add_mul,Nat.mul_assoc 60]
    omega
  have hi : A+N ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
  have p := h.prefix g hi j
  have t := h.prefix g (k := k+1) (N := A) (by omega) j
  have ratio := Nat.pow_le_pow_left (show k+1+1 ≤ 2*(k+1) by omega) 2
  rw [Nat.mul_pow] at ratio
  have r := Nat.mul_le_mul_left (60*C+35) ratio
  rw [Nat.mul_left_comm (60*C+35) (2^2)] at r
  unfold Close at *
  rw [total_add,total_add,Nat.add_comm 1 A] at p
  rw [Nat.mul_assoc]
  omega

end IMark.Long.GrowthPairs
