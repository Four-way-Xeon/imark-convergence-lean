import IMark.Research.GrowthCloud
import IMark.Research.PhaseDensity

/-!
# Counting witnesses on several scales

If each event has a witness on one of D scales, and a fixed witness
at a fixed scale can only account for positions in a window of length
P, then the total event count is at most DP times the witness count.
We allow a source weight of up to two, to include the full shortfall
of a five-heap window.
-/

namespace IMark.Long.GrowthRough

open GrowthCloud Density PhaseDensity

variable {f g : Nat → Nat} {A N L M C P D B : Nat}

private theorem narrow (cap : ∀ n, f n ≤ C)
    (sep : ∀ n m, A ≤ n → n+P ≤ m → 0 < f n → 0 < f m → False) :
    total f A N ≤ P*C := by
  induction N generalizing A with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    by_cases h : f A = 0
    · rw [total,h,Nat.zero_add]
      exact ih fun n m lo => sep n m (by omega)
    by_cases short : N+1 ≤ P
    · exact Nat.le_trans (upper (fun n _ _ => cap n)) (Nat.mul_le_mul_right C short)
    rw [show N+1 = P+(N+1-P) by omega,total_add]
    have tail : total f (A+P) (N+1-P) ≤ (N+1-P)*0 := by
      apply upper
      intro m lo _
      exact Nat.le_of_not_gt (sep A m (by omega) lo (by omega))
    have := upper (f := f) (A := A) (N := P) (fun n _ _ => cap n)
    omega

theorem witnesses (R : Nat → Nat → Nat → Prop) (cap : ∀ n, f n ≤ 2)
    (hit : ∀ n, A ≤ n → n < A+N → 0 < f n →
      ∃ d m, d < D ∧ L ≤ m ∧ m < L+M ∧ 0 < g m ∧ R d n m)
    (sep : ∀ d n n' m, d < D → A ≤ n → n+P ≤ n' → R d n m → R d n' m → False) :
    total f A N ≤ 2*D*P*total g L M := by
  classical
  let w (d m n : Nat) := if R d n m then g m+g m else 0
  have bound (d : Nat) (hd : d < D) (m : Nat) :
      total (w d m) A N ≤ P*(g m+g m) := by
    apply narrow (fun n => by unfold w; split <;> omega)
    intro n n' lo far h h'
    exact sep d n n' m hd lo far
      (by unfold w at h; split at h <;> first | assumption | omega)
      (by unfold w at h'; split at h' <;> first | assumption | omega)
  have inside (d : Nat) (hd : d < D) :
      total (fun n => total (fun m => w d m n) L M) A N ≤ P*(total g L M+total g L M) := by
    rw [swap (w d)]
    have cost : total (fun m => P*(g m+g m)) L M = P*(total g L M+total g L M) := by
      clear hit
      induction M generalizing L with
      | zero => simp [total]
      | succ M ih =>
        rw [total,ih,total,← Nat.mul_add]
        congr 1
        omega
    rw [← cost]
    exact mono fun m _ _ => bound d hd m
  let bill (d n : Nat) := total (fun m => w d m n) L M
  have pay (n : Nat) (lo : A ≤ n) (hi : n < A+N) :
      f n ≤ total (fun d => bill d n) 0 D := by
    by_cases pos : 0 < f n
    · obtain ⟨d,m,hd,ml,mh,paid,ok⟩ := hit n lo hi pos
      have h := item (fun j => w d j n) ml mh
      have h' := item (fun k => bill k n) (A := 0) (a := d) (N := D) (by omega) (by omega)
      change w d m n ≤ bill d n at h
      rw [show w d m n = g m+g m by unfold w; rw [ite_eq_left ok]] at h
      have := cap n
      omega
    omega
  apply Nat.le_trans (mono pay)
  rw [swap bill,show 2*D*P*total g L M = D*(P*(total g L M+total g L M)) by
    rw [← Nat.two_mul]; ac_rfl]
  exact upper fun d _ hi => inside d (by omega)

/-- The common comparison interval is [A/432, 7(A+N)). -/
def Comparison (f g : Nat → Nat) (C : Nat) : Prop :=
  ∀ A N, 77760 ≤ A → total f A N ≤ C*total g (A/432) (7*(A+N)-A/432)

def Frequent (f : Nat → Nat) : Prop :=
  ∃ K S : Nat, 0 < K ∧ ∀ N, S ≤ N → N ≤ K*total f 0 N

theorem geometric (h : Rare g B C) (lo : B ≤ A) (k : Nat) :
    total g A (3^k*A-A) ≤ k*C := by
  induction k generalizing A with
  | zero => simp [total]
  | succ k ih =>
    have e : 3*A ≤ 3^k*(3*A) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,Nat.mul_assoc,show 3^k*(3*A)-A = 2*A+(3^k*(3*A)-3*A) by omega,
      total_add,show A+2*A = 3*A by omega,Nat.succ_mul k C,Nat.add_comm (k*C)]
    exact Nat.add_le_add (h _ lo) (ih (by omega))

theorem Comparison.rare (h : Comparison f g C) (rare : Rare g B D) :
    Rare f (77760+432*B) (C*(9*D)) := by
  intro n lo
  apply Nat.le_trans (h n (2*n) (by omega))
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (geometric rare (A := n/432) (by omega) 9)
  exact within g (Nat.le_refl _) (by rw [show 3^9 = 19683 by decide]; omega)

theorem Comparison.frequent (h : Comparison f g C) (hc : 0 < C) (freq : Frequent f) :
    Frequent g := by
  obtain ⟨K,S,hk,r⟩ := freq
  let J := K*total f 0 77760
  refine ⟨28*K*C,7*(77760+S+2*J+1),Nat.mul_pos (by omega) hc,?_⟩
  intro N lo
  let X := N/7
  have size : 77760+S+2*J+1 ≤ X := by unfold X; omega
  have line := r X (by omega)
  have cut : total f 0 X = total f 0 77760 + total f 77760 (X-77760) := by
    have := total_add f 0 77760 (X-77760)
    rwa [Nat.zero_add,Nat.add_sub_of_le (by omega : 77760 ≤ X)] at this
  rw [cut,Nat.mul_add] at line
  have small : total f 77760 (X-77760) ≤ C*total g 0 N := by
    apply Nat.le_trans (h _ _ (by omega))
    apply Nat.mul_le_mul_left
    exact within g (by omega) (by unfold X; omega)
  have bound := Nat.mul_le_mul_left K small
  rw [Nat.mul_assoc,Nat.mul_assoc]
  unfold J X at *
  omega

end IMark.Long.GrowthRough
