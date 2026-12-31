import IMark.Research.GrowthLocal
import IMark.Research.OutcomeLoss

/-!
# The prefix shortfall on the branch of pointwise failure

The additive 7 in loss keeps all subtractions exact on natural numbers.
Every linear estimate below is in the ternary exponent, not heap size.
-/

namespace IMark.Long.OutcomeLoss

open Rank Density PhaseDensity IMark.GrowthDisk

variable {u v n m p d a s r j : Nat}

/-- Five times the missing number of zero outcomes relative to 2/5,
plus a boundary correction. -/
def loss (u v n : Nat) : Nat := 2*n+7-5*count u v 0 n

theorem loss_eq (g : Star u v) (n : Nat) :
    loss u v n + 5*count u v 0 n = 2*n+7 :=
  Nat.sub_add_cancel (count_le g 0 n)

theorem compare (g : Star u v) (hn : n ≤ m) : loss u v n ≤ loss u v m+7 := by
  have := count_le (u := u) (v := v) g n (m-n)
  have h₁ := loss_eq g n
  have h₂ := loss_eq g m
  have add := total_add (mark u v) 0 n (m-n)
  rw [Nat.add_sub_of_le hn, Nat.zero_add] at add
  unfold count at *
  omega

def Allowed (u p : Nat) : Prop :=
  if u = 1 then ∃ r, 0 < r ∧ p = 10*r else ∃ r, (r = 3 ∨ 5 ≤ r) ∧ p = 5*r

def Linear (u v p : Nat) : Prop :=
  ∃ C, ∀ j n : Nat, 3^j ≤ n → n < 3^(j+1) →
    loss u v n ≤ p*j+C ∧ p*j ≤ loss u v n+C

/-- Telescoping on the sequence a,3a,9a,... determines all large
prefixes up to a bounded additive error by almost monotonicity. -/
theorem linear_of_steps (g : Star u v) (ha : s+3 ≤ a)
    (steps : ∀ j : Nat, 5*count u v (a*3^j-s) (2*(a*3^j))+p = 4*(a*3^j)) :
    Linear u v p := by
  let X (t : Nat) := a*3^t-s
  have base (t : Nat) : 3^(t+1) ≤ X t := by
    have ht := Nat.pow_pos (n := t) (by decide : 0 < 3)
    have h := Nat.mul_le_mul_right (3^t) ha
    have z := Nat.le_mul_of_pos_right s ht
    rw [Nat.add_mul] at h
    unfold X
    rw [Nat.pow_succ]
    omega
  have top (t : Nat) : X t ≤ 3^(t+a) := by
    have := Nat.mul_le_mul_right (3^t) (Nat.le_of_lt (Nat.lt_pow_self (a := 3) (n := a) (by decide)))
    unfold X
    rw [Nat.add_comm t a,Nat.pow_add]
    omega
  have exactStep (t : Nat) : loss u v (X (t+1)) = loss u v (X t)+p := by
    have lower := Nat.le_mul_of_pos_right a (Nat.pow_pos (n := t) (by decide : 0 < 3))
    have eq : X (t+1) = X t+2*(a*3^t) := by
      unfold X
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
    have q := loss_eq g (X t)
    have w := loss_eq g (X (t+1))
    have e := steps t
    have add := total_add (mark u v) 0 (X t) (2*(a*3^t))
    rw [Nat.zero_add,← eq] at add
    change 5*count u v (X t) (2*(a*3^t))+p = _ at e
    unfold count at *
    omega
  have series (t : Nat) : loss u v (X t) = loss u v (X 0)+p*t := by
    induction t with
    | zero => simp
    | succ t ih => rw [exactStep,ih,Nat.mul_succ]; omega
  refine ⟨loss u v (X 0)+p*a+7,?_⟩
  intro j n lo hi
  have upper := compare g (Nat.le_trans (Nat.le_of_lt hi) (base j))
  rw [series] at upper
  refine ⟨by omega,?_⟩
  by_cases e : a ≤ j
  · have bound := top (j-a)
    rw [Nat.sub_add_cancel e] at bound
    have lower := compare g (Nat.le_trans bound lo)
    rw [series] at lower
    have sum : p*(j-a)+p*a = p*j := by rw [← Nat.mul_add,Nat.sub_add_cancel e]
    omega
  · have := Nat.mul_le_mul_left p (Nat.le_of_not_ge e)
    omega

theorem linear_of_failure (g : Star u v) (h : ¬ Pointwise u v) :
    ∃ p, Allowed u p ∧ Linear u v p := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r,N,hr,f⟩ := Phase14.Tail.exact_of_failure h
    refine ⟨10*r,by simp only [Allowed, ite_true]; exact ⟨r,hr,rfl⟩,?_⟩
    apply linear_of_steps (u := 1) (v := 4) (a := 5*(N+1)) (s := 1)
      (Or.inl ⟨rfl,rfl⟩) (by omega)
    intro j
    have z := Nat.le_mul_of_pos_right (N+1) (Nat.pow_pos (n := j) (by decide : 0 < 3))
    have e := f ((N+1)*3^j) (by omega)
    rw [Nat.mul_assoc, show 2*(5*((N+1)*3^j)) = 10*((N+1)*3^j) by omega]
    omega
  · obtain ⟨N,r,hr,f⟩ := RayCounts.failure_forces h
    refine ⟨5*r,by simp only [Allowed, show (2:Nat) ≠ 1 by decide, ite_false]; exact ⟨r,hr,rfl⟩,?_⟩
    apply linear_of_steps (u := 2) (v := 3) (a := 120*(N+1)) (s := 6)
      (Or.inr ⟨rfl,rfl⟩) (by omega)
    intro j
    have z := Nat.le_mul_of_pos_right (N+1) (Nat.pow_pos (n := j) (by decide : 0 < 3))
    let n := (N+1)*3^j
    have e := f n (by unfold n; omega) 1
    rw [Nat.one_mul,Nat.pow_one, show 120*(n*3-n) = 2*(120*n) by omega] at e
    rw [Nat.mul_assoc 120]
    unfold n at e
    omega

end IMark.Long.OutcomeLoss
