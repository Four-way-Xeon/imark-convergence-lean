import IMark.Research.PhaseLogRate
import IMark.Research.PhaseShellTransport

/-!
# The exact one-logarithm drop from prefix to shell bounds

A discrepancy anywhere in [M,3M) is counted again, up to constant
multiplicity, in each of floor(log₂ M)+1 disjoint later intervals.
Their total span is polynomial in M. This is enough to recover the
missing logarithm in the elementary shell-to-prefix summation bound.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud

variable {u v k M N C : Nat} {f H : Nat → Nat}

def Shell (f H : Nat → Nat) := ∃ C, ∀ n, total f n (2*n) ≤ C*H n

/-- Count any number of disjoint later images. -/
theorem repeat_transport (g : Star u v) (hm : 200000000000000000 ≤ M)
    (h : 3*M ≤ N) (j : Nat) :
    j*total (mismatch u v) M (2*M) ≤
      7800000000000000 * total (excess u v) 0 (2^(12*j)*N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let A := 2^(12*j)*N
    have base : N ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have next := shell_transport g hm (Nat.le_trans h base)
    have inside := within (excess u v) (A := A) (N := 4095*A)
      (a := A) (n := 3456*A) (by omega) (by omega)
    rw [Nat.succ_mul j,Nat.mul_succ 12,Nat.pow_add,
      show 2^(12*j)*2^12*N = A+4095*A by
        rw [Nat.mul_right_comm]; unfold A;omega,
      total_add,Nat.zero_add,Nat.mul_add]
    exact Nat.add_le_add ih (Nat.le_trans next (Nat.mul_le_mul_left _ inside))

private theorem bit_length (j : Nat) : (2^j).log2 ≤ j :=
  log_upper (by rw [Nat.pow_succ];have := Nat.pow_pos (n := j) (by decide : 0 < 2); omega)

/-- A logarithmic exponent saved on every multiplicative interval. -/
theorem shell_of_prefix (g : Star u v)
    (lim : ∀ n, total (excess u v) 0 n ≤ C*polylog (k+1) n) (M : Nat) :
    total (mismatch u v) M (2*M) ≤
      (400000000000000000 + 7800000000000000*C*16^(k+1)) * polylog k M := by
  rw [Nat.add_mul]
  by_cases hm : 200000000000000000 ≤ M
  · let L := M.log2+1
    have pos : 0 < L := by unfold L;omega
    have size : M < 2^L := Nat.lt_log2_self
    have start : 3*M ≤ 2^(L+2) := by rw [Nat.pow_add];omega
    have count := repeat_transport g hm start L
    rw [← Nat.pow_add] at count
    have cost : polylog (k+1) (2^(12*L+(L+2))) ≤ (16*L)^(k+1) := by
      apply Nat.pow_le_pow_left
      have := bit_length (12*L+(L+2))
      omega
    have cap := Nat.le_trans count (Nat.mul_le_mul_left _ (Nat.le_trans
      (lim _) (Nat.mul_le_mul_left _ cost)))
    rw [Nat.mul_pow,show L^(k+1) = L*L^k by rw [Nat.pow_succ']] at cap
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.le_of_mul_le_mul_left _ pos
    change _ ≤ L*(_*L^k)
    exact Nat.le_trans cap (Nat.le_of_eq (by ac_rfl))
  have lo := upper (A := M) (N := 2*M) (f := mismatch u v)
    (C := 1) (fun n _ _ => by unfold mismatch;split <;> omega)
  have := polylog_pos k M
  omega

/-- The converse applies to any natural-valued weight. -/
theorem prefix_of_shell (h : Shell f (polylog k)) : Prefix f (polylog (k+1)) := by
  obtain ⟨c,b⟩ := h
  refine ⟨f 0+c,fun n => ?_⟩
  have all (i : Nat) (hi : i ≤ n.log2+1) :
      total f 0 (2^i) ≤ f 0 + i*(c*polylog k n) := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      have localBound := within f (A := 2^i) (N := 2*2^i)
        (a := 2^i) (n := 2^i) (by omega) (by omega)
      have cost : polylog k (2^i) ≤ polylog k n :=
        Nat.pow_le_pow_left (show (2^i).log2+1 ≤ n.log2+1 by have := bit_length i;omega) _
      have step := Nat.le_trans localBound (Nat.le_trans (b _) (Nat.mul_le_mul_left _ cost))
      rw [Nat.pow_succ,show 2^i*2=2^i+2^i by omega,total_add,Nat.zero_add,Nat.succ_mul i]
      have := ih (by omega)
      omega
  refine Nat.le_trans (within f (Nat.le_refl _) (Nat.add_le_add_left
    (Nat.le_of_lt Nat.lt_log2_self) _)) (Nat.le_trans (all _ (Nat.le_refl _)) ?_)
  rw [Nat.add_mul (f 0)]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ (polylog_pos _ _))
  rw [Nat.mul_left_comm,polylog,polylog,Nat.pow_succ']
  exact Nat.le_refl _

theorem shell_iff_prefix (g : Star u v) (k : Nat) :
    Shell (mismatch u v) (polylog k) ↔ Prefix (excess u v) (polylog (k+1)) := by
  constructor
  · intro shell
    obtain ⟨c,b⟩ := prefix_of_shell shell
    exact ⟨c,fun n => Nat.le_trans (mono (fun i _ _ => excess_le u v i)) (b n)⟩
  rintro ⟨c,b⟩
  exact ⟨_,shell_of_prefix g b⟩

theorem shell_iff_excess (g : Star u v) (k : Nat) :
    Shell (mismatch u v) (polylog k) ↔ Shell (excess u v) (polylog k) := by
  constructor
  · rintro ⟨c,b⟩
    exact ⟨c,fun n => Nat.le_trans (mono (fun i _ _ => excess_le u v i)) (b n)⟩
  exact fun h => (shell_iff_prefix g k).mpr (prefix_of_shell h)

/-- Sharp change in exponent, valid for either starred game. -/
theorem loss_iff_shell (g : Star u v) (k : Nat) :
    LossBound u v (polylog (k+1)) ↔ Shell (mismatch u v) (polylog k) := by
  rw [loss_polylog g]
  constructor
  · rintro ⟨c,b⟩
    exact (shell_iff_prefix g k).mpr
      ⟨c,fun n => Nat.le_trans (mono (fun i _ _ => excess_le u v i)) (b n)⟩
  exact prefix_of_shell

theorem loss_iff_excess_shell (g : Star u v) (k : Nat) :
    LossBound u v (polylog (k+1)) ↔ Shell (excess u v) (polylog k) :=
  (loss_iff_shell g k).trans (shell_iff_excess g k)


private theorem price (g : Star u v) (M : Nat) :
    total (deficit u v) M (2*M) ≤ 5*(total (mismatch u v) M (2*M)+4) := by
  refine Nat.le_trans (mono (fun n _ _ => reverse g n)) ?_
  let f := mismatch u v
  have shift (i a n : Nat) : total (fun x => f (x+i)) a n = total f (a+i) n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [total,ih,total.eq_2 f,show a+1+i = a+i+1 by omega]
  rw [show (fun n => total (mismatch u v) n 5) = fun n => total (fun i => f (n+i)) 0 5
    by rfl, swap (fun i n => f (n+i))]
  apply upper
  intro i _ hi
  rw [shift]
  have a := within f (A := M) (a := M+i) (n := 2*M) (N := 2*M+4) (by omega) (by omega)
  rw [total_add] at a
  have b := upper (f := f) (A := M+2*M) (N := 4) (C := 1)
    (fun n _ _ => by unfold f mismatch;split <;> omega)
  change _ ≤ total f M (2*M) + 4
  omega

theorem loss_iff_deficit_shell (g : Star u v) (k : Nat) :
    LossBound u v (polylog (k+1)) ↔ Shell (deficit u v) (polylog k) := by
  constructor
  · intro bound
    obtain ⟨c,b⟩ := (loss_iff_shell g k).mp bound
    refine ⟨5*(c+4),fun n => Nat.le_trans (price g n) ?_⟩
    rw [Nat.mul_assoc,Nat.add_mul]
    have := b n
    have := polylog_pos k n
    omega
  exact fun shell => (loss_prefix g (polylog_pos _)).mpr (prefix_of_shell shell)

/-- Formulation needing only counts of losing heaps on [n,3n). -/
theorem loss_iff_shell_counts (g : Star u v) (k : Nat) :
    LossBound u v (polylog (k+1)) ↔
      ∃ C, ∀ n, 4*n ≤ 5*count u v n (2*n) + C*polylog k n := by
  rw [loss_iff_deficit_shell g k]
  constructor
  · rintro ⟨c,b⟩
    refine ⟨c+15,fun n => ?_⟩
    have := GrowthRough.deficit_lower g n (2*n)
    have := b n
    have := polylog_pos k n
    rw [Nat.add_mul]
    omega
  rintro ⟨c,b⟩
  refine ⟨c+7,fun n => ?_⟩
  have := deficit_upper g n (2*n)
  have := b n
  have := polylog_pos k n
  rw [Nat.add_mul]
  omega

end IMark.Long.PhaseAverage
