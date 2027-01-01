import IMark.Research.PhaseLogDrop

/-!
# Lower growth orders and every sufficiently late wide interval

Uniformly bounded multiplicity gives two estimates in opposite
directions. The number of discrepancies below a large cutoff is at
most logarithmically many times the extra zeros on any later interval
of ratio 3457. Conversely, many disjoint such intervals fit below the
cutoff, even when their starts have comparable logarithms.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud

variable {u v k j N B C : Nat} {f h : Nat → Nat}

def wide (f : Nat → Nat) (n : Nat) := total f n (3456*n)

def Lower (f : Nat → Nat) (k : Nat) := ∃ B C, ∀ n, B ≤ n → polylog k n ≤ C*f n

theorem Lower.mono (a : Lower f k) (le : ∀ n, f n ≤ h n) : Lower h k := by
  obtain ⟨b,c,lim⟩ := a
  exact ⟨b,c,fun n hn => Nat.le_trans (lim n hn) (Nat.mul_le_mul_left _ (le n))⟩

theorem log_lower (h : 2^j ≤ N) : j ≤ N.log2 := by
  apply Nat.le_of_lt_succ
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt h Nat.lt_log2_self)

/-- Earlier errors are bounded by the size of any one later wide shell. -/
theorem history (g : Star u v) (large : 2^(j+1) ≤ N) :
    total (mismatch u v) 0 (2^j) ≤
      400000000000000000 + j*(7800000000000000 * wide (excess u v) N) := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero,Nat.zero_mul,Nat.add_zero,total,mismatch]
    split <;> omega
  | succ j ih =>
    by_cases late : 200000000000000000 ≤ 2^j
    · have enough : 3*2^j ≤ N := by rw [Nat.pow_succ,Nat.pow_succ] at large; omega
      have prev := ih (by rw [Nat.pow_succ] at large;omega)
      have back := within (mismatch u v) (A := 2^j) (N := 2*2^j)
        (a := 2^j) (n := 2^j) (by omega) (by omega)
      rw [Nat.pow_succ,show 2^j*2=2^j+2^j by omega,total_add,Nat.zero_add,
        Nat.succ_mul j,← Nat.add_assoc]
      exact Nat.add_le_add prev (Nat.le_trans back (shell_transport g late enough))
    have small := upper (f := mismatch u v) (A := 0) (N := 2^(j+1)) (C := 1)
      (fun n _ _ => by unfold mismatch; split <;> omega)
    rw [Nat.pow_succ] at small ⊢
    omega

private theorem cancel {L S : Nat} (th : 2*(C*400000000000000000) ≤ L) (pos : 0 < L)
    (b : L^(k+1) ≤ C*(400000000000000000 + (L-1)*(7800000000000000*S))) :
    L^k ≤ (2*C*7800000000000000)*S := by
  have a := Nat.mul_le_mul_left C
    (Nat.mul_le_mul_right (7800000000000000*S) (show L-1 ≤ L by omega))
  rw [Nat.pow_succ',Nat.mul_add] at b
  have l : L ≤ L*L^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [show L*(2*C*7800000000000000*S) = 2*(C*(L*(7800000000000000*S))) by ac_rfl]
  omega

theorem lower_wide (g : Star u v) (p : Lower (total (mismatch u v) 0) (k+1)) :
    Lower (wide (excess u v)) k := by
  obtain ⟨B,C,b⟩ := p
  refine ⟨2^(B+2*(C*400000000000000000)+1),2^k*(2*C*7800000000000000),?_⟩
  intro N hi
  have big := log_lower hi
  let L := N.log2
  let j := L-1
  have pos : 0 < L := by unfold L; omega
  have eq : j+1 = L := by unfold j;omega
  have tall : B ≤ 2^j := Nat.le_trans (by unfold j L; omega : B ≤ j)
    (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have lim := history g (j := j) (N := N) (by
    rw [eq]; exact Nat.log2_self_le (by unfold L at pos;intro e;subst N;simp at pos))
  have cost : L^(k+1) ≤ polylog (k+1) (2^j) := by
    apply Nat.pow_le_pow_left
    have := log_lower (Nat.le_refl (2^j))
    omega
  have use := Nat.le_trans cost (Nat.le_trans (b _ tall) (Nat.mul_le_mul_left _ lim))
  have done := cancel (by unfold L;omega) pos use
  have cmp := Nat.pow_le_pow_left (show N.log2+1 ≤ 2*L by unfold L at *;omega) k
  rw [Nat.mul_pow] at cmp
  rw [Nat.mul_assoc]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _ done)

private theorem many (b : ∀ n, B ≤ n → polylog k n ≤ C*wide f n)
    (t : Nat) (ht : B ≤ t) (i : Nat) :
    i*t^k ≤ C*total f 0 (2^(t+12*i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let A := 2^(t+12*i)
    have lo : B ≤ A := Nat.le_trans (by omega : B ≤ t+12*i)
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
    have cost : t^k ≤ polylog k A := by
      apply Nat.pow_le_pow_left
      have : t+12*i ≤ A.log2 := log_lower (Nat.le_refl A)
      omega
    have sub : wide f A ≤ total f A (4095*A) := within f (by omega) (by omega)
    have step := Nat.le_trans cost (Nat.le_trans (b A lo) (Nat.mul_le_mul_left _ sub))
    rw [Nat.succ_mul i,Nat.mul_succ 12,← Nat.add_assoc t,Nat.pow_add,
      show 2^(t+12*i)*2^12 = A+4095*A by unfold A;omega,total_add,Nat.zero_add,Nat.mul_add]
    exact Nat.add_le_add ih step

theorem lower_prefix (b : Lower (wide f) k) : Lower (total f 0) (k+1) := by
  obtain ⟨B,C,h⟩ := b
  refine ⟨2^(13*(B+1)),26^(k+1)*C,?_⟩
  intro N hi
  let t := N.log2/13
  have sz := log_lower hi
  have span : 2^(t+12*t) ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold t;omega : t+12*t ≤ N.log2))
      (Nat.log2_self_le (by intro e;subst N;simp at sz))
  have use := many h t (by unfold t;omega) t
  rw [← Nat.pow_succ'] at use
  have cmp := Nat.pow_le_pow_left (show N.log2+1 ≤ 26*t by unfold t;omega) (k+1)
  rw [Nat.mul_pow] at cmp
  rw [Nat.mul_assoc]
  exact Nat.le_trans cmp (Nat.mul_le_mul_left _ (Nat.le_trans use
    (Nat.mul_le_mul_left _ (within f (Nat.le_refl _) (Nat.add_le_add_left span 0)))))

theorem lower_iff_wide (g : Star u v) (k : Nat) :
    Lower (total (mismatch u v) 0) (k+1) ↔ Lower (wide (excess u v)) k :=
  ⟨lower_wide g,fun h => (lower_prefix h).mono
    (fun _ => mono (fun i _ _ => excess_le u v i))⟩

theorem lower_excess_iff_wide (g : Star u v) (k : Nat) :
    Lower (total (excess u v) 0) (k+1) ↔ Lower (wide (excess u v)) k :=
  ⟨fun h => lower_wide g (h.mono (fun _ => mono (fun i _ _ => excess_le u v i))),
    lower_prefix⟩

theorem lower_iff_wide_mismatch (g : Star u v) (k : Nat) :
    Lower (total (mismatch u v) 0) (k+1) ↔ Lower (wide (mismatch u v)) k :=
  ⟨fun h => (lower_wide g h).mono (fun _ => mono (fun i _ _ => excess_le u v i)),
    lower_prefix⟩

end IMark.Long.PhaseAverage
