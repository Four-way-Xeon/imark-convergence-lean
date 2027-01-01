import IMark.Research.RayBirthBand
import IMark.Research.RayBirthPopulation

/-!
# A dichotomy for simultaneous odd marks

At a ternary cut N, the net count is rises before 3N+4 minus stops
before N. On the finite-catalogue branch this is eventually constant.
On the pointwise branch a logarithmic peak occurs in every sufficiently
late interval of a fixed multiplicative width. The cumulative count
on just the progression 10n+3 then has a log-square lower bound.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Ternary

variable {k N M : Nat}

private theorem more (lo : N ≤ M) : tally Marked N ≤ tally Marked M := by
  unfold tally
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro x hx
  obtain ⟨a,b⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp a) lo),b⟩

private theorem climb (pk : 0 < k) {L : Nat}
    (avoid : ∀ i, i < L → tally Rise (3*(3^i*M)+4) < k+tally Stop (3^i*M)) :
    tally Marked (3^L*M) ≤ tally Marked M+L*(k-1) := by
  induction L with
  | zero => simp
  | succ l ih =>
    have prev := ih (fun i hi => avoid i (by omega))
    have cap := avoid l (by omega)
    have eq := balance (3^l*M)
    have top := more (by omega : 3*(3^l*M) ≤ 3*(3^l*M)+4)
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_mul l]
    omega

theorem net_peaks (pw : Pointwise 1 4) :
    ∃ C L : Nat, 0 < C ∧ 0 < L ∧ ∀ k M, 0 < k → 3^(C*k) ≤ M →
      ∃ i, i < L ∧ k+tally Stop (3^i*M) ≤ tally Rise (3*(3^i*M)+4) := by
  obtain ⟨C,H,pc,ph,wide⟩ := wide_marks pw
  refine ⟨C*H,H,Nat.mul_pos pc ph,ph,?_⟩
  intro k M pk lo
  rw [Nat.mul_assoc] at lo
  have many := wide _ _ (Nat.mul_pos ph pk) lo
  have high := more (Nat.mul_le_mul_right M
    (Nat.le_of_lt (Nat.lt_pow_self (n := H) (by decide : 1 < 3))))
  apply Classical.byContradiction
  intro no
  have small := climb (M := M) (L := H) pk (fun i hi =>
    Nat.lt_of_not_ge fun hit => no ⟨i,hi,hit⟩)
  have := Nat.mul_lt_mul_of_pos_left (by omega : k-1 < k) ph
  omega

theorem pointwise_iff_net :
    Pointwise 1 4 ↔ ∀ k, ∃ N, k+tally Stop N ≤ tally Rise (3*N+4) := by
  constructor
  · intro pw k
    obtain ⟨C,L,_,_,peaks⟩ := net_peaks pw
    obtain ⟨i,_,e⟩ := peaks (k+1) (3^(C*(k+1))) (by omega) (Nat.le_refl _)
    exact ⟨3^i*3^(C*(k+1)),by omega⟩
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨P,h⟩ := failure_iff_last.mp fail
  obtain ⟨N,high⟩ := all (P+10)
  have bound : tally Rise (3*N+4) ≤ P+9 := by
    let src := (List.range (3*N+4)).filter fun x => decide (Rise x)
    have nd : src.Nodup := List.nodup_range.filter _
    have sub : src ⊆ List.range (P+9) := by
      intro x hx
      exact List.mem_range.mpr (Nat.lt_succ_of_le (h.clear.rise_bound
        (of_decide_eq_true (List.mem_filter.mp hx).2)))
    exact Nat.le_trans (nd.length_le_of_subset sub) (by simp)
  omega

private theorem accumulate {H : Nat} (ph : 0 < H)
    (wide : ∀ N, M ≤ N → k+tally Marked N ≤ tally Marked (H*N)) (i : Nat) :
    i*k ≤ tally Marked (H^i*M) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := wide _ (Nat.le_mul_of_pos_left M (Nat.pow_pos (n := i) ph))
    rw [Nat.succ_mul,Nat.pow_succ',Nat.mul_assoc]
    omega

/-- A lower bound on the single residue 3 modulo 10. -/
theorem mark_square (pw : Pointwise 1 4) :
    ∃ D : Nat, 0 < D ∧ ∀ k N, 0 < k → 3^(D*k) ≤ N → k*k ≤ tally Marked N := by
  obtain ⟨C,H,pc,ph,wide⟩ := wide_marks pw
  refine ⟨H+C,by omega,?_⟩
  intro k N pk lo
  rw [Nat.add_mul,Nat.pow_add,Nat.pow_mul] at lo
  have cap := Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_pow_self (n := H) (by decide : 1 < 3))) k
  have bound := Nat.le_trans (Nat.mul_le_mul_right (3^(C*k)) cap) lo
  exact Nat.le_trans (accumulate (M := 3^(C*k)) ph (fun n hn => wide k n pk hn) k) (more bound)

theorem pointwise_iff_mark_square : Pointwise 1 4 ↔
    ∃ D : Nat, 0 < D ∧ ∀ k, 0 < k → k*k ≤ tally Marked (3^(D*k)) := by
  constructor
  · intro pw
    obtain ⟨D,d,low⟩ := mark_square pw
    exact ⟨D,d,fun k hk => low _ _ hk (Nat.le_refl _)⟩
  rintro ⟨D,_,low⟩
  apply pointwise_iff_net.mpr
  intro k
  by_cases pk : 0 < k
  · apply Classical.byContradiction
    intro no
    let t := D*(k-1)+1
    have pt : 0 < t := Nat.succ_pos _
    have cap := climb (M := 1) (L := D*t) pk
      (fun i _ => Nat.lt_of_not_ge fun hit => no ⟨_,hit⟩)
    rw [Nat.mul_one,show tally Marked 1=0 by decide +kernel,
      Nat.zero_add,Nat.mul_right_comm D t] at cap
    have above := low t pt
    have := Nat.mul_lt_mul_of_pos_right (show D*(k-1) < t by unfold t; omega) pt
    omega
  exact ⟨0,by have : tally Stop 0=0 := rfl; omega⟩

end IMark.Long.Rank.Phase14.Exit
