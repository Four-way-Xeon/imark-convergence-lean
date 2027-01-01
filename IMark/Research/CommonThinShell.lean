import IMark.Research.CommonThinMinimum
import IMark.Research.OutcomeDichotomy

/-!
# Counting common wins on [n,3n)

A bounded excess above one fifth on all multiplicative intervals is
equivalent to failure of pointwise convergence in both games. In that
case the excess on every prefix is at most logarithmic.
-/

namespace IMark.Long.CommonThin

open SevenGrid SevenGrid.Left Density PhaseDensity Rank

variable {A N C j : Nat}

def Shells : Prop := ∃ C, ∀ n, 5*wins n (2*n) ≤ 2*n+C

theorem joint_lower (A N : Nat) : N ≤ wins A N + count 1 4 A N + count 2 3 A N := by
  unfold wins count
  induction N generalizing A with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    have b : 1 ≤ bit A + mark 1 4 A + mark 2 3 A := by
      unfold bit Win Left.A Left.B mark
      split <;> split <;> split <;> grind
    rw [total,total,total]
    have := ih (A+1)
    omega

private def centre (n : Nat) := if 5 ∣ n then 1 else 0

private theorem centre_five (A : Nat) : total centre A 5=1 := by
  simp only [total,centre,Nat.add_assoc,Nat.reduceAdd]
  split <;> split <;> split <;> split <;> split <;> omega

private theorem centre_cap (A N : Nat) : 5*total centre A N ≤ N+4 := by
  induction N using Nat.strongRecOn generalizing A with
  | ind N ih =>
    by_cases small : N < 5
    · by_cases z : N=0
      · subst N; simp [total]
      have e := total_add centre A N (5-N)
      rw [Nat.add_sub_of_le (by omega),centre_five] at e
      omega
    have p := ih (N-5) (by omega) (A+5)
    rw [show N=5+(N-5) by omega,total_add,centre_five]
    omega

theorem joint_upper (A N : Nat) :
    5*wins A N ≤ N+4 + 5*total (mismatch 1 4) A N + 5*total (mismatch 2 3) A N := by
  have step (x : Nat) : bit x ≤ centre x + mismatch 1 4 x + mismatch 2 3 x := by
    unfold bit Win Left.A Left.B centre mismatch Matching.Ideal
    split <;> split <;> split <;> split <;> grind
  have sum : wins A N ≤ total centre A N + total (mismatch 1 4) A N +
      total (mismatch 2 3) A N := by
    unfold wins
    induction N generalizing A with
    | zero => simp [total]
    | succ N ih =>
      rw [total,total,total,total]
      have := ih (A+1)
      have := step A
      omega
  have := centre_cap A N
  omega

private theorem cap (A N : Nat) : wins A N ≤ N := by
  unfold wins
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total]
    have := bit_le A
    have := ih (A+1)
    omega

theorem failure_iff :
    (¬ Pointwise 1 4 ∧ ¬ Pointwise 2 3) ↔ Shells := by
  have g1 : Star 1 4 := .inl ⟨rfl,rfl⟩
  have g2 : Star 2 3 := .inr ⟨rfl,rfl⟩
  rw [Stars.failure_iff_near g1,Stars.failure_iff_near g2]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨B,C,p⟩ := (rigidity_iff g1).mp h1
    obtain ⟨D,E,q⟩ := (rigidity_iff g2).mp h2
    refine ⟨4+5*C+5*E+8*(B+D),?_⟩
    intro n
    by_cases late : B ≤ n ∧ D ≤ n
    · have := p n late.1
      have := q n late.2
      have := joint_upper n (2*n)
      omega
    · have := cap n (2*n)
      omega
  · rintro ⟨C,h⟩
    constructor
    · refine ⟨0,C+7,?_⟩
      intro n _
      have := count_le g2 n (2*n)
      have := joint_lower n (2*n)
      have := h n
      omega
    · refine ⟨0,C+7,?_⟩
      intro n _
      have := count_le g1 n (2*n)
      have := joint_lower n (2*n)
      have := h n
      omega

theorem Shells.prefix (h : Shells) : ∃ C, ∀ j, 5*wins 0 (3^j) ≤ 3^j+C*j := by
  obtain ⟨C,p⟩ := h
  refine ⟨C,?_⟩
  intro j
  induction j with
  | zero =>
    have b : wins 0 1=0 := by decide +kernel
    simp [b]
  | succ j ih =>
    have h := p (3^j)
    have add := total_add bit 0 (3^j) (2*3^j)
    rw [Nat.zero_add,show 3^j+2*3^j=3^(j+1) by rw [Nat.pow_succ]; omega] at add
    unfold wins at *
    rw [Nat.mul_succ C]
    rw [add]
    rw [Nat.pow_succ]
    omega

theorem Shells.all_prefixes (h : Shells) :
    ∃ C, ∀ j N, N ≤ 3^j → 5*wins 0 N ≤ N+C*j+4 := by
  obtain ⟨C,p⟩ := h.prefix
  refine ⟨C,?_⟩
  intro j N lo
  have a := p j
  have b := floor N (3^j-N)
  have add := total_add bit 0 N (3^j-N)
  rw [Nat.add_sub_of_le lo,Nat.zero_add] at add
  unfold wins at *
  omega

theorem Shells.minimum (h : Shells) : Minimum := by
  obtain ⟨C,p⟩ := h
  intro k hk M
  let n := (C+M)*k
  have low : C+M ≤ n := Nat.le_mul_of_pos_right _ hk
  have d : C ≤ 2*n/k := (Nat.le_div_iff_mul_le hk).mpr
    (Nat.le_trans (Nat.mul_le_mul_right k (Nat.le_add_right C M)) (by unfold n;omega))
  exact ⟨n,2*n,by omega,Nat.le_trans (p n) (Nat.add_le_add_left d _)⟩

end IMark.Long.CommonThin
