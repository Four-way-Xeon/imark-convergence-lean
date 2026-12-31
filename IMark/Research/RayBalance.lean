import IMark.Research.RayBalanceBridge
import IMark.Research.RayBalanceBook

/-!
# Slow growth characterizes pointwise convergence for subtractions 2 and 3

Let Z(n) be the number of true zeros in [5n−1,15n−1). Consider only
the block indices with residue 3,4,5,6,7 or 8 modulo nine. There are
arbitrarily late occurrences of Z(n+1) < Z(n)+4 exactly when every
fixed starting index admits a common settling time for all guesses.
The equivalence remains true if one only inspects indices whose
departing five-heap block contains the maximum of two zeros.
-/

namespace IMark.Long.RayBalance

open Tracks

variable {m n B : Nat}

def Slow (n : Nat) : Prop :=
  3 ≤ n%9 ∧ hits n = 2 ∧ zeros (n+1) < zeros n+4

/-- The local rule excludes the first losing centre after a winning
centre. The certificate is independent of the magnitude of `m`. -/
theorem previous (hm : 4320 ≤ m) (h : Around m) (hz : value 2 3 (5*m) = 0) :
    value 2 3 (5*m-5) = 0 := by
  apply Classical.byContradiction
  intro he
  let x : Local.Witness := ⟨m,h,hm,hz,he⟩
  exact Local.impossible x.models

theorem onset (hm : 4320 ≤ m) (hz : value 2 3 (5*m) = 0)
    (hp : value 2 3 (5*m-5) ≠ 0) :
    ∃ r, r < 20 ∧ r%5 ≠ 4 ∧ ∃ n, place m r ≤ n+3 ∧ n ≤ place m r+3 ∧ Slow n := by
  apply Classical.byContradiction
  intro no
  apply hp
  apply previous hm _ hz
  intro r hr hs n hl hu
  have := (place_bounds (m := m) hr hs).1
  apply rule_of_growth (by omega)
  intro he hw
  exact Nat.le_of_not_gt fun hg => no ⟨r,hr,hs,n,hl,hu,he,hw,hg⟩

private theorem first (hm : 2 ≤ m) (hz : value 2 3 (5*m) = 0) :
    ∃ k, m/2 < k ∧ k ≤ m ∧ value 2 3 (5*k) = 0 ∧ value 2 3 (5*k-5) ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have all (i) (hi : m/2 ≤ m-i) : value 2 3 (5*(m-i)) = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      apply Classical.byContradiction
      intro he
      apply no ⟨m-i,by omega,by omega,ih (by omega),?_⟩
      rwa [show 5*(m-i)-5 = 5*(m-(i+1)) by omega]
  have h₂ := all (m-2*(m/2)) (by omega)
  have h₁ := all (m-m/2) (by omega)
  rw [show 5*(m-(m-2*(m/2))) = 2*(5*(m/2)) by omega] at h₂
  rw [show m-(m-m/2) = m/2 by omega] at h₁
  exact quotient_ne (.inl rfl) (by omega) h₂ h₁

/-- A single losing multiple of five gives a growth obstruction no
further than a factor 432 away, allowing for three blocks of padding. -/
theorem trigger (hm : 8640 ≤ m) (hz : value 2 3 (5*m) = 0) :
    ∃ n, m/432 ≤ n+3 ∧ n ≤ m+3 ∧ Slow n := by
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := first (by omega) hz
  obtain ⟨r,hr,hs,n,hl,hu,he⟩ := onset (by omega) h₃ h₄
  have := place_bounds (m := k) hr hs
  exact ⟨n,by omega,by omega,he⟩

theorem missing_of_growth (h : ∀ n, B ≤ n → 3 ≤ n%9 → hits n = 2 →
    zeros n+4 ≤ zeros (n+1)) : Rays.NoFive := by
  refine ⟨5*(432*(B+20)), ?_⟩
  rintro _ hm ⟨m,rfl⟩ hz
  have lo : 432*(B+20) ≤ m := Nat.le_of_mul_le_mul_left hm (by decide : 0 < 5)
  have hm' : 8640 ≤ m := Nat.le_trans (Nat.mul_le_mul_left 432 (Nat.le_add_left 20 B)) lo
  clear hm
  obtain ⟨n,hn,_,hr,he,hg⟩ := trigger hm' hz
  exact Nat.not_lt_of_ge (h n (by omega) hr he) hg

/-- Testing every eligible index is equivalent to testing only full
departing blocks. Both conditions concern the true zero counts. -/
theorem failure_iff_growth :
    ¬ Rank.Pointwise 2 3 ↔ ∃ B, ∀ n, B ≤ n → 3 ≤ n%9 → zeros n+4 ≤ zeros (n+1) := by
  constructor
  · intro hp
    obtain ⟨b,hb⟩ := Rank.Phase23.failure_iff_rays.mp hp
    exact ⟨108*b,fun _ hn => growth hb hn⟩
  · rintro ⟨B,h⟩
    exact Rank.Phase23.not_pointwise_iff.mpr
      (missing_of_growth (B := B) fun n hn hr _ => h n hn hr)

theorem pointwise_iff_full_slow :
    Rank.Pointwise 2 3 ↔ ∀ B, ∃ n, B ≤ n ∧ Slow n := by
  constructor
  · intro hp B
    apply Classical.byContradiction
    intro no
    apply Rank.Phase23.not_pointwise_iff.mpr _ hp
    apply missing_of_growth (B := B)
    intro n hn hr he
    exact Nat.le_of_not_gt fun hg => no ⟨n,hn,hr,he,hg⟩
  · intro h
    apply Classical.byContradiction
    intro hp
    obtain ⟨B,hB⟩ := failure_iff_growth.mp hp
    obtain ⟨n,hn,hr,_,he⟩ := h B
    exact Nat.not_lt_of_ge (hB n hn hr) he

/-- A criterion expressed solely through growth on multiplicative
intervals, with no reference to individual heaps or guesses. -/
theorem pointwise_iff_slow :
    Rank.Pointwise 2 3 ↔ ∀ B, ∃ n, B ≤ n ∧ 3 ≤ n%9 ∧ zeros (n+1) < zeros n+4 := by
  constructor
  · intro hp B
    obtain ⟨n,hn,hr,_,he⟩ := pointwise_iff_full_slow.mp hp B
    exact ⟨n,hn,hr,he⟩
  · intro h
    apply Classical.byContradiction
    intro hp
    obtain ⟨B,hB⟩ := failure_iff_growth.mp hp
    obtain ⟨n,hn,hr,he⟩ := h B
    exact Nat.not_lt_of_ge (hB n hn hr) he

end IMark.Long.RayBalance
